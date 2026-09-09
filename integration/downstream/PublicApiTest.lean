import Lentil

open Lentil EnvConfig

@[lentil_config "DOWNSTREAM_"]
structure AppConfig where
  endpoint : String
  port : Nat := 8443

structure Client where
  endpoint : String
  port : Nat

@[lentil]
def client (config : AppConfig) : Client :=
  ⟨config.endpoint, config.port⟩

@[lentil]
structure Service where
  client : Client
  name : String := "downstream-consumer"

validate_beans
make_context AppContext

#synth Bean AppConfig
#synth Bean Service
#synth FromEnv AppConfig
#synth EnvPrefix AppConfig
#synth Has AppContext AppConfig
#synth Has AppContext Service

structure OwnedClient where
  client : Client

@[lentil_managed] def ownedClient (client : Client) : IO (Resource OwnedClient) :=
  pure { value := ⟨client⟩ }

make_managed_context OwnedContext

def main : IO Unit := do
  let ctx ← AppContext.build
  unless ctx.service.client.endpoint == "api.example.test" do
    throw <| IO.userError "the application context did not load configuration"
  unless ctx.service.client.port == 8443 do
    throw <| IO.userError "the configuration default was not preserved"
  unless ctx.service.name == "downstream-consumer" do
    throw <| IO.userError "the component default was not preserved"
  let typed : Service := Lentil.get ctx
  unless typed.name == "downstream-consumer" do
    throw <| IO.userError "Has did not expose the downstream service"
  let service ← wire Service
  unless service.client.endpoint == "api.example.test" do
    throw <| IO.userError "wire did not resolve the downstream service"
  let prototype ← Bean.make (α := Service)
  unless prototype.client.endpoint == "api.example.test" do
    throw <| IO.userError "Bean.make did not construct the downstream service"
  let owned ← OwnedContext.build
  owned.use fun ctx => do
    unless ctx.ownedClient.client.endpoint == "api.example.test" do
      throw <| IO.userError "managed downstream composition failed"
