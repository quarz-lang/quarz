# The local workerd of #1681's acceptance (run.sh): the program twice,
# with the pool's default cap (`main`) and with a cap of 1 and a request
# timeout of 2 s instead of the default 60 s (`one`), and the service
# its subrequests go to (`up`).
using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [(name = "main", worker = .main), (name = "one", worker = .one), (name = "up", worker = .up)],
  sockets = [
    (name = "main", address = "127.0.0.1:@PORT@", http = (), service = "main"),
    (name = "one", address = "127.0.0.1:@PORT1@", http = (), service = "one"),
  ],
);
const main :Workerd.Worker = (
  modules = [(name = "accept.mjs", esModule = embed "accept.mjs"), (name = "accept.wasm", wasm = embed "accept.wasm")],
  bindings = [(name = "UP", service = "up")],
  compatibilityDate = "2026-12-01",
);
const one :Workerd.Worker = (
  modules = [(name = "accept.mjs", esModule = embed "accept.mjs"), (name = "accept.wasm", wasm = embed "accept.wasm")],
  bindings = [(name = "UP", service = "up"), (name = "QUARZ_MAX_INSTANCES", text = "1"), (name = "QUARZ_REQUEST_TIMEOUT", text = "2000")],
  compatibilityDate = "2026-12-01",
);
const up :Workerd.Worker = (
  modules = [(name = "up.mjs", esModule = embed "up.mjs")],
  compatibilityDate = "2026-12-01",
);
