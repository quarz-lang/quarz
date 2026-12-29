Certificates for the tests of `src/natives/tls_binding.rs`, one for each
signature algorithm, valid until 2076; their keys were discarded.
`expected.txt` has each one's `tls-server-end-point` binding (RFC 5929) in
hexadecimal, computed by `openssl dgst` with the hash `make.sh` names, `-`
where there is none. `make.sh` makes them all.
