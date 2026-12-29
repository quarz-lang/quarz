#!/bin/sh
# Makes the certificates of this directory and `expected.txt` (see
# README.md). Usage: ./make.sh, here, with OpenSSL 3.5 or later.
set -e
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out "$w/ec"
openssl genpkey -quiet -algorithm RSA -pkeyopt rsa_keygen_bits:2048 -out "$w/rsa"
openssl genpkey -quiet -algorithm RSA -pkeyopt rsa_keygen_bits:4096 -out "$w/rsa4096"
openssl genpkey -algorithm ED25519 -out "$w/ed25519"
openssl genpkey -algorithm ED448 -out "$w/ed448"
: > expected.txt
# NAME KEY HASH ARGS...: the certificate NAME.der signed by KEY, whose
# binding is its HASH (`-`: none).
cert() {
  name=$1 key=$2 hash=$3
  shift 3
  openssl req -x509 -new -key "$w/$key" -days 18250 -subj /CN=localhost "$@" -outform DER -out "$name.der"
  if [ "$hash" = - ]; then
    echo "$name -" >> expected.txt
  else
    echo "$name $(openssl dgst -r "-$hash" "$name.der" | cut -d ' ' -f 1)" >> expected.txt
  fi
}
pss="-sigopt rsa_padding_mode:pss"
cert rsa-md5 rsa sha256 -md5
cert rsa-sha1 rsa sha256 -sha1
cert rsa-sha224 rsa sha224 -sha224
cert rsa-sha256 rsa sha256 -sha256
cert rsa-sha384 rsa sha384 -sha384
cert rsa-sha512 rsa sha512 -sha512
cert ecdsa-sha1 ec sha256 -sha1
cert ecdsa-sha224 ec sha224 -sha224
cert ecdsa-sha256 ec sha256 -sha256
cert ecdsa-sha384 ec sha384 -sha384
cert ecdsa-sha512 ec sha512 -sha512
# (All parameters left out: SHA-1.)
cert pss-sha1 rsa sha256 -sha1 $pss -sigopt rsa_pss_saltlen:20
cert pss-sha256 rsa sha256 -sha256 $pss
cert pss-sha384 rsa sha384 -sha384 $pss
cert pss-sha512 rsa sha512 -sha512 $pss
# (A salt of 478 bytes: its length does not fit a byte.)
cert pss-sha256-salt-max rsa4096 sha256 -sha256 $pss -sigopt rsa_pss_saltlen:max
cert pss-sha256-mgf1-sha1 rsa - -sha256 $pss -sigopt rsa_mgf1_md:sha1
cert ecdsa-sha3-256 ec - -sha3-256
cert ed25519 ed25519 -
cert ed448 ed448 -
