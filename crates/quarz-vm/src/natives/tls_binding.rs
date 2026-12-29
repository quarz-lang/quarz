//! The `tls-server-end-point` channel binding of a certificate (RFC 5929
//! §4), `TLSSocket#tls_server_end_point`: the certificate (DER) hashed by
//! the hash of its signature, by SHA-256 in place of MD5 and SHA-1.
//!
//! rustls keeps the signature algorithm it parses to itself, so it is
//! read here from the certificate.

use sha2::{Digest, Sha224, Sha256, Sha384, Sha512};
use spki::der::asn1::{AnyRef, BitStringRef, UintRef};
use spki::der::{self, Decode, Reader, SliceReader, TagMode, TagNumber};
use spki::{AlgorithmIdentifier, AlgorithmIdentifierRef, ObjectIdentifier as Oid};

const MD5: Oid = Oid::new_unwrap("1.2.840.113549.2.5");
const SHA1: Oid = Oid::new_unwrap("1.3.14.3.2.26");
const SHA224: Oid = Oid::new_unwrap("2.16.840.1.101.3.4.2.4");
const SHA256: Oid = Oid::new_unwrap("2.16.840.1.101.3.4.2.1");
const SHA384: Oid = Oid::new_unwrap("2.16.840.1.101.3.4.2.2");
const SHA512: Oid = Oid::new_unwrap("2.16.840.1.101.3.4.2.3");

const MGF1: Oid = Oid::new_unwrap("1.2.840.113549.1.1.8");
const RSASSA_PSS: Oid = Oid::new_unwrap("1.2.840.113549.1.1.10");

/// The signature algorithms that name their hash: RSA (PKCS #1 v1.5),
/// ECDSA.
const SIGNATURES: [(Oid, Oid); 11] = [
    (Oid::new_unwrap("1.2.840.113549.1.1.4"), MD5),
    (Oid::new_unwrap("1.2.840.113549.1.1.5"), SHA1),
    (Oid::new_unwrap("1.2.840.113549.1.1.14"), SHA224),
    (Oid::new_unwrap("1.2.840.113549.1.1.11"), SHA256),
    (Oid::new_unwrap("1.2.840.113549.1.1.12"), SHA384),
    (Oid::new_unwrap("1.2.840.113549.1.1.13"), SHA512),
    (Oid::new_unwrap("1.2.840.10045.4.1"), SHA1),
    (Oid::new_unwrap("1.2.840.10045.4.3.1"), SHA224),
    (Oid::new_unwrap("1.2.840.10045.4.3.2"), SHA256),
    (Oid::new_unwrap("1.2.840.10045.4.3.3"), SHA384),
    (Oid::new_unwrap("1.2.840.10045.4.3.4"), SHA512),
];

/// The binding of the certificate `der`; `None` when its signature has no
/// single hash that is computed here (Ed25519, Ed448, SHA-3, an algorithm
/// not known, an RSASSA-PSS with two hashes).
pub fn tls_server_end_point(der: &[u8]) -> Option<Vec<u8>> {
    let hash = signature_hash(&signature_algorithm(der)?)?;
    Some(match hash {
        MD5 | SHA1 | SHA256 => Sha256::digest(der).to_vec(),
        SHA224 => Sha224::digest(der).to_vec(),
        SHA384 => Sha384::digest(der).to_vec(),
        SHA512 => Sha512::digest(der).to_vec(),
        _ => return None,
    })
}

/// `Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm,
/// signatureValue }`: the second.
fn signature_algorithm(der: &[u8]) -> Option<AlgorithmIdentifierRef<'_>> {
    let mut certificate = SliceReader::new(der).ok()?;
    certificate
        .sequence(|r| {
            AnyRef::decode(r)?;
            let algorithm = AlgorithmIdentifierRef::decode(r)?;
            BitStringRef::decode(r)?;
            Ok::<_, der::Error>(algorithm)
        })
        .ok()
}

/// The one hash the signature `algorithm` uses.
fn signature_hash(algorithm: &AlgorithmIdentifierRef<'_>) -> Option<Oid> {
    if algorithm.oid != RSASSA_PSS {
        return SIGNATURES
            .iter()
            .find(|(signature, _)| *signature == algorithm.oid)
            .map(|(_, hash)| *hash);
    }
    let (hash, mask_hash) = pss_hashes(algorithm.parameters?).ok()??;
    (hash == mask_hash).then_some(hash)
}

/// The message's hash and the mask's in `RSASSA-PSS-params ::= SEQUENCE {
/// hashAlgorithm [0], maskGenAlgorithm [1], saltLength [2], trailerField
/// [3] }` (RFC 8017 A.2.3), SHA-1 where one is left out; `None` for a mask
/// that is not MGF1's. (Not `pkcs1`'s `RsaPssParams`: it refuses a salt
/// above 255 bytes, which a key of 4096 bits may have.)
fn pss_hashes(params: AnyRef<'_>) -> der::Result<Option<(Oid, Oid)>> {
    params.sequence(|r| {
        let hash: Option<AlgorithmIdentifierRef<'_>> =
            r.context_specific(TagNumber(0), TagMode::Explicit)?;
        let mask: Option<AlgorithmIdentifier<AlgorithmIdentifierRef<'_>>> =
            r.context_specific(TagNumber(1), TagMode::Explicit)?;
        // The salt's length and the trailer play no part, but are read:
        // `sequence` refuses what is left, a field out of its order (which
        // would pass for one left out) included.
        r.context_specific::<UintRef<'_>>(TagNumber(2), TagMode::Explicit)?;
        r.context_specific::<UintRef<'_>>(TagNumber(3), TagMode::Explicit)?;
        let hash = hash.map_or(SHA1, |h| h.oid);
        let mask_hash = match mask {
            None => Some(SHA1),
            Some(m) if m.oid == MGF1 => m.parameters.map(|h| h.oid),
            Some(_) => None,
        };
        Ok(mask_hash.map(|m| (hash, m)))
    })
}

#[cfg(test)]
mod tests {
    use super::{pss_hashes, tls_server_end_point, Oid, SHA512};
    use spki::der::{asn1::AnyRef, Decode};

    /// Each certificate of `testdata/tls-server-end-point` has the
    /// binding OpenSSL computed (`make.sh` there).
    #[test]
    fn bindings_are_openssl_s() {
        let dir =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("testdata/tls-server-end-point");
        let expected = std::fs::read_to_string(dir.join("expected.txt")).unwrap();
        let mut count = 0;
        for line in expected.lines() {
            let (name, want) = line.split_once(' ').unwrap();
            let der = std::fs::read(dir.join(format!("{name}.der"))).unwrap();
            let got = match tls_server_end_point(&der) {
                Some(b) => b.iter().map(|b| format!("{b:02x}")).collect(),
                None => "-".to_string(),
            };
            assert_eq!(got, want, "{name}");
            count += 1;
        }
        assert_eq!(count, 20);
    }

    /// The fields of RSASSA-PSS's parameters out of their order, or after
    /// something else, are refused, not read as left out (SHA-1).
    #[test]
    fn pss_parameters_are_read_in_order() {
        const HASH: &[u8] = b"\xa0\x0d\x30\x0b\x06\x09\x60\x86\x48\x01\x65\x03\x04\x02\x03";
        const MASK: &[u8] = b"\xa1\x1a\x30\x18\x06\x09\x2a\x86\x48\x86\xf7\x0d\x01\x01\x08\
                              \x30\x0b\x06\x09\x60\x86\x48\x01\x65\x03\x04\x02\x03";
        const SALT: &[u8] = b"\xa2\x03\x02\x01\x40";
        const NULL: &[u8] = b"\x05\x00";
        let read = |fields: &[&[u8]]| -> Option<(Oid, Oid)> {
            let body = fields.concat();
            let der = [&[0x30, body.len() as u8], &body[..]].concat();
            pss_hashes(AnyRef::from_der(&der).unwrap()).ok()?
        };
        assert_eq!(read(&[HASH, MASK, SALT]), Some((SHA512, SHA512)));
        for wrong in [
            &[SALT, HASH, MASK][..],
            &[MASK, HASH, SALT],
            &[NULL, HASH, MASK, SALT],
            &[HASH, MASK, SALT, NULL],
            &[NULL],
        ] {
            assert_eq!(read(wrong), None, "{wrong:x?}");
        }
    }

    #[test]
    fn no_binding_of_what_is_no_certificate() {
        assert_eq!(tls_server_end_point(b""), None);
        assert_eq!(tls_server_end_point(b"\x30\x03\x02\x01\x01"), None);
    }
}
