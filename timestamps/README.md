# Signed timestamps

DigiCert and FreeTSA are independent timestamp services.
[manifest.txt](manifest.txt) lists the SHA-256 digests of the files in a private
development commit. It is reproduced as it was signed. Both services
issued RFC 3161 timestamps for the digest of this list on 22 December 2026.
DigiCert recorded 13:42:39 UTC and FreeTSA recorded 13:42:39.788 UTC.

All 57 files of the `OnlineTransportation` library in version 1.1.0 match their
digests on the list. This is evidence that these versions of the files existed at
that time. Other files on the list, among them the paper and the README, have
changed since then or have been replaced.

From the repository root, check the two signatures with OpenSSL.

```sh
openssl ts -verify -data timestamps/manifest.txt -in timestamps/digicert.tsr -CAfile timestamps/digicert.pem
openssl ts -verify -data timestamps/manifest.txt -in timestamps/freetsa.tsr -CAfile timestamps/freetsa.pem
```

Then compare the library with the list. This command prints `OK` for each file.

```sh
grep '  OnlineTransportation' timestamps/manifest.txt | sha256sum -c
```

The `.pem` files are the root certificates of the two services. You can compare
them with the copies published by [DigiCert](https://www.digicert.com/kb/digicert-root-certificates.htm)
and [FreeTSA](https://freetsa.org/index_en.php).
