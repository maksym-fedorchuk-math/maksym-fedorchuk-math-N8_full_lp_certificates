# Job 3608536 replay data

These 16 parts concatenate in numeric order to the original ZIP archive of the full complementary-LP run with strong dead ends. The archive contains 572 original job files and their SHA-256 inventory. The complete ZIP has 508,285,244 bytes.

From this directory run

```sh
sha256sum -c parts.sha256
cat parts/Section6-job3608536-data.zip.* > Section6-job3608536-data.zip
sha256sum -c job-data.sha256
unzip -q Section6-job3608536-data.zip
```

The extracted `run/` directory is the first argument to the Lean replay driver. [Proof and replay instructions](https://github.com/maksym-fedorchuk-math/maksym-fedorchuk-math-N8_full_lp_certificates/tree/main/n8-replay)
