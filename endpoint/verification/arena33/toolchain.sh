#!/bin/sh
set -eu
cd "$(dirname "$0")"
archive=lean-4.33.1-linux_aarch64.tar.zst
if [ ! -f "$archive" ]; then
  curl --retry 3 -fLsS "https://github.com/leanprover/lean4/releases/download/v4.33.1/$archive" -o "$archive.partial"
  mv "$archive.partial" "$archive"
fi
hash=f7353a8b2a8741c84558523e450556f9a1c45e3cafcf54399ce68c6a24c55f07
if command -v sha256sum >/dev/null; then
  echo "$hash  $archive" | sha256sum -c -
else
  echo "$hash  $archive" | shasum -a 256 -c -
fi
if [ ! -d lean33 ]; then
  mkdir -p lean33.partial
  zstd -d -q -c -T1 "$archive" | tar -xf - -C lean33.partial --strip-components=1
  test -x lean33.partial/bin/lean
  mv lean33.partial lean33
fi
