#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'Linux x86-64 required' >&2; exit 1; }
[[ $(blood --version) == "blood 0.0.26 "* ]] || { echo 'Blood 0.0.26 required' >&2; exit 1; }
mkdir -p "$BUILD"
cd "$BUILD"
if [[ ! -d lean4/.git ]]; then
    git clone --depth 1 --branch v4.33.1 --filter=blob:none --sparse https://github.com/leanprover/lean4 lean4
    git -C lean4 sparse-checkout set src
fi
[[ $(git -C lean4 rev-parse HEAD) == "$LEAN_REV" && -z $(git -C lean4 status --porcelain -- src) ]] ||
    { echo 'Unexpected Lean source revision or edits under .build/lean4/src' >&2; exit 1; }

# Use the release toolchain's clang, runtime and archives. Only headers come
# from the pinned Debian packages. Do not install anything on the host.
mkdir -p sys lib patched/src/{kernel,library}
while read -r hash path; do
    file=${path##*/}
    if [[ ! -f $file ]]; then
        curl --retry 3 -fsSL "https://deb.debian.org/debian/pool/main/$path" -o "$file.part"
        mv "$file.part" "$file"
    fi
    echo "$hash  $file" | sha256sum -c -
    if [[ ! -f sys/.$hash ]]; then
        ar p "$file" data.tar.xz | tar -xJ -C sys
        touch "sys/.$hash"
    fi
done < "$ROOT/scripts/headers.lock"

# Blood's test runner needs libc linker scripts on minimal Linux installations.
glibc="$LEAN_HOME/lib/glibc"
for name in libc libpthread; do
    printf 'GROUP ( "%s/%s.so" "%s/%s_nonshared.a" )\n' "$glibc" "$name" "$glibc" "$name" > "lib/$name.so"
done
export LIBRARY_PATH="$BUILD/lib:$glibc${LIBRARY_PATH:+:$LIBRARY_PATH}"
(
    cd "$ROOT/kernel"
    blood check
    blood test
    blood build --release --emit staticlib --emit-header "$BUILD/blooded.h" -o "$BUILD/libblooded.a"
)
sed "s/@GIT_SHA1@/$LEAN_REV/" lean4/src/githash.h.in >githash.h
cp lean4/src/kernel/{type_checker,instantiate,abstract,replace_fn,expr_eq_fn}.cpp patched/src/kernel/
cp lean4/src/library/module.cpp patched/src/library/
(cd "$ROOT"; git apply --directory=.build/patched patches/lean-4.33.1.patch)
u=$BUILD/sys/usr
clang -c -std=c++20 -O3 -DNDEBUG -DLEAN_MULTI_THREAD -DLEAN_USE_GMP -DLEAN_MMAP -fPIC -nostdinc \
    -I. -I"$ROOT/bridge" -I"$LEAN_HOME/include" -Ilean4/src \
    -isystem "$u/lib/llvm-22/include/c++/v1" -isystem "$u/lib/llvm-22/lib/clang/22/include" \
    -isystem "$u/include/x86_64-linux-gnu" -isystem "$u/include" \
    lean4/src/shell/lean.cpp lean4/src/util/shell.cpp patched/src/kernel/{type_checker,instantiate,abstract,replace_fn,expr_eq_fn}.cpp \
    patched/src/library/module.cpp
# The patched objects satisfy the symbols of these files before libleancpp.a.
# Export the executable's symbols for Lean's interpreter.
leanc -o blooded-lean.new lean.o shell.o type_checker.o instantiate.o abstract.o replace_fn.o expr_eq_fn.o module.o libblooded.a -Wl,--export-dynamic
mv blooded-lean.new blooded-lean
echo "Built $BUILD/blooded-lean"
