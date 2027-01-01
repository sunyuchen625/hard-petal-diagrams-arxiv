#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

APT_PACKAGES=(
  texlive-latex-base
  texlive-latex-recommended
  texlive-latex-extra
  texlive-fonts-recommended
  cm-super
  lmodern
  fonts-lmodern
  texlive-pictures
  texlive-xetex
  texlive-lang-chinese
  latexmk
  poppler-utils
)

MISSING_PACKAGES=()
for pkg in "${APT_PACKAGES[@]}"; do
  if ! dpkg-query -W -f='${Status}' "$pkg" 2>/dev/null | grep -q '^install ok installed$'; then
    MISSING_PACKAGES+=("$pkg")
  fi
done

if [ "${#MISSING_PACKAGES[@]}" -gt 0 ]; then
  sudo apt-get update
  sudo DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends "${MISSING_PACKAGES[@]}"
fi

if ! python3 -I -c "import pymupdf" >/dev/null 2>&1; then
  python3 -m pip install --no-input --quiet pymupdf
fi

touch "$HOME/.bashrc"
sed -i '/case \$- in/,/esac/d' "$HOME/.bashrc" 2>/dev/null || true
grep -qxF 'export PATH="$HOME/.elan/bin:$PATH"' "$HOME/.bashrc" || echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$HOME/.bashrc"
grep -qxF 'export MATHLIB4_DIR="$HOME/mathlib4-petal-436"' "$HOME/.bashrc" || echo 'export MATHLIB4_DIR="$HOME/mathlib4-petal-436"' >> "$HOME/.bashrc"

export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null 2>&1; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0 --no-modify-path
fi
if ! elan toolchain list | grep -q '^leanprover/lean4:v4\.36\.0'; then
  elan toolchain install leanprover/lean4:v4.36.0
fi
elan default leanprover/lean4:v4.36.0

MATHLIB4_DIR="${MATHLIB4_DIR:-$HOME/mathlib4-petal-436}"
MATHLIB_REV="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
if [ ! -d "$MATHLIB4_DIR/.git" ] || [ "$(git -C "$MATHLIB4_DIR" rev-parse HEAD 2>/dev/null || true)" != "$MATHLIB_REV" ]; then
  rm -rf "$MATHLIB4_DIR"
  mkdir -p "$MATHLIB4_DIR"
  git init "$MATHLIB4_DIR"
  git -C "$MATHLIB4_DIR" remote add origin https://github.com/leanprover-community/mathlib4.git
  git -C "$MATHLIB4_DIR" fetch --depth=1 origin "$MATHLIB_REV"
  git -C "$MATHLIB4_DIR" checkout --detach FETCH_HEAD
fi

python3 -I "$REPO_DIR/lean/check-medjm.py" --imports > "$MATHLIB4_DIR/petal-imports.txt"
NEED_CACHE=0
if [ ! -d "$MATHLIB4_DIR/.lake/packages" ]; then
  NEED_CACHE=1
else
  while IFS= read -r mod; do
    [ -n "$mod" ] || continue
    rel="${mod//.//}.olean"
    if [ ! -f "$MATHLIB4_DIR/.lake/build/lib/lean/$rel" ]; then
      NEED_CACHE=1
      break
    fi
  done < "$MATHLIB4_DIR/petal-imports.txt"
fi

if [ "$NEED_CACHE" -eq 1 ]; then
  mapfile -t IMPORTS < "$MATHLIB4_DIR/petal-imports.txt"
  env -C "$MATHLIB4_DIR" lake exe cache get "${IMPORTS[@]}"
fi
