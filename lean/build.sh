#!/bin/sh
# Build the Lean modules of this folder against the FactorCounting library of
# https://github.com/jacksundaynature/factor-counting-sequence (folder lean/), one Lean process at a time.
#
# Usage:
#   FC_LEAN=/path/to/factor-counting-sequence/lean ./build.sh [Module ...]
# Before running:
#   cd "$FC_LEAN" && lake exe cache get && lake build     # Lean v4.33.1 and the Mathlib revision pinned there
# The modules are compiled with `lake env lean`, run inside $FC_LEAN, with LEAN_PATH extended by
#   $FC_OLEAN  (default $FC_LEAN/.lake/build/lib/lean, the FactorCounting .olean files) and
#   $OUT       (default ./.build, the .olean files of this folder).
# Without lake: set BASE_LEAN_PATH to a LEAN_PATH containing the Mathlib .olean files and FC_OLEAN to the folder
# of the FactorCounting .olean files; then `lean` (from PATH, or $LEAN) is called directly.
#
# Module names are paths without .lean, e.g. Landing/LGen. The folder OMAStatements/ holds copies of two Left to Solve
# statement files; the copy of S_mo_376929 is the one in factor-counting-sequence, rebuilt here because this folder
# has its own OMAStatements/ directory. The default builds everything in dependency order and
# finally runs AxCheck.lean, which prints the axioms of the main theorems.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
OUT="${OUT:-$HERE/.build}"
LEAN="${LEAN:-lean}"
if [ -z "$BASE_LEAN_PATH" ]; then
  : "${FC_LEAN:?set FC_LEAN to the lean/ folder of factor-counting-sequence (see the header of this script)}"
else
  : "${FC_OLEAN:?with BASE_LEAN_PATH, set FC_OLEAN to the folder of the FactorCounting .olean files}"
fi
FC_OLEAN="${FC_OLEAN:-$FC_LEAN/.lake/build/lib/lean}"
MODS=${*:-"OMAStatements/S_mo_376929 OMAStatements/S_oeis_a384336 OMAReductions/R_oeis_a384336_R1 Landing/LGen Landing/LCounter Landing/LClassA Landing/LClassE Landing/LClassA2 Landing/LClassF Landing/LClassFCore Landing/LClassFinal Landing/LCofinite Landing/LA384336 Landing/LDelta2 Landing/LFiveSix Landing/LEmitter Landing/LCapacity Landing/LInfRec Landing/PBasic Landing/PW2 Landing/PCount Landing/PFive Landing/PFiveOfficial Landing/PFour Landing/P6W3 Landing/P6Count Landing/P6Final Landing/P7Port Landing/P7Final Landing/P8Fast Landing/P8Layout Landing/P8Emit Landing/P8Steady Landing/P8Final Landing/P9Fast Landing/P9Base Landing/P9Emitter Landing/P9Limit Landing/P9Good Landing/P9Grid Landing/P9Prob Landing/P9Window Landing/P9Events Landing/P9Sample Landing/P9SampleMain Landing/P9Deter Landing/P9Params Landing/P9Asym Landing/P9Choose Landing/P9Conseq Landing/P9Stages Landing/P9Final Landing/P10Fast Landing/P10Base Landing/P10Params Landing/P10Sample Landing/P10Choose Landing/P10Conseq Landing/P10Pair Landing/P10Triple Landing/P10Triple5 Landing/P10Final Landing/PCross Landing/PHarm Landing/LDyadic Landing/LHarm2 Landing/LOccupancy Landing/LAdjoin Landing/LAdjoin2 Landing/LSquare Landing/LCubic Landing/LReturn Landing/LFive Landing/LNumA Landing/LNumB Landing/LNumC Landing/LNumD Landing/LCross Landing/LCross2 Landing/LCross3 Landing/LParams Landing/LAsym Landing/LTransfer Landing/LTransfer2 Landing/LTails Landing/LEnd Landing/LGlue Landing/LFinal Landing/LSixA Landing/LSixEnd Landing/LSixB Landing/LSixC Landing/LSixD Landing/LSix Landing/LSevenHist Landing/LSevenBase Landing/LSeven Landing/LSevenCtl Landing/LSlowEnd Landing/LSlowHyp Landing/LSlowFourth Landing/LSlowHist Landing/LSlowBase Landing/LSlowMain Landing/LFifthEnd Landing/LFifthSlow Landing/LFifthHist Landing/LFifthMain AxCheck"}
run_lean() {
  if [ -n "$BASE_LEAN_PATH" ]; then
    LEAN_PATH="$OUT:$FC_OLEAN:$BASE_LEAN_PATH" "$LEAN" "$@"
  else
    (cd "$FC_LEAN" && lake env sh -c 'o=$1; f=$2; l=$3; shift 3; LEAN_PATH="$o:$f:$LEAN_PATH" "$l" "$@"' sh "$OUT" "$FC_OLEAN" "$LEAN" "$@")
  fi
}
for m in $MODS; do
  echo "== $m"
  if [ "$m" = "AxCheck" ]; then
    run_lean "$HERE/AxCheck.lean"
  else
    mkdir -p "$OUT/$(dirname "$m")"
    run_lean --root="$HERE" -o "$OUT/$m.olean" "$HERE/$m.lean"
  fi
done
