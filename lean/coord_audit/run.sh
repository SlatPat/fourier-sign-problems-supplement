#!/bin/zsh
export PATH=$HOME/.elan/bin:$PATH
cd ~/lean-projects/LaueConstant
L=coord_audit/audit.log
{ echo "== coordinator clean rebuild + audit, start $(date)";
  echo "== forbidden-construct scan (non-comment hits):";
  find LaueConstant LaueConstant.lean -name '*.lean' | xargs grep -n -E "sorry|native_decide|^[[:space:]]*axiom |ofReduceBool|implemented_by|@\[extern|unsafe " | grep -v -E ":[0-9]+:[[:space:]]*(--|/-|\*)" ;
  echo "== (end scan)";
  echo "== removing project build outputs (Mathlib cache untouched)";
  rm -rf .lake/build/lib/lean/LaueConstant .lake/build/lib/lean/LaueConstant.* .lake/build/ir/LaueConstant .lake/build/ir/LaueConstant.* ;
  echo "== lake build LaueConstant"; ( time lake build LaueConstant ) 2>&1 | tail -25;
  echo "== lake build exit: $pipestatus";
  echo "== axiom audit"; lake env lean coord_audit/CoordAudit.lean 2>&1;
  echo "== audit exit: $?";
  echo "== done $(date)"; } > $L 2>&1
