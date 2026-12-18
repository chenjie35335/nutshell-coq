From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData PCPortTypes RFPortJointImmWidths RFPortJointImmValue.
From NutFixed Require CSRPortParity CSRPortPCParity CSRPortBranchTypes CSRPortBranchSum CSRPortAlignSum.
From NutFixed Require CSRPortBranchGate.
Module CSRPortPCDestination.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Inductive kind:=Here|Offset|Call|Jump|Indirect|Supervisor|Machine.
Definition value s k:=match k with
 | Here=>Store.acc 19147%num s
 | Offset=>C.fit (Fuint 64) (LoFirrtl.addB_ext (Store.acc 19147%num s) (Store.acc 52564%num s))
 | Call=>Store.acc 56224%num s
 | Jump=>Store.acc 56240%num s
 | Indirect=>Store.acc 65117%num s
 | Supervisor=>Store.acc 13541%num s
 | Machine=>Store.acc 20529%num s
 end.
Definition choose s n (p q:kind):=if is_zero (Store.acc n s) then q else p.
Definition route s:=
 let g65261:=choose s 65265%num Offset Here in
 let g65109:=choose s 65191%num g65261 Here in
 let g65110:=choose s 65116%num Indirect g65109 in
 let g65017:=choose s 65038%num g65110 g65109 in
 let g65030:=choose s 65032%num Offset g65017 in
 let g65018:=choose s 65028%num g65030 g65017 in
 let g64991:=choose s 65014%num g65018 g65017 in
 let g65006:=choose s 65008%num Offset g64991 in
 let g64992:=choose s 65004%num g65006 g64991 in
 let g64965:=choose s 64988%num g64992 g64991 in
 let g64980:=choose s 64982%num Offset g64965 in
 let g64966:=choose s 64978%num g64980 g64965 in
 let g64939:=choose s 64962%num g64966 g64965 in
 let g64954:=choose s 64956%num Offset g64939 in
 let g64940:=choose s 64952%num g64954 g64939 in
 let g64913:=choose s 64936%num g64940 g64939 in
 let g64928:=choose s 64930%num Offset g64913 in
 let g64914:=choose s 64926%num g64928 g64913 in
 let g64887:=choose s 64910%num g64914 g64913 in
 let g64902:=choose s 64904%num Offset g64887 in
 let g64888:=choose s 64900%num g64902 g64887 in
 let g56273:=choose s 64884%num g64888 g64887 in
 let g56258:=choose s 56275%num Offset g56273 in
 let g56239:=choose s 56254%num Offset g56258 in
 let g56223:=choose s 56241%num Jump g56239 in
 let g56161:=choose s 56219%num Call g56223 in
 let g56162:=choose s 56178%num Offset g56161 in
 let g56104:=choose s 56163%num g56162 g56161 in
 let g56105:=choose s 56121%num Offset g56104 in
 let g45342:=choose s 56106%num g56105 g56104 in
 let g45343:=choose s 45354%num g45342 Supervisor in
 let g45113:=choose s 45344%num g45343 g45342 in
 let g45114:=choose s 45128%num Machine g45113 in
 let g19528:=choose s 45115%num g45114 g45113 in
 g19528.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Definition point v k:=TE.vtyp v te=Fuint 64 /\ C.fit (Fuint 64) (Store.acc v s)=C.fit (Fuint 64) (value s k).
Lemma gate n c x y p q:
 List.In (@Snode VarOrder.T n (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y))) CSRPortBranchGate.CSRPortBranchGate.ops ->
 point x p -> point y q -> point n (choose s c p q).
Proof.
 move=> Here0 [A X] [B Y].
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortBranchGate.CSRPortBranchGate.member _ Here0)) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y) s te A B) !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite A B in T V.
 change (Store.acc n s=C.fit (Fuint 64) (if is_zero (Store.acc c s) then Store.acc y s else Store.acc x s)) in V.
 split;first exact T. rewrite V fit_idempotent /choose.
 case:(is_zero (Store.acc c s));[exact Y|exact X].
Qed.
Theorem actual:C.fit (Fuint 64) (Store.acc 19528%num s)=C.fit (Fuint 64) (value s (route s)).
Proof.
 have H20529:point 20529%num Machine.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 0 right;by left)). reflexivity. }
 have H56120:point 56120%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 1 right;by left)). unfold value. by rewrite (CSRPortBranchSum.CSRPortBranchSum.n56120 snap). }
 have H56177:point 56177%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 2 right;by left)). unfold value. by rewrite (CSRPortBranchSum.CSRPortBranchSum.n56177 snap). }
 have H56224:point 56224%num Call.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 3 right;by left)). reflexivity. }
 have H56240:point 56240%num Jump.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 4 right;by left)). reflexivity. }
 have H56259:point 56259%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 5 right;by left)). unfold value. by rewrite (CSRPortBranchSum.CSRPortBranchSum.n56259 snap). }
 have H56274:point 56274%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 6 right;by left)). unfold value. by rewrite (CSRPortBranchSum.CSRPortBranchSum.n56274 snap). }
 have H64905:point 64905%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 7 right;by left)). unfold value. by rewrite (CSRPortAlignSum.CSRPortAlignSum.n64905 snap). }
 have H64931:point 64931%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 8 right;by left)). unfold value. by rewrite (CSRPortAlignSum.CSRPortAlignSum.n64931 snap). }
 have H64957:point 64957%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 9 right;by left)). unfold value. by rewrite (CSRPortAlignSum.CSRPortAlignSum.n64957 snap). }
 have H64983:point 64983%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 10 right;by left)). unfold value. by rewrite (CSRPortAlignSum.CSRPortAlignSum.n64983 snap). }
 have H65009:point 65009%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 11 right;by left)). unfold value. by rewrite (CSRPortAlignSum.CSRPortAlignSum.n65009 snap). }
 have H65033:point 65033%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 12 right;by left)). unfold value. by rewrite (CSRPortAlignSum.CSRPortAlignSum.n65033 snap). }
 have H65117:point 65117%num Indirect.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 13 right;by left)). reflexivity. }
 have H65266:point 65266%num Offset.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 14 right;by left)). unfold value. by rewrite (CSRPortAlignSum.CSRPortAlignSum.n65266 snap). }
 have H19147:point 19147%num Here.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 15 right;by left)). reflexivity. }
 have H13541:point 13541%num Supervisor.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 16 right;by left)). reflexivity. }
 have H65261:=gate 65261%num 65265%num 65266%num 19147%num _ _ ltac:(do 0 right;by left) H65266 H19147.
 have H65109:=gate 65109%num 65191%num 65261%num 19147%num _ _ ltac:(do 1 right;by left) H65261 H19147.
 have H65110:=gate 65110%num 65116%num 65117%num 65109%num _ _ ltac:(do 2 right;by left) H65117 H65109.
 have H65017:=gate 65017%num 65038%num 65110%num 65109%num _ _ ltac:(do 3 right;by left) H65110 H65109.
 have H65030:=gate 65030%num 65032%num 65033%num 65017%num _ _ ltac:(do 4 right;by left) H65033 H65017.
 have H65018:=gate 65018%num 65028%num 65030%num 65017%num _ _ ltac:(do 5 right;by left) H65030 H65017.
 have H64991:=gate 64991%num 65014%num 65018%num 65017%num _ _ ltac:(do 6 right;by left) H65018 H65017.
 have H65006:=gate 65006%num 65008%num 65009%num 64991%num _ _ ltac:(do 7 right;by left) H65009 H64991.
 have H64992:=gate 64992%num 65004%num 65006%num 64991%num _ _ ltac:(do 8 right;by left) H65006 H64991.
 have H64965:=gate 64965%num 64988%num 64992%num 64991%num _ _ ltac:(do 9 right;by left) H64992 H64991.
 have H64980:=gate 64980%num 64982%num 64983%num 64965%num _ _ ltac:(do 10 right;by left) H64983 H64965.
 have H64966:=gate 64966%num 64978%num 64980%num 64965%num _ _ ltac:(do 11 right;by left) H64980 H64965.
 have H64939:=gate 64939%num 64962%num 64966%num 64965%num _ _ ltac:(do 12 right;by left) H64966 H64965.
 have H64954:=gate 64954%num 64956%num 64957%num 64939%num _ _ ltac:(do 13 right;by left) H64957 H64939.
 have H64940:=gate 64940%num 64952%num 64954%num 64939%num _ _ ltac:(do 14 right;by left) H64954 H64939.
 have H64913:=gate 64913%num 64936%num 64940%num 64939%num _ _ ltac:(do 15 right;by left) H64940 H64939.
 have H64928:=gate 64928%num 64930%num 64931%num 64913%num _ _ ltac:(do 16 right;by left) H64931 H64913.
 have H64914:=gate 64914%num 64926%num 64928%num 64913%num _ _ ltac:(do 17 right;by left) H64928 H64913.
 have H64887:=gate 64887%num 64910%num 64914%num 64913%num _ _ ltac:(do 18 right;by left) H64914 H64913.
 have H64902:=gate 64902%num 64904%num 64905%num 64887%num _ _ ltac:(do 19 right;by left) H64905 H64887.
 have H64888:=gate 64888%num 64900%num 64902%num 64887%num _ _ ltac:(do 20 right;by left) H64902 H64887.
 have H56273:=gate 56273%num 64884%num 64888%num 64887%num _ _ ltac:(do 21 right;by left) H64888 H64887.
 have H56258:=gate 56258%num 56275%num 56274%num 56273%num _ _ ltac:(do 22 right;by left) H56274 H56273.
 have H56239:=gate 56239%num 56254%num 56259%num 56258%num _ _ ltac:(do 23 right;by left) H56259 H56258.
 have H56223:=gate 56223%num 56241%num 56240%num 56239%num _ _ ltac:(do 24 right;by left) H56240 H56239.
 have H56161:=gate 56161%num 56219%num 56224%num 56223%num _ _ ltac:(do 25 right;by left) H56224 H56223.
 have H56162:=gate 56162%num 56178%num 56177%num 56161%num _ _ ltac:(do 26 right;by left) H56177 H56161.
 have H56104:=gate 56104%num 56163%num 56162%num 56161%num _ _ ltac:(do 27 right;by left) H56162 H56161.
 have H56105:=gate 56105%num 56121%num 56120%num 56104%num _ _ ltac:(do 28 right;by left) H56120 H56104.
 have H45342:=gate 45342%num 56106%num 56105%num 56104%num _ _ ltac:(do 29 right;by left) H56105 H56104.
 have H45343:=gate 45343%num 45354%num 45342%num 13541%num _ _ ltac:(do 30 right;by left) H45342 H13541.
 have H45113:=gate 45113%num 45344%num 45343%num 45342%num _ _ ltac:(do 31 right;by left) H45343 H45342.
 have H45114:=gate 45114%num 45128%num 20529%num 45113%num _ _ ltac:(do 32 right;by left) H20529 H45113.
 have H19528:=gate 19528%num 45115%num 45114%num 45113%num _ _ ltac:(do 33 right;by left) H45114 H45113.
 exact (proj2 H19528).
Qed.
End Snap.
Print Assumptions actual.
End CSRPortPCDestination.
