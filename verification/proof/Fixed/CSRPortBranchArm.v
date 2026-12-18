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
From NutFixed Require CSRPortBranchGate CSRPortOffsetSelect.
Module CSRPortBranchArm.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortBranchGate.CSRPortBranchGate.
Definition privileged s:=
 active s 45344%num=true -> active s 45354%num=false -> supervisor s.
Lemma both s c (p q:Prop):p -> q -> choose s c p q.
Proof. move=> P Q. unfold choose. case:(active s c);[exact P|exact Q]. Qed.
Lemma yes s c (p q:Prop):(active s c=true -> p) -> q -> choose s c p q.
Proof. move=> P Q. unfold choose. case X:(active s c);[exact (P X)|exact Q]. Qed.
Lemma no s c (p q:Prop):p -> (active s c=false -> q) -> choose s c p q.
Proof. move=> P Q. unfold choose. case X:(active s c);[exact P|exact (Q X)]. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem derived: active s 11610%num=true -> privileged s -> obligation s.
Proof.
 move=> Live Ret.
 pose p65261:=(choose s 65265%num (offset s) True).
 pose p65109:=(choose s 65191%num p65261 True).
 pose p65110:=(choose s 65116%num True p65109).
 pose p65017:=(choose s 65038%num p65110 p65109).
 pose p65030:=(choose s 65032%num (offset s) p65017).
 pose p65018:=(choose s 65028%num p65030 p65017).
 pose p64991:=(choose s 65014%num p65018 p65017).
 pose p65006:=(choose s 65008%num (offset s) p64991).
 pose p64992:=(choose s 65004%num p65006 p64991).
 pose p64965:=(choose s 64988%num p64992 p64991).
 pose p64980:=(choose s 64982%num (offset s) p64965).
 pose p64966:=(choose s 64978%num p64980 p64965).
 pose p64939:=(choose s 64962%num p64966 p64965).
 pose p64954:=(choose s 64956%num (offset s) p64939).
 pose p64940:=(choose s 64952%num p64954 p64939).
 pose p64913:=(choose s 64936%num p64940 p64939).
 pose p64928:=(choose s 64930%num (offset s) p64913).
 pose p64914:=(choose s 64926%num p64928 p64913).
 pose p64887:=(choose s 64910%num p64914 p64913).
 pose p64902:=(choose s 64904%num (offset s) p64887).
 pose p64888:=(choose s 64900%num p64902 p64887).
 pose p56273:=(choose s 64884%num p64888 p64887).
 pose p56258:=(choose s 56275%num (offset s) p56273).
 pose p56239:=(choose s 56254%num (offset s) p56258).
 pose p56223:=(choose s 56241%num True p56239).
 pose p56161:=(choose s 56219%num True p56223).
 pose p56162:=(choose s 56178%num (offset s) p56161).
 pose p56104:=(choose s 56163%num p56162 p56161).
 pose p56105:=(choose s 56121%num (offset s) p56104).
 pose p45342:=(choose s 56106%num p56105 p56104).
 pose p45343:=(choose s 45354%num p45342 (supervisor s)).
 pose p45113:=(choose s 45344%num p45343 p45342).
 pose p45114:=(choose s 45128%num True p45113).
 pose p19528:=(choose s 45115%num p45114 p45113).
 have H65261 (D:offset s):p65261:=both s 65265%num (offset s) Logic.True D Logic.I.
 have H65109:p65109.
 { apply (yes s 65191%num p65261 Logic.True);last exact Logic.I.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 65191%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H65261 D). }
 have H65110:p65110:=both s 65116%num Logic.True p65109 Logic.I H65109.
 have H65017:p65017:=both s 65038%num p65110 p65109 H65110 H65109.
 have H65030 (D:offset s):p65030:=both s 65032%num (offset s) p65017 D H65017.
 have H65018 (D:offset s):p65018:=both s 65028%num p65030 p65017 (H65030 D) H65017.
 have H64991:p64991.
 { apply (yes s 65014%num p65018 p65017);last exact H65017.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 65014%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H65018 D). }
 have H65006 (D:offset s):p65006:=both s 65008%num (offset s) p64991 D H64991.
 have H64992 (D:offset s):p64992:=both s 65004%num p65006 p64991 (H65006 D) H64991.
 have H64965:p64965.
 { apply (yes s 64988%num p64992 p64991);last exact H64991.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 64988%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H64992 D). }
 have H64980 (D:offset s):p64980:=both s 64982%num (offset s) p64965 D H64965.
 have H64966 (D:offset s):p64966:=both s 64978%num p64980 p64965 (H64980 D) H64965.
 have H64939:p64939.
 { apply (yes s 64962%num p64966 p64965);last exact H64965.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 64962%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H64966 D). }
 have H64954 (D:offset s):p64954:=both s 64956%num (offset s) p64939 D H64939.
 have H64940 (D:offset s):p64940:=both s 64952%num p64954 p64939 (H64954 D) H64939.
 have H64913:p64913.
 { apply (yes s 64936%num p64940 p64939);last exact H64939.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 64936%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H64940 D). }
 have H64928 (D:offset s):p64928:=both s 64930%num (offset s) p64913 D H64913.
 have H64914 (D:offset s):p64914:=both s 64926%num p64928 p64913 (H64928 D) H64913.
 have H64887:p64887.
 { apply (yes s 64910%num p64914 p64913);last exact H64913.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 64910%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H64914 D). }
 have H64902 (D:offset s):p64902:=both s 64904%num (offset s) p64887 D H64887.
 have H64888 (D:offset s):p64888:=both s 64900%num p64902 p64887 (H64902 D) H64887.
 have H56273:p56273.
 { apply (yes s 64884%num p64888 p64887);last exact H64887.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 64884%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H64888 D). }
 have H56258:p56258.
 { apply (yes s 56275%num (offset s) p56273);last exact H56273.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 56275%num ltac:(vm_compute;reflexivity) Live Hit.
   exact D. }
 have H56239:p56239.
 { apply (yes s 56254%num (offset s) p56258);last exact H56258.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 56254%num ltac:(vm_compute;reflexivity) Live Hit.
   exact D. }
 have H56223:p56223:=both s 56241%num Logic.True p56239 Logic.I H56239.
 have H56161:p56161:=both s 56219%num Logic.True p56223 Logic.I H56223.
 have H56162 (D:offset s):p56162:=both s 56178%num (offset s) p56161 D H56161.
 have H56104:p56104.
 { apply (yes s 56163%num p56162 p56161);last exact H56161.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 56163%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H56162 D). }
 have H56105 (D:offset s):p56105:=both s 56121%num (offset s) p56104 D H56104.
 have H45342:p45342.
 { apply (yes s 56106%num p56105 p56104);last exact H56104.
   move=> Hit. have D:offset s:=CSRPortOffsetSelect.CSRPortOffsetSelect.actual snap 56106%num ltac:(vm_compute;reflexivity) Live Hit.
   exact (H56105 D). }
 have H45113:p45113.
 { apply (yes s 45344%num p45343 p45342);last exact H45342.
   move=> A. exact (no s 45354%num p45342 (supervisor s) H45342 (Ret A)). }
 have H45114:p45114:=both s 45128%num Logic.True p45113 Logic.I H45113.
 have H19528:p19528:=both s 45115%num p45114 p45113 H45114 H45113.
 exact H19528.
Qed.
End Snap.
Print Assumptions derived.
End CSRPortBranchArm.
