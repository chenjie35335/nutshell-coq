From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRInstructionValidPortGate CSRInstructionValidBindings EffectiveWriteIntent ParameterizedRFTransitionCone.
Module CSRActivePortInputs.
Module I:=CSRInstructionValidPortGate.CSRInstructionValidPortGate.
Module B:=CSRInstructionValidBindings.CSRInstructionValidBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Theorem actual_inputs{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41543%num(A.lane_store view))=false ->
 Store.acc 7967%num(A.lane_store view)=from_nat 3 3 /\
 is_zero(Store.acc 8009%num(A.lane_store view))=false /\is_zero(Store.acc 7951%num(A.lane_store view))=true.
Proof.
 move=>Active.
 have[valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(member)ltac:(field).
 have[flush Flush]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num ltac:(member)ltac:(field).
 have Unit:=A.lane_reference_connection view 7967%num 7596%num 3 ltac:(member)ltac:(field).
 have Width:size(Store.acc 7967%num(A.lane_store view))= 3 by rewrite Unit P.fit_uint_low size_low.
 have[a[b[c Encoding]]]:=I.three_bits _ Width.
 have ECSR:=I.values view valid flush a b c Encoding Valid Flush 41543%num[::([::a;b;c]==from_nat 3 3)&&valid&& ~~flush]ltac:(cbn[I.targets List.In];tauto).
 rewrite ECSR in Active. rewrite Encoding Valid Flush.
 destruct valid,flush,a,b,c;try discriminate Active;split;first reflexivity;split;reflexivity.
Qed.
End CSRActivePortInputs.
Print Assumptions CSRActivePortInputs.actual_inputs.
