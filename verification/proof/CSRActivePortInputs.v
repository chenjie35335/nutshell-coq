From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRInstructionValidPortGate CSRInstructionValidBindings EffectiveWriteIntent ParameterizedRFTransitionCone.
Module CSRActivePortInputs.





Ltac member:=apply NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.pending;cbn[NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto.
Ltac field:=apply NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.field_type;cbn[NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.fields List.In];tauto.
Theorem actual_inputs{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 /\
 is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active.
 have[valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(member)ltac:(field).
 have[flush Flush]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num ltac:(member)ltac:(field).
 have Unit:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7967%num 7596%num 3 ltac:(member)ltac:(field).
 have Width:size(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite Unit NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[a[b[c Encoding]]]:=NutProof.CSRInstructionValidPortGate.CSRInstructionValidPortGate.three_bits _ Width.
 have ECSR:=NutProof.CSRInstructionValidPortGate.CSRInstructionValidPortGate.values view valid flush a b c Encoding Valid Flush 41543%num[::([::a;b;c]==from_nat 3 3)&&valid&& ~~flush]ltac:(cbn[NutProof.CSRInstructionValidPortGate.CSRInstructionValidPortGate.targets List.In];tauto).
 rewrite ECSR in Active. rewrite Encoding Valid Flush.
 destruct valid,flush,a,b,c;try discriminate Active;split;first reflexivity;split;reflexivity.
Qed.
End CSRActivePortInputs.
Print Assumptions CSRActivePortInputs.actual_inputs.
