From Coq Require Import List ZArith PArith Bool.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryRequestPipelineReturnActual DUTMemoryRequestPipelineMode4NoHit DUTMemoryRequestPipelineIdleNoHit.
Module DUTMemoryRequestPipelineModeNoHitActual.
Lemma mode_4_no_hit {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;true] ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> NeedWidth OutWidth Mode NoHit.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view false false true NeedWidth OutWidth Mode.
 have HitFalse:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0([::false;false;true])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { rewrite Hit in NoHit. case Bit:(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0([::false;false;true])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))in NoHit;last exact Bit. discriminate NoHit. }
 have Both:=DUTMemoryRequestPipelineMode4NoHit.DUTMemoryRequestPipelineMode4NoHit.no_hit_faults_clear(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)HitFalse.
 have[ZeroLoad ZeroStore]:=proj1(Bool.orb_false_iff _ _)Both.
 split;[by rewrite Load ZeroLoad|by rewrite Store ZeroStore].
Qed.
Theorem actual_mode_4_no_hit choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4 ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Mode NoHit.
 exact(mode_4_no_hit view(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush)(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut)Mode NoHit).
Qed.
Print Assumptions actual_mode_4_no_hit.
Lemma mode_0_no_hit {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> NeedWidth OutWidth Mode NoHit.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view false false false NeedWidth OutWidth Mode.
 have HitFalse:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0([::false;false;false])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { rewrite Hit in NoHit. case Bit:(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0([::false;false;false])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))in NoHit;last exact Bit. discriminate NoHit. }
 have Both:=DUTMemoryRequestPipelineIdleNoHit.DUTMemoryRequestPipelineIdleNoHit.no_hit_faults_clear(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)HitFalse.
 have[ZeroLoad ZeroStore]:=proj1(Bool.orb_false_iff _ _)Both.
 split;[by rewrite Load ZeroLoad|by rewrite Store ZeroStore].
Qed.
Theorem actual_mode_0_no_hit choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Mode NoHit.
 exact(mode_0_no_hit view(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush)(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut)Mode NoHit).
Qed.
Print Assumptions actual_mode_0_no_hit.
End DUTMemoryRequestPipelineModeNoHitActual.
