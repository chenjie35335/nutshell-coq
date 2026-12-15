From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMInstructionFields ReferenceMSequentialPC ReferencePCInstructionLength ReferenceArchitecturalPCSelection ReferenceArchitecturalPCStep.
Module ReferenceMArchitecturalPCStep.




Theorem selected_candidate {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 64(Store.acc 14719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 move=>Active.
 have Encoding:=NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.low_bits view op Active.
 change(low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 2)in Encoding.
 rewrite(ReferenceMSequentialPC.ReferenceMSequentialPC.selected_sequential_pc view op Active).
 exact(ReferencePCInstructionLength.ReferencePCInstructionLength.ordinary_encoding_candidate view Encoding).
Qed.
Theorem selected_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)op:
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))(from_nat 3 4))
 else NutProof.ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active.
 have [Valid _]:=NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction before op Active.
 rewrite(ReferenceArchitecturalPCSelection.ReferenceArchitecturalPCSelection.actual_pc_step choices p0 p1 older i0 s0 i1 s1 before after)Valid.
 case:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));last reflexivity.
 exact(selected_candidate before op Active).
Qed.
Print Assumptions selected_candidate.
Print Assumptions selected_two_views.
End ReferenceMArchitecturalPCStep.
