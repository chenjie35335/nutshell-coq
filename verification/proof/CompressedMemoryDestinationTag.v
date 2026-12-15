From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection DUTRVCDestinationTag DUTBitwiseDestinationControl.
Module CompressedMemoryDestinationTag.






Definition tag op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>7|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>2|_=>0 end.
Lemma split_rows op:DUTRVCDestinationTag.DUTRVCDestinationTag.rows=take(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op)DUTRVCDestinationTag.DUTRVCDestinationTag.rows++(DUTRVCDestinationTag.DUTRVCDestinationTag.condition(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op),tag op)::drop(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op).+1 DUTRVCDestinationTag.DUTRVCDestinationTag.rows.
Proof. destruct op;reflexivity. Qed.
Theorem selected_tag{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(tag op).
Proof.
 move=>Pattern. have Guard:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.class_guard op _ Pattern.
 have Bound:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op<33 by destruct op.
 have Conditions:forall i,i<CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op ->is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false _ i _ Bound Earlier Guard.
   by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier Bound))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op)DUTRVCDestinationTag.DUTRVCDestinationTag.rows).
 { destruct op.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 9 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 10 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 11 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 12 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 13 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 14 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 15 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 16 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 17 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 18 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 19 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 20 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 21 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 22 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 23 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 9 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 10 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 11 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 12 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 13 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 14 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 15 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 16 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 17 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 18 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 19 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 20 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 21 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 22 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 23 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 24 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 9 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 10 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 11 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 12 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 13 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 14 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 15 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 16 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 17 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 18 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 19 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 20 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 21 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 22 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 23 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 24 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 25 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 26 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 27 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 28 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 29 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 30 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 9 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 10 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 11 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 12 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 13 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 14 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 15 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 16 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 17 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 18 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 19 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 20 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 21 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 22 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 23 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 24 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 25 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 26 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 27 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 28 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 29 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 30 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 31 Logic.eq_refl)|].
   constructor.
 }
 have Active:is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view _ Bound)Match. }
 rewrite(proj2(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority DUTRVCDestinationTag.DUTRVCDestinationTag.rows(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(tag op)).
 by rewrite(split_rows op)(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTRVCDestinationTag.DUTRVCDestinationTag.condition(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row op),tag op) _ _ Prefix Active).
Qed.
End CompressedMemoryDestinationTag.
