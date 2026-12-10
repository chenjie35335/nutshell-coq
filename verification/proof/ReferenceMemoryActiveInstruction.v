From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryDefaultInstruction ReferenceInstructionNormalization.
Module ReferenceMemoryActiveInstruction.
Theorem active_instruction_unblocked {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/ is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)=false /\
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Active. have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 have Nondefault:forall n,(n = 0 \/ n = 19)->Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 32 n.
 { move=> n Default Word. have[Write Read]:=ReferenceMemoryDefaultInstruction.ReferenceMemoryDefaultInstruction.default_memory_inactive view n Default Word.
   destruct Active as[A|A];[rewrite Write in A|rewrite Read in A];discriminate A. }
 case Checker:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - exfalso. apply(Nondefault 0(or_introl(erefl _))). rewrite Decode. reflexivity.
 - split;first exact Checker.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
   + exfalso. exact(Nondefault 19(or_intror(erefl _))Decode).
   + split;[exact Blocked|exact Decode].
Qed.
Print Assumptions active_instruction_unblocked.
End ReferenceMemoryActiveInstruction.
