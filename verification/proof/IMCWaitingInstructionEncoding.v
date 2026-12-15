From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCWaitingEncodingLowBits IMCWaitingEncodingSourceControls IMCWaitingEncodingOutput IBFCarryHalfwordOwner IBFCarryWaitingNonempty IBFCarrySameRunPrefix IBFExtraTwoInverseStep IBFExtraWaitingPCSources.
Module IMCWaitingInstructionEncoding.
Theorem overwrite_state choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=true ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 0 \/Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 1.
Proof.
 move=>Run Saved.
 have Width:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.state_size choices initial whole current records Run.
 have[a[b Word]]:exists a b,Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::a;b].
 { destruct(Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))as[|a[|b[|bad tail]]];cbn in Width;try discriminate Width. by exists a,b. }
 destruct a,b.
 - have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51345%num 0 3(76,101)Logic.eq_refl Logic.eq_refl Word.
   have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51363%num 1 3(76,123)Logic.eq_refl Logic.eq_refl Word.
   unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite in Saved. rewrite G0 G1 /= !andbF in Saved. discriminate Saved.
 - right. exact Word.
 - have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51345%num 0 2(76,101)Logic.eq_refl Logic.eq_refl Word.
   have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51363%num 1 2(76,123)Logic.eq_refl Logic.eq_refl Word.
   unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite in Saved. rewrite G0 G1 /= !andbF in Saved. discriminate Saved.
 - left. exact Word.
Qed.
Theorem overwrite_halfword choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=true ->
 low 2(extract 63 48(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=ones 2.
Proof.
 move=>Run Saved.
 have State:=overwrite_state choices initial whole current records Run Saved.
 have[Offset Ordinary]:=IMCWaitingEncodingSourceControls.IMCWaitingEncodingSourceControls.overwrite_fields(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Saved.
 have Bits:Store.acc 51527%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=low 2(extract 63 48(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
 { destruct State as[Idle|Extra].
 - exact(IMCWaitingEncodingLowBits.IMCWaitingEncodingLowBits.actual_low_bits(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)false Idle Offset).
 - exact(IMCWaitingEncodingLowBits.IMCWaitingEncodingLowBits.actual_low_bits(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)true Extra Offset). }
 have Tag:=IMCWaitingEncodingOutput.IMCWaitingEncodingOutput.actual_tag(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 rewrite Ordinary Bits in Tag.
 case Equal:(low 2(extract 63 48(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))==ones 2)in Tag;last discriminate Tag. exact(eqP Equal).
Qed.
Theorem waiting_ordinary choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 2 \/Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 3) ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Run Waiting.
 have[carry[History Sources]]:=IBFCarrySameRunPrefix.IBFCarrySameRunPrefix.actual_prefix choices initial whole current records Run.
 have[id[source Present]]:=IBFCarryWaitingNonempty.IBFCarryWaitingNonempty.waiting_nonempty choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)carry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Waiting.
 have[capture[prior_records[distance[Past[Cycle[Path[Same Saved]]]]]]]:=Sources id source Present.
 have SavedActual:IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices capture))=true by rewrite Same.
 have HalfLow:=overwrite_halfword choices initial whole capture prior_records Past SavedActual.
 rewrite Same in HalfLow.
 have Value:=IBFCarryHalfwordOwner.IBFCarryHalfwordOwner.current_value choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)carry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History.
 rewrite Present in Value. cbn[IBFCarryHalfwordOwner.IBFCarryHalfwordOwner.value]in Value.
 have SavedLow:low 2(Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=ones 2 by rewrite Value.
 have SavedWidth:size(Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))= 16 by rewrite Value size_extract.
 have Bits:Store.acc 51527%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=ones 2.
 { destruct Waiting as[Wait2|Wait3].
 - exact(IMCWaitingEncodingOutput.IMCWaitingEncodingOutput.actual_waiting_low_bits(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)false Wait2 SavedLow SavedWidth).
 - exact(IMCWaitingEncodingOutput.IMCWaitingEncodingOutput.actual_waiting_low_bits(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)true Wait3 SavedLow SavedWidth). }
 by rewrite(IMCWaitingEncodingOutput.IMCWaitingEncodingOutput.actual_tag(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Bits eqxx.
Qed.
Theorem actual_waiting_ordinary choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 2 \/Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 3) ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof. move=>Run Capture Waiting. exact(waiting_ordinary choices initial whole current records Run Waiting). Qed.
End IMCWaitingInstructionEncoding.
