From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFLedgerPhysicalCollapse.
Module RFPendingOperandBankValue.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma lane_controls p:List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p=8144%num /\
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p=8029%num /\
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p=8027%num /\
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data p=8025%num.
Proof.
 intro Member. unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in Member.
 apply List.in_map_iff in Member as[iw[Same Bound]]. subst p. destruct iw. repeat split;reflexivity.
Qed.
Lemma write_value p e old:List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 is_zero(Store.acc 8144%num(event_store e))=true ->Store.acc 8029%num(event_store e)=[::true] ->
 Store.acc 8027%num(event_store e)=from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) ->
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p e old=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8025%num(event_store e)).
Proof.
 move=>Member Reset Write Destination. have[R[W[D V]]]:=lane_controls p Member.
 unfold RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect.
 by rewrite R W D V Reset Write Destination eqxx.
Qed.
Lemma no_writer_hold p e old (writer:nat->Prop):List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 is_zero(Store.acc 8144%num(event_store e))=true ->
 (forall index,is_zero(Store.acc 8029%num(event_store e))=false ->Store.acc 8027%num(event_store e)=from_nat 5 index ->writer index) ->
 ~writer(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) ->
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p e old=LoCircuit.LoCircuit.fit(Fuint 64)old.
Proof.
 move=>Member Reset Origin Absent. have[R[W[D V]]]:=lane_controls p Member.
 unfold RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect.
 rewrite R W D V Reset.
 case Write:(is_zero(Store.acc 8029%num(event_store e)));first reflexivity.
 case Destination:(Store.acc 8027%num(event_store e)==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p));last reflexivity.
 exfalso. apply Absent. exact(Origin _ Write (elimT eqP Destination)).
Qed.
Theorem selected_value p issue_event first right ex wb:
 List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 0<ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 RFLedgerPhysicalCollapse.RFLedgerPhysicalCollapse.selected_effects(event_store issue_event)first ->
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer(event_store issue_event)right ex wb ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(event_store issue_event)=from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value right(event_store issue_event)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event)) ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)(event_store issue_event)=[::ex] ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)(event_store issue_event)=[::wb] ->
 (ex=true ->Store.acc 7967%num(event_store issue_event)=from_nat 3 0) ->
 RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value ex wb right(event_store issue_event)first=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first
 (RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p issue_event(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event))).
Proof.
 move=>Member Positive [Controls[Operands[WB ALU]]] Selected Index Encoding Bank EXFlag WBFlag Mode.
 destruct Controls as[Reset0[Reset1[OriginWB OriginEX]]].
 destruct ex.
 - have[Data[Destination Write]]:=ALU right EXFlag(Mode Logic.eq_refl).
   rewrite Encoding in Destination.
   rewrite(write_value p first _ Member Reset1 Write Destination).
   unfold RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
 - destruct wb.
   + change(ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7568%num 7476%num 7474%num(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)) /\ ~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7680%num 7588%num 7586%num(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)))in Selected.
     rewrite Index in Selected. destruct Selected as[_ AbsentEX].
     have[Write Destination]:=WB right WBFlag. rewrite Encoding in Destination.
     rewrite(no_writer_hold p first _ _ Member Reset1 OriginEX AbsentEX)(write_value p issue_event _ Member Reset0 Write Destination)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
     unfold RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
   + change(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)=0 \/ ~EXIssueWriterExclusion.EXIssueWriterExclusion.resident_pipeline_writer(event_store issue_event)(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)))in Selected.
     rewrite Index in Selected. destruct Selected as[Zero|Absent];first by rewrite Zero in Positive.
     have NoEX:~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7680%num 7588%num 7586%num(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) by intro Writer;apply Absent;left;exact Writer.
     have NoWB:~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7568%num 7476%num 7474%num(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) by intro Writer;apply Absent;right;exact Writer.
     rewrite(no_writer_hold p first _ _ Member Reset1 OriginEX NoEX)(no_writer_hold p issue_event _ _ Member Reset0 OriginWB NoWB)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
     unfold RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value. rewrite Bank.
     rewrite -ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions selected_value.
End RFPendingOperandBankValue.
