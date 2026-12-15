From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseDirectReadBridge CheckerCRegisterAddReadEnable CRegisterAddReferenceReads.
From NutProof Require CRegisterAddReferenceZeroAlias.
Module CheckerCRegisterAddDirectOperands.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem operands choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 exists issue enqueue source,
 EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 (Store.acc 8333%num issue=[::true] ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(match op with CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>22466%num|_=>23898%num end)(ActualRegisterLane.ActualRegisterLane.lane_store after)) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(match op with CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>9764%num|_=>22466%num end)(ActualRegisterLane.ActualRegisterLane.lane_store after))).
Proof.
 move=>Evaluate Slot Active Previous.
 pose nt:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens.
 pose ns:=EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:EXFunctionHistory.EXFunctionHistory.origin_history choices k.+1 s1 nt ns:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have[issue[enqueue[source[ex1[wb1[ex2[wb2[At[Earlier[Capture[Word[Flags[Writer1[Writer2[Enable Fields]]]]]]]]]]]]]]]:=CheckerCRegisterAddReadEnable.CheckerCRegisterAddReadEnable.same_owner_enabled_fields choices k.+1 s1 nt ns History after owner op Slot Active.
 have[actual[Recorded Reads]]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.reads_from_before choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Previous.
 change(ns owner=Some actual)in Recorded.
 rewrite At in Recorded. injection Recorded as Equal. subst actual.
 exists issue,enqueue,source. split;first exact At. split;first exact Earlier. split;first exact Capture.
 move=>Write.
 have Normal:is_zero(Store.acc 50659%num source)=true.
 { rewrite Write in Enable. destruct(is_zero(Store.acc 50659%num source));first reflexivity. discriminate Enable. }
 have[K1[K2[Index1 Index2]]]:=Fields Normal.
 have[LRef RRef]:=CRegisterAddReferenceReads.CRegisterAddReferenceReads.actual_reads after.
 have[_ RefRight]:=CRegisterAddReferenceReads.CRegisterAddReferenceReads.actual_source_indices after op Active.
 have RefRD:=CRegisterAddReferenceReads.CRegisterAddReferenceReads.actual_destination after op Active.
 rewrite RefRD in LRef. rewrite RefRight in RRef.
 change(Store.acc 8102%num issue=[::false])in K2.
 have Left:=Reads false K1. have Right:=Reads true K2.
 change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8099%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Left.
 change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8098%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Right.
 rewrite Index1 in Left. rewrite Index2 in Right.
 destruct op.
 - change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(extract 6 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Left.
   change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier 0)(ActualRegisterLane.ActualRegisterLane.lane_store after))in Right.
   split.
   + change(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
     by rewrite Left RRef ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + change(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9764%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
     rewrite Right(CRegisterAddReferenceZeroAlias.CRegisterAddReferenceZeroAlias.actual_value after)?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Left.
   change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(extract 6 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Right.
   split.
   + change(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23898%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
     by rewrite Left LRef ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + change(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
     by rewrite Right RRef ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End CheckerCRegisterAddDirectOperands.
