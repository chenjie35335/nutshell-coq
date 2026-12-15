From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseDirectReadBridge CheckerBitwiseReadEnable CheckerBitwiseControlPacket CheckerBitwiseImmediateAgreement.
Module CheckerBitwiseDirectOperands.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem enabled_reads choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner f:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 exists issue enqueue source,
 EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 (Store.acc 8333%num issue=[::true] ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.left f)(ActualRegisterLane.ActualRegisterLane.lane_store after)) /\
 (DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f=false ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f(ActualRegisterLane.ActualRegisterLane.lane_store after))).
Proof.
 move=>Evaluate Slot Ordinary Active Previous.
 pose nt:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens.
 pose ns:=EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:EXFunctionHistory.EXFunctionHistory.origin_history choices k.+1 s1 nt ns:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have[issue[enqueue[source[ex1[wb1[ex2[wb2[At[Earlier[Capture[Word[Flags[Writer1[Writer2[Enable Fields]]]]]]]]]]]]]]]:=CheckerBitwiseReadEnable.CheckerBitwiseReadEnable.same_owner_enabled_fields choices k.+1 s1 nt ns History after owner f Slot Ordinary Active.
 have[actual[Recorded Reads]]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.reads_from_before choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Previous.
 change(ns owner=Some actual)in Recorded.
 rewrite At in Recorded. injection Recorded as Equal. subst actual.
 exists issue,enqueue,source. split;first exact At. split;first exact Earlier. split;first exact Capture.
 move=>Write.
 have Normal:is_zero(Store.acc 50659%num source)=true.
 { rewrite Write in Enable. destruct(is_zero(Store.acc 50659%num source));first reflexivity. discriminate Enable. }
 have[K1[K2[Index1 Index2]]]:=Fields Normal.
 have[LRef RRef]:=CheckerBitwiseRegisterReadAgreement.CheckerBitwiseRegisterReadAgreement.ordinary_reads after f Ordinary Active.
 have Left:=Reads false K1.
 change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8099%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Left.
 rewrite Index1 in Left. split.
 - rewrite Left LRef ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - move=>Register. rewrite Register in K2. have Right:=Reads true K2.
   change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8098%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Right.
   rewrite(Index2 Register)in Right.
   rewrite Right (RRef Register). reflexivity.
Qed.
Theorem operands choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner f:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 exists issue enqueue source,
 EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 (Store.acc 8333%num issue=[::true] ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.left f)(ActualRegisterLane.ActualRegisterLane.lane_store after)) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Evaluate Slot Ordinary Active Previous.
 have[issue[enqueue[source[At[Earlier[Capture Values]]]]]]:=enabled_reads choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner f Evaluate Slot Ordinary Active Previous.
 exists issue,enqueue,source. split;first exact At. split;first exact Earlier. split;first exact Capture.
 move=>Write. have[Left Right]:=Values Write. split;first exact Left.
 case Immediate:(DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f);last exact(Right Immediate).
 pose nt:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens.
 pose ns:=EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:EXFunctionHistory.EXFunctionHistory.origin_history choices k.+1 s1 nt ns:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 change(ns owner=Some issue)in At.
 have[issue2[e[s[At2[Earlier2[Capture2[Word[RD[WEN FU]]]]]]]]]:=CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.same_owner_destination choices k.+1 s1 nt ns History after owner f Slot Ordinary Active.
 rewrite At in At2. injection At2 as Equal. subst issue2.
 have Normal2:is_zero(Store.acc 50659%num s)=true.
 { rewrite Write in WEN. destruct(is_zero(Store.acc 50659%num s));first reflexivity. discriminate WEN. }
 rewrite Normal2 in FU.
 exact(CheckerBitwiseImmediateAgreement.CheckerBitwiseImmediateAgreement.same_owner_immediate_agreement choices k.+1 s1 nt ns History after owner f issue At Slot Ordinary Immediate Active FU).
Qed.
Print Assumptions enabled_reads.
Print Assumptions operands.
End CheckerBitwiseDirectOperands.
