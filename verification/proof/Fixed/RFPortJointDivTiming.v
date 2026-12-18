From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDividerRequest RFPortJointDividerFormat RFPortJointUnsignedOwner
 RFPortDivider RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortJointRegister.
From NutFixed Require Import RFPortJointDivide RFPortJointDividerClock RFPortJointMultiply RFPortJointRegisterHeld RFPortJointRegisterTags RFPortJointRegisterKind.
From NutFixed Require Import RFPortJointRegisterMDU RFPortJointUnitCapture RFPortJointWindow
 RFPortJointDivHistory RFPortJointMulPhase RFPortJointMulSignals RFPortJointNoAGates.
From NutFixed Require Import RFPortJointDivLedger RFPortJointDivInputs RFPortJointDivCount RFPortJointDivPrepare.
Module RFJointDivTiming.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma bit k: nth false (from_nat 7 (RFJointDivide.tag k)) 2=true.
Proof. destruct k as [| |[]|[]|[]];reflexivity. Qed.
Lemma completed d older: RFJointDivLedger.track 4 d older ->
 exists a b c tail, RFJointDivLedger.timeline a b c tail 64%Z d older.
Proof. move=> Tr. inversion Tr;subst. by do 4 eexists; eassumption. Qed.
Theorem divide (rule:RFJoint.rule) (Checked:RFJoint.proved rule)
 choices inputs result start xs rest states u w d older k:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start -> samples inputs=xs++rest ->
 logged choices start xs states (u::w::d::older) ->
 Store.acc 75994%num d=[::true] -> is_zero (Store.acc 8856%num d)=false ->
 Store.acc 8279%num w=from_nat 3 2 ->
 Store.acc 76045%num d=from_nat 7 (RFJointDivide.tag k) ->
 RFJointCycle.all_before rule (w::d::older) ->
 (forall newer launch tail,d::older=newer++launch::tail ->
  List.Forall RFJointRegisterHeld.held (behead (newer++[::launch])) ->
  forall r, RFJointOperands.issued r u w newer launch tail) ->
 RFJointRegisterMDU.timing (RFJointDivide.output k) u d older.
Proof.
 move=> Run Init Seq Log Live Fire Unit Tag Earlier Both.
 have [p [prev [i [uv [Tail [_ [Eq1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W [Eq2 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [r [st [a0 [v [Old [X [Eq3 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have Full:samples inputs=r++a0::j::i::rest by rewrite Seq Eq1 Eq2 Eq3 -!cats1 -!catA.
 have D:RFJointMulSignals.division d=true by rewrite /RFJointMulSignals.division Tag bit.
 have Cap:=RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v wv.
 have Size:=RFJointNoAGates.w8367 (RFStorage.snapshot v).
 have Same: Store.acc 8367%num (lane_store v)=from_nat 3 2.
 { have Fired:=Fire. rewrite X in Fired. rewrite W (Cap Fired) in Unit.
   exact (Logic.eq_trans (Logic.eq_sym (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Size)) Unit). }
 have Time:RFJointDivLedger.track 4 d older.
 { rewrite X in Live,D,Fire |- *.
   exact (RFJointDivHistory.window _ _ _ _ _ _ _ _ _ _ _ v Run Init Old Full Same Live D Fire). }
 have [a [b [c [tail Tr]]]]:=completed _ _ Time.
 have [steps [Cut [Held Born]]]:=RFJointDivInputs.archive _ _ _ _ _ _ Tr.
 have [_ [_ [_ [Start [_ [Shift [Amt Width]]]]]]]:=RFJointDivLedger.source _ _ _ _ _ _ _ Tr.
 have Info z newer tail0 (E:d::older=newer++z::tail0)
  (H:List.Forall RFJointRegisterHeld.held (behead (newer++[::z]))) :
  Store.acc 76045%num z=from_nat 7 (RFJointDivide.tag k) /\
  RFJointDividerRequest.inputs (RFJointDivide.tag k) u z.
 { have Code:=Logic.eq_trans (RFJointRegisterHeld.launch choices start d newer z tail0 _ _ _ Mid E H) Tag.
   split;first exact Code.
   exact (RFJointDivInputs.read rule Checked choices _ start xs states u w _ _ Init Log Earlier
    (RFJointDivide.tags k) z tail0 newer Code E (Both _ _ _ E H)). }
 have [Code A]:=Info a (d::steps++[::c;b]) tail ltac:(by rewrite Cut /= -catA)
   ltac:(change (List.Forall RFJointRegisterHeld.held ((steps++[::c;b])++[::a]));by rewrite -catA).
 have Hb:List.Forall RFJointRegisterHeld.held ((steps++[::c])++[::b]).
 { rewrite -catA. apply (proj2 (List.Forall_app _ _ _)).
   have [S H]:=proj1 (List.Forall_app _ _ _) Held. split;first exact S.
   constructor;first exact (List.Forall_inv H). constructor;first exact (List.Forall_inv (List.Forall_inv_tail H)). constructor. }
 have [_ B]:=Info b (d::steps++[::c]) (a::tail) ltac:(by rewrite Cut /= -catA) Hb.
 have [p0 [s L]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::d::steps++[::c]) (b::a::tail)
   ltac:(by rewrite Cut /= -catA).
 have [pb [sb [ib [vb [Lb [Eb _]]]]]]:=RFProduct.peel _ _ _ _ _ _ L.
 have [pa [sa [ia [va [_ [Ea _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Lb.
 have Setup:RFJointDivide.setup k u (RFJointDivCount.count c) c.
 { rewrite Ea in Start,Code,A. rewrite Eb in B,Amt.
   exact (RFJointDivPrepare.scheduled va vb k u c Start Code A B Shift Amt Width). }
 right. exists k,(RFJointDivCount.count c). split;first reflexivity.
 exact (RFJointDivInputs.clock a b c tail _ _ _ Tr (d::older) (RFJointDivide.setup k u (RFJointDivCount.count c)) (RFJointDivCount.count c) Born Setup Logic.eq_refl).
Qed.
Print Assumptions divide.
End RFJointDivTiming.
