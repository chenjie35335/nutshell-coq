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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require Import RFPortJointWindow RFPortJointBusyHistory RFPortJointBusyOrigin RFPortJointBus
 LSUResponseHistory RFPortJointBusyStep.
From NutFixed Require Import RFPortJointBusyPair RFPortJointClearHistory RFPortJointReadHistory
 RFPortLoadHistoryControl RFPortLoadReference RFPortJointReadPrior CSRPortIssueRegisters.
Module RFJointReadReceipt.
Import RFJointBusyOrigin LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state) (result:C.execution).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Page:RFJointClearHistory.page_ok choices inputs start.
Variable op:ReferenceLoads.operation.
Hypothesis Response:RFJointReadHistory.responses choices inputs start op.
Lemma marked xs rest states d past:
 samples inputs=xs++rest -> logged choices start xs states (d::past) ->
 Store.acc 80458%num d=[::false;true] ->
 Store.acc 8366%num d=RFLoadControl.tagbits op -> Store.acc 13%num d=[::true].
Proof.
 move=> Full Log State Tag.
 have [q [prev [j [v [Mid [D [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst d. have Seq:samples inputs=q++j::rest by rewrite Full Eq -cats1 -catA.
 exact (RFJointReadHistory.marked choices inputs start result Init Run Along Page op Response
    q (j::rest) _ _ _ _ v Seq (RFJointBus.execution _ _ _ _ _ Mid) (or_intror State) Tag).
Qed.
Theorem classified xs rest states d p past:
 samples inputs=xs++rest -> logged choices start xs states (d::p::past) ->
 Store.acc 80458%num d=[::RFLoadControl.narrow op;true] ->
 Store.acc 8366%num d=RFLoadControl.tagbits op ->
 is_zero (Store.acc 13%num (if RFLoadControl.narrow op then p else d))=false.
Proof.
 move=> Full Log State Tag.
 case Narrow:(RFLoadControl.narrow op) in State |- *.
 - have Clean:=RFJointClearHistory.no_abort choices inputs start Init Along Page.
   have Wait:pending d by unfold pending;rewrite State.
   have [_ Saved]:=RFJointBusyPair.adjacent choices inputs start Init Along Clean xs rest states d p past Full Log Wait.
   have Earlier:Store.acc 8366%num p=RFLoadControl.tagbits op.
   { exact (Logic.eq_trans (Logic.eq_sym (Saved CSRPortIssueRegisters.CSRPortIssueRegisters.Func)) Tag). }
   have [r [prev [i [v [Mid [D [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [s0 [older [j [w [Old [P0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
   subst d p.
   have [prefix [input [prior [t [_ [_ [_ [Before _]]]]]]]]:=
     LSUResponseHistory.LSUResponseHistory.narrow choices _ start r _ _ _ _ v
        Init (RFJointBus.execution _ _ _ _ _ Mid) State.
   have Root:=view_root t. rewrite (view_root w) in Root.
   have St:Store.acc 80458%num (lane_store w)=[::false;true].
   { unfold lane_store. unfold lane_store in Before. by rewrite (Some_inj Root). }
   have Seq:samples inputs=r++i::rest by rewrite Full Eq -cats1 -catA.
   by rewrite (marked r _ _ _ _ Seq Mid St Earlier).
 - by rewrite (marked xs _ _ _ _ Full Log State Tag).
Qed.
End Run.
Print Assumptions classified.
End RFJointReadReceipt.
