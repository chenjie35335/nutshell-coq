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
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointThree RFPortJointCSR RFPortJointMisa
 RFPortJointIdentity RFPortJointEight RFPortJointIds CSRPortPlainRead CSRPortUniform CSRPortAllPrior FixedCSRXLen CSRPortData.
Module RFJointAdditional.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Inductive port:=Identifier (i:RFJointIdentity.ident) | Banked (r:RFJointEight.port).
Definition addr z:=match z with
 | Identifier i=>RFJointIdentity.address i | Banked r=>RFJointEight.addr r end.
Definition guard z x:=match z with
 | Identifier _=>True | Banked r=>RFJointEight.condition r x end.
Lemma different z a:
 addr z<>from_nat 12 (CSRPortPlainRead.CSRPortPlainRead.number a).
Proof. destruct z as [[]|[[]|[]|[]]],a;vm_compute;discriminate. Qed.
Lemma distinct z a:addr z<>CSRPortUniform.CSRPortUniform.addr a.
Proof. destruct z as [[]|[[]|[]|[]]],a;vm_compute;discriminate. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition known e u (_:Store.t) past :=match past with
 | [::]=>False
 | x::_=>exists k z,selected e u=Some (RFJointCSR.output k) /\
    Store.acc 19671%num u=addr z /\ guard z x end.
Theorem source effects choices inputs result start xs states u w x older rest z :
 generated_lo_run choices inputs=Some result ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointCycle.all_before effects (w::x::older) ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 Store.acc 78898%num x=Store.acc 19671%num u ->
 FixedCSRXLen.FixedCSRXLen.rv64 u ->
 Store.acc 19671%num u=addr z ->guard z x ->
 RFJointCSR.sources u x.
Proof.
 move=> Run Rules Init Seq Log Prior Warm Aligned Mode Adr Bound.
 destruct z as [i|r].
 - unfold ProtocolRun.initial_run in Init.
   exact (RFJointIdentity.source _ _ _ _ _ _ _ _ i
    (RFJointIds.initialized _ _ _ Init) Log Adr Aligned Mode).
 have Hist:=RFJointMisa.retained _ _ _ _ _ _ _ _ _ _ Run Init Seq Log.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Full [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have Link:=CSRPortAllPrior.CSRPortAllPrior.live choices effects inputs result (RFJointEight.row r)
    start p a b (c::rest) prev s0 s1 _ Run Rules Init Full Exec Ev Ew Tail Prior.
 rewrite U X.
 exact (RFJointEight.source v wv uv r Link ltac:(rewrite -X;exact Warm) Eu
   ltac:(rewrite -U;exact Adr) ltac:(rewrite -X -U;exact Aligned)
   ltac:(rewrite -U;exact Hist) ltac:(rewrite -X;exact Bound)).
Qed.
Print Assumptions source.
End RFJointAdditional.
