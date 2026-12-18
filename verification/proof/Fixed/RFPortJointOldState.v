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
From NutFixed Require Import RFPortJointPlain RFPortJointCSR RFPortJointThree RFPortJointWindow RFPortJointMode RFPortJointStrict RFPortJointWriteAtEX
 CSRPortAnchors CSRPortPlainRead.
Module RFJointOldState.
Import LoRunPrefixSamples.LoRunPrefixSamples CSRPortPlainRead.CSRPortPlainRead.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
(* This branch does not consume any GPR data, CSR readback equality,
   address implementation, or old-state coherence. *)
Definition plain e u w (past:seq Store.t) :=
 match past with
 | [::] => False
 | x::_ => exists k r,
  selected e u=Some (RFJointCSR.output k) /\
  RFJointWriteAtEX.writes (index e) x = true /\
  Store.acc 8279%num w=from_nat 3 3 /\
  Store.acc 19671%num u=from_nat 12 (number r) /\
  Store.acc 78898%num x=from_nat 12 (number r)
 end.
Definition remainder e u w past :=
 (forall r,Store.acc 19671%num u<>from_nat 12 (number r)) /\ RFJointCSR.accepts e u w past.
Definition guarded incoming outgoing:=RFJointMode.guarded (RFJointStrict.conditional incoming outgoing).
Definition requests base loads:=RFJoint.union base (RFJoint.union loads (RFJoint.union remainder plain)).
Section Transfer.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)).
Variables (base loads effects:RFJoint.rule).
Definition anchors :=
 forall start (xs:seq C.sample) i0 i1 rest older s0 s1 stores,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++i0::i1::rest ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 logged choices start (rcons (rcons xs i0) i1) s1 stores ->
 RFJointCycle.all_before effects stores ->
 CSRPortAnchors.CSRPortAnchors.prior (F.Cycle (size xs).+1) s0 s1.
Theorem refine_old : anchors ->
 RFJointWindow.refines choices inputs (guarded (requests base loads) effects)
    (guarded (RFJoint.union base (RFJoint.union loads RFJointCSR.accepts)) effects).
Proof.
 move=> Window start xs states u w x past rest Init Full Log e Ctrl Live Fire Own Ex.
 have [Idle|Hit]:=Ctrl Live Fire Own Ex;first by left.
 right. move=> Mode Prior.
 have [A|[B|[[_ Csr]|Old]]]:=Hit Mode Prior.
 - by left.
 - by right;left.
 - by right;right.
 right. right.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 have Connected:=Window _ _ _ _ _ _ _ _ _ Init Seq Exec Ev Ew Tail Prior.
 have [k [r [Sel [Enabled [Unit [Adr Addr]]]]]]:=Old.
 have Visible:=RFJointPlain.source v wv uv r Connected Eu
   ltac:(rewrite -U;exact Adr) ltac:(rewrite -X;exact Addr) ltac:(rewrite -U;exact Mode).
 have [_ Writes]:=RFJointWriteAtEX.actual v wv uv (index e) ltac:(rewrite -U;exact Live).
 rewrite -W -X in Writes. rewrite -U -X in Visible.
 exact (RFJointCSR.commit _ _ _ _ k x Sel (Logic.eq_trans Writes Enabled) Own Unit Visible).
Qed.
End Transfer.
Print Assumptions refine_old.
End RFJointOldState.
