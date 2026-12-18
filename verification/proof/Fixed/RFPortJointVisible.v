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
From NutFixed Require Import RFPortJointDispatch RFPortJointWindow RFPortJointThree
 RFPortJointSelectedAddress RFPortJointCSR RFPortJointOldState RFPortJointWriteAtEX CSRPortPlainRead.
From NutFixed Require Import RFPortJointCSROwner RFPortJointUniform RFPortJointPlainRequest
 CSRPortStored CSRPortUniform.
Module RFJointVisible.
Import LoRunPrefixSamples.LoRunPrefixSamples CSRPortUniform.CSRPortUniform.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition plain_addr (p:CSRPortPlainRead.CSRPortPlainRead.port):=
 from_nat 12 (CSRPortPlainRead.CSRPortPlainRead.number p).
Lemma distinct r p : addr r<>plain_addr p.
Proof. destruct r,p;vm_compute;discriminate. Qed.
(* An ordinary or uniform read only names the reference table entry.
   The physical register, visible mask, writeback unit and DUT address
   are all recovered from this run. *)
Definition known e u (_:Store.t) (_:seq Store.t) :=
 exists k, selected e u=Some (RFJointCSR.output k) /\
 ((exists p,Store.acc 19671%num u=plain_addr p) \/
  (exists r,Store.acc 19671%num u=addr r)).
Definition remaining e u w past :=
 (forall r,Store.acc 19671%num u<>addr r) /\ RFJointOldState.remainder e u w past.
Definition requests base loads effects:=RFJointOldState.guarded
 (RFJoint.union base (RFJoint.union loads (RFJoint.union remaining known))) effects.
Definition anchors choices inputs effects :=
 forall r start (xs:seq C.sample) i0 i1 rest older s0 s1 stores,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++i0::i1::rest ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 logged choices start (rcons (rcons xs i0) i1) s1 stores ->
 RFJointCycle.all_before effects stores ->
 CSRPortStored.CSRPortStored.prior (row r) (F.Cycle (size xs).+1) (Some s0) s1.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCSROwner.owners choices inputs ->
 anchors choices inputs effects ->
 RFJointDispatch.single choices inputs (requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointPlainRequest.requests base loads effects).
Proof.
 move=> Run Owners Connected Ledger start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[[_ Csr]|Old]]]:=Route lane In Index Hit Mode Prior.
 - left. exact A.
 - right. left. exact B.
 - right. right. left. exact Csr.
 right. right.
 have [k [Sel Addr]]:=Old.
 have [Warm [Unit NZ]]:=RFJointCSROwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
   Run Owners Init Seq Log In Sel Fire.
 case:Addr=>[[p Adr]|[r Adr]].
 - right. exists k,p. exact (conj Sel (conj Unit (conj Adr NZ))).
 left. split.
 - move=> p. rewrite Adr. exact (distinct r p).
 have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZ.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Full [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have Link:=Connected r _ _ _ _ _ _ _ _ _ Init Full Exec Ev Ew Tail Prior.
 have Source:=RFJointUniform.source v wv uv r Link ltac:(rewrite -X;exact Warm) Eu
   ltac:(rewrite -U;exact Adr) ltac:(rewrite -X Aligned;exact Adr) ltac:(rewrite -U;exact Mode).
 rewrite -U -X in Source.
 exact (RFJointCSR.commit _ _ _ _ k x Sel Hit Own Unit Source).
Qed.
Print Assumptions reduce.
End RFJointVisible.
