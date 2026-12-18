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
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
Module RFJointSignaturePort.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
(* The single actual writer is obtained from reference flags in the snapshot.
   The issue/commit bridge still has to justify target and instruction kind. *)
Definition register s f :=
 if writer s is Some r then destination s r=rd s f else rd s f=0.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem footprint_from_writer {choices phase states state te} (snap:S.snapshot choices phase states state te) x f :
 let s:=C.current_values state in
 register s f -> write_target x=rd s f -> footprint s x f.
Proof.
 move=> s R Tgt. split;last exact Tgt.
 apply List.Forall_forall. move=> r Member Live. right.
 unfold register in R. rewrite (RFJointSignatureOne.actual snap r Member Live) in R. exact R.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T * seq bits)) (req:RFJoint.rule).
Definition command :=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 exists f,register u f /\ write_target x=rd u f /\
   forall lane row,List.In lane lanes -> index lane=rd u f ->
     writer u=Some row -> selected lane u=Some (row_data row) -> wrote (index lane) w=true ->
     req lane u w (x::older).
Theorem single:command -> RFJointDispatch.single choices inputs req.
Proof.
 move=> Source start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [f [Reg [Target Use]]]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u. have Snap:=RFStorage.snapshot uv.
 exists f. split;first exact (footprint_from_writer Snap x f Reg Target).
 move=> lane M Id Pulse.
 have Pos:=RFJointTicket.nonzero lane M.
 have Sel:=RFJointSignatureWinner.winner Snap lane Valid.
 unfold register in Reg.
 case R:(writer (lane_store uv))=>[r|] in Reg Sel.
 - apply (Use lane r M Id R);last exact Pulse.
   rewrite Sel /RFJointSignatureWinner.port Reg Id eqxx. reflexivity.
 - exact (False_ind _ (Pos (Logic.eq_trans Id Reg))).
Qed.
End Run.
Print Assumptions single.
End RFJointSignaturePort.
