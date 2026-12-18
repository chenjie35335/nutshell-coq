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
Module RFJointDispatch.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Section Dispatch.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T * seq bits)) (req:RFJoint.rule).
Definition single :=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 exists f,footprint u x f /\
   forall lane,List.In lane lanes -> index lane=rd u f ->
     wrote (index lane) w=true -> req lane u w (x::older).
Hypothesis policy:single.
Lemma current start xs states u past rest :
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::past) ->
 forall e,List.In e lanes -> RFJointActive.current req e u past.
Proof.
 destruct past as [|w tail];first exact (fun _ _ _ _ _ => Logic.I).
 destruct tail as [|x older];first exact (fun _ _ _ _ _ => Logic.I).
 move=> Init Full Log e In Live Fire Own EX.
 have [f [Common Route]]:=policy _ _ _ _ _ _ _ _ Init Full Log Live Fire Own EX.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u w x. exact (transfer xv wv uv req e older In Live (ex_intro _ f (conj Common (Route e In)))).
Qed.
Lemma prefix start xs states stores rest :
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states stores ->
 forall e,List.In e lanes -> RFJointActive.prefix req e stores.
Proof.
 move=> Init Full Log. revert rest Full.
 induction Log as [|p prev past sample states st Log IH Eval Root].
 - exact (fun _ _ _ _=>Logic.I).
 - move=> rest Full e Member. split.
   + refine (IH (sample::rest) _ e Member). by rewrite Full -cats1 -catA.
   + move=> _ _. exact (current _ _ _ _ _ _ Init Full
        (RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root) e Member).
Qed.
Theorem supported result :
 RFJointActive.supported req choices inputs result.
Proof.
 move=> e M st stores Root [start [Init Log]] On.
 destruct stores as [|u past];first exact (conj (fun _ _=>Logic.I) Logic.I).
 have [p [prev [i [v [Tail [U [P Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have State:=view_root v. rewrite Root in State. have Same:=Some_inj State.
 split.
 - rewrite -cats1 in P. exact (prefix _ _ _ _ _ Init P Tail).
 - rewrite Same. subst u. exact (current _ _ _ _ _ [::] Init (Logic.eq_sym (cats0 _)) Log e M).
Qed.
End Dispatch.
Print Assumptions supported.
End RFJointDispatch.
