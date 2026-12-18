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
From NutFixed Require Import PCPortQueue PCPortRegisters PCPortCursor PCPortReference PCPortHistory RFPortLink.
From NutFixed Require Import RFPortJointPC RFPortJointMode RFPortJointBus RFPortJointWindow PCPortCursor.
Module RFJointCursor.
Import RFJointPC.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Lemma retire_width pc s : size (PCPortReference.PCPortReference.retire pc s) = 64.
Proof.
 rewrite /PCPortReference.PCPortReference.retire /PCPortReference.PCPortReference.sequential.
 by rewrite !T.fit_uint_low;case:(is_zero _);[|case:(is_zero _);[case:(is_zero _)|]];rewrite size_low.
Qed.
Lemma initialized choices initial xs states stores :
 logged choices initial xs states stores ->
 RFJointMode.high xs -> xs<>[::] -> exists pc,cursor stores=Some pc /\ size pc = 64.
Proof.
 move=> Log. induction Log as [|p previous past sample states st Log IH Eval Root].
 - move=> _ No. exact (False_ind _ (No Logic.eq_refl)).
 - move=> High _. cbn [cursor]. destruct p as [|first rest].
   + have [v _]:=successful_edge_view _ _ _ _ _ Eval.
     have Zero:=PCPortCursor.PCPortCursor.reset v true Eval High.
     rewrite (view_root v) in Root. have Same:=Some_inj Root. subst st.
     unfold lane_store in Zero. rewrite Zero. exists PCPortReference.PCPortReference.boot.
     split;reflexivity.
   + have [pc [Ready Width]]:=IH High ltac:(discriminate).
     rewrite Ready. case:(is_zero _).
     * exists (PCPortReference.PCPortReference.retire pc (C.current_values st)).
       exact (conj Logic.eq_refl (retire_width _ _)).
     * exists PCPortReference.PCPortReference.boot. split;reflexivity.
Qed.
Theorem before choices inputs result initial xs states u w past rest :
 generated_lo_run choices inputs=Some result ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++rest ->
 logged choices initial xs states (u::w::past) ->
 exists pc, cursor (w::past)=Some pc /\ size pc = 64 /\
 Store.acc 19147%num u=pc.
Proof.
 move=> Run Seq Log.
 have [p [prev [i [v [Tail [Eq [Shape Ev]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have H:=RFJointMode.startup _ _ _ Run.
 rewrite Seq Shape -cats1 -catA in H.
 have NZ:=RFJointBus.samples _ _ _ _ _ _ Tail.
 have Hi:RFJointMode.high p.
 { destruct p as [|first r];first exact Logic.I. exact H. }
 have [pc [Ready Width]]:=initialized _ _ _ _ _ Tail Hi NZ.
 exists pc. split;first exact Ready. split;first exact Width.
 have V:=reference _ _ _ _ _ _ _ Log Ready. by rewrite V (T.fit_at_width _ _ Width).
Qed.
Print Assumptions before.
End RFJointCursor.
