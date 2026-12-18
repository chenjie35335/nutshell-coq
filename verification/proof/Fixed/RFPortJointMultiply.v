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
Module RFJointMultiply.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module J:=RFJoint.
Module O:=RFJointOperands.
Module CYC:=RFJointCycle.
Module E:=RFIntegerEffects.
Module A:=RFArithmetic.
Module M:=RFMulMore.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes A.families.
Inductive op := MUL | MULHU | More (k:M.kind).
Definition tag x:=match x with MUL=>0|MULHU=>3|More k=>M.tag k end.
Definition output x:=match x with MUL=>52053%num|MULHU=>51691%num|More k=>M.output k end.
Definition narrow := A.Family A.MulLo 52053%num 52052%num 52054%num 52056%num 52055%num 30773%num 50550%num.
Definition upper := A.Family A.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num.
Local Transparent A.families.
Lemma first : List.In narrow A.families.
Proof. right. by left. Qed.
Lemma second : List.In upper A.families.
Proof. by left. Qed.
Local Opaque A.families.
Inductive accepts e u w past : Prop :=
 | commit k d stalls s3 s2 s1 x older :
   selected e u = Some (output k) -> wrote (index e) w=true ->
   past=stalls++d::s3::s2::s1::x::older -> owner past=Some d ->
   Store.acc 8279%num w=from_nat 3 (code MduLane) ->
   Store.acc 76045%num d=from_nat 7 (tag k) ->
   Store.acc 76045%num x=from_nat 7 (tag k) ->
   (forall r,O.issued r u w (stalls++[::d;s3;s2;s1]) x older) ->
   accepts e u w past.
Lemma inject e u w past : J.arithmetic e u w past -> E.rules e u w past.
Proof.
 move=> Base. do 10 left. exact Base.
Qed.
Theorem verified : CYC.interprets accepts.
Proof.
 move=> choices init start xs final u w past Init Log Earlier e
   [k d stalls s3 s2 s1 x older Sel Hit Hist Own FU EndCode StartCode Both].
 subst past.
 have Take r := O.operand _ E.verified choices init start xs final u w (stalls++[::d;s3;s2;s1]) x older true r Init
   ltac:(by rewrite -catA) ltac:(by rewrite -catA) (Both r).
 have L:Store.acc 30773%num u=Store.acc 76047%num x:=Take false.
 have R:Store.acc 50550%num u=Store.acc 76046%num x:=Take true.
 have Fit r : C.fit (Fuint 64) (Store.acc (O.port true r) x)=Store.acc (O.port true r) x.
 { have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log
    (u::w::stalls++[::d;s3;s2;s1]) (x::older) ltac:(by rewrite /= -catA).
   have [px [sx [ix [v [_ [_ [stx [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have H:=O.value Snap true r. cbn zeta in H. rewrite Eq in H.
   by rewrite H O.T.fit_uint_low low_low. }
 destruct k as [| |k].
 - apply inject. apply (J.multiply _ _ _ _ narrow false d s3 s2 s1 x stalls older first Logic.eq_refl
     Sel Hit Own Logic.eq_refl FU StartCode EndCode).
   + change (C.fit (Fuint 64) (Store.acc 30773%num u)=Store.acc 76047%num x). rewrite L. exact (Fit false).
   + change (C.fit (Fuint 64) (Store.acc 50550%num u)=Store.acc 76046%num x). rewrite R. exact (Fit true).
 - apply inject. apply (J.multiply _ _ _ _ upper true d s3 s2 s1 x stalls older second Logic.eq_refl
     Sel Hit Own Logic.eq_refl FU StartCode EndCode).
   + change (C.fit (Fuint 64) (Store.acc 30773%num u)=Store.acc 76047%num x). rewrite L. exact (Fit false).
   + change (C.fit (Fuint 64) (Store.acc 50550%num u)=Store.acc 76046%num x). rewrite R. exact (Fit true).
 - right. apply (RFMDU.commit M.output M.tag M.conditions _ _ _ _ k d stalls (s3::s2::s1::x::older)
      Sel Hit Logic.eq_refl Own FU EndCode).
   exists s3,s2,s1,x,older. exact (conj Logic.eq_refl (conj StartCode (conj L R))).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 CYC.supported accepts choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (CYC.generated accepts verified choices inputs result). Qed.
Print Assumptions verified.
Print Assumptions generated.
End RFJointMultiply.
