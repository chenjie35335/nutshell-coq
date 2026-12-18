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
From NutFixed Require Import RFPortJointCompressed.
From NutFixed Require Import RFPortJointDynamic RFPortJointMultiply RFPortJointRegister RFPortJointRouted
 RFPortJointDividerRequest RFPortJointWordReads RFPortJointDividerFormat.
Module RFJointMixed.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes RFArithmetic.families.
Section Routes.
Import RFJointRouted.
Theorem operand old (Valid:RFJoint.proved old) choices init start xs final u w newer x older a r :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 CYC.all_before old (w::newer++x::older) ->
 issued a r u w newer x older ->
 Store.acc (sink a) u=Store.acc (O.port false r) x.
Proof.
 move=> Init Log Earlier [K Access].
 have Exec:=O.execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 have Nonempty:=O.samples _ _ _ _ _ _ Log.
 have X0:=proj2 (D.zero _ _ _ _ _ _ Init Hist) Nonempty.
 have Old:=D.H.prior _ Valid _ _ _ _ _ _ _ Init Hist Log Earlier.
 rewrite (O.bus _ _ _ _ _ _ _ _ _ _ false r _ Init Log Access).
 destruct a as [b|c| |].
 - have H:=D.read _ Valid _ _ _ _ _ _ _ _ _ Snap Init Hist Log Nonempty Earlier b.
   rewrite U in H. exact H.
 - have H:=Q.read Snap c K _ Old X0. rewrite U in H. exact H.
 - have B:=Old lane_2 member_2.
   have W:=path_value Snap _ _ _ _ sp.
   rewrite U in W,B. rewrite /sink W P.fit_uint_low. exact B.
 - rewrite U in X0. exact X0.
Qed.
End Routes.
Section Launch.
Import RFJointDividerRequest.
Lemma launch old (Valid:RFJoint.proved old) choices init start xs final u w past t :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::past) ->
 CYC.all_before old (w::past) -> List.In t K.tags ->
 forall x tail,request t u w past x tail -> inputs t u x.
Proof.
 move=>Init Log Earlier Tag x tail [Fire [Code [newer [Eq Both]]]]. subst past.
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::tail) Logic.eq_refl.
 have [px [sx [ix [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Take r:=O.operand _ Valid choices init start xs final u w newer x tail true r
    Init Log Earlier (Both r).
 have Left:Store.acc 30773%num u=Store.acc 76047%num x:=Take false.
 have Right:Store.acc 50550%num u=Store.acc 76046%num x:=Take true.
 subst x. unfold inputs,lhs,rhs. rewrite Left Right.
 exact (conj (Fmt.selected v false _ Tag Code) (Fmt.selected v true _ Tag Code)).
Qed.
End Launch.
Section MultiplyProof.
Import RFJointMultiply.
Theorem multiply_verified : RFJointDynamic.realizes accepts E.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e
   [k d stalls s3 s2 s1 x older Sel Hit Hist Own FU EndCode StartCode Both].
 subst past.
 have Take r := O.operand _ Valid choices init start xs final u w (stalls++[::d;s3;s2;s1]) x older true r Init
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
End MultiplyProof.
Section RegisterProof.
Import RFJointRegister.
Theorem register_verified : RFJointDynamic.realizes accepts E.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e
   [n tag x newer older Kind Sel Hit Hist Own FU Code Both].
 subst past.
 have Take r:=O.operand _ Valid choices init start xs final u w newer x older false r
    Init Log Earlier (Both r).
 have Left:Store.acc 30773%num u=Store.acc 76117%num x:=Take false.
 have Right:Store.acc 50550%num u=Store.acc 76116%num x:=Take true.
 have Fit r:C.fit (Fuint 64) (Store.acc (O.port false r) x)=Store.acc (O.port false r) x.
 { have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
   have [px [sx [ix [v [_ [_ [stx [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have H:=O.value Snap false r. cbn zeta in H. rewrite Eq in H.
   by rewrite H O.T.fit_uint_low low_low. }
 destruct Kind as [f Member Op L R|k L R|k Cases].
 - apply RFJointMultiply.inject.
   apply (J.alu _ _ _ _ f x Member Op Sel Hit Own FU Code).
   + rewrite L. exact (fitted _ _ _ _ Left (Fit false)).
   + rewrite R. exact (fitted _ _ _ _ Right (Fit true)).
 - do 9 left. right.
   apply (RFPaired.commit SH.output SH.tag SH.operands _ _ _ _ k x Sel Hit Own FU Code).
   rewrite /SH.operands L R. exact (conj Left Right).
 - do 8 left. right.
   apply (RFPaired.commit LT.output LT.tag LT.operands _ _ _ _ k x Sel Hit Own FU Code).
   split.
   + rewrite Left -O.T.fit_uint_low. exact (Fit false).
   + destruct Cases as [<-|[<-|[]]];cbn [LT.right];rewrite Right -O.T.fit_uint_low;exact (Fit true).
Qed.
End RegisterProof.
Lemma base:RFJointDynamic.realizes RFJointRegister.combined RFIntegerEffects.rules.
Proof. exact (RFJointDynamic.combine _ _ _ register_verified multiply_verified). Qed.
Print Assumptions base.
Print Assumptions launch.
Print Assumptions operand.
End RFJointMixed.
