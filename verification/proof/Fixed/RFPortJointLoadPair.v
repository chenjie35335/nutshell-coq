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
From NutFixed Require Import RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointBus RFPortJointImmValue RFPortJointImmPacket.
From NutFixed Require RFPortCSRRight RFPortCSRInputs CSRPortDecoderPaths CSRPortOpcode
 CSRPortQueueRead CSRPortQueuePush CSRPortQueueOrigin.
From NutFixed Require Import RFPortJointImmOwner RFPortLoadHistoryIssue RFPortLoadHistoryOffset
 RFPortLoadReference RFPortLoadHistoryLow RFPortJointOperands RFPortJointCycle RFPortLoadISAName.
From NutFixed Require Import RFPortJointReads RFPortJointMixed RFPortJointLoadReads
 RFPortJointRouted RFPortLoadISAName RFPortJointLoadIssue.
Module RFJointLoadPair.
Import RFLoadOffset ReferenceLoads.




Definition key (sp:bool):=RFLoadISAName.correct_reference_op (if sp then CLWSP else CLW).
Definition root (sp:bool):=if sp then 11596%num else 74416%num.
Definition issue (sp:bool) u w newer x older:=
 if sp then RFJointRouted.issued RFJointRouted.Stack false u w newer x older
 else exists c,List.In c RFJointLoadReads.columns /\ RFJointLoadReads.output c=74416%num /\
   RFJointOperands.access (to_nat (Store.acc (RFJointLoadReads.addr c) u)) false w newer x older.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma prime old (Valid:RFJoint.proved old) choices init start xs final u w newer x older c :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 List.In c RFJointLoadReads.columns -> RFJointOperands.access (to_nat (Store.acc (RFJointLoadReads.addr c) u)) false w newer x older ->
 Store.acc (RFJointLoadReads.output c) u=Store.acc 76117%num x.
Proof.
 move=> Init Log Earlier K Access.

   have Exec:=RFJointOperands.execution _ _ _ _ _ Log.
   have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
   have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
   have Nonempty:=RFJointOperands.samples _ _ _ _ _ _ Log.
   have X0:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Hist) Nonempty.
   have Old:=RFJointReads.H.prior _ Valid _ _ _ _ _ _ _ Init Hist Log Earlier.
   rewrite (RFJointOperands.bus _ _ _ _ _ _ _ _ _ _ false false _ Init Log Access).
   have H:=RFJointLoadReads.read Snap c K _ Old X0. rewrite U in H. exact H.
Qed.
Lemma node sp : CSRRead.hit (RFJointLoadIssue.rs (key sp)) (CSRRead.ref (root sp)).
Proof. case:sp;vm_compute;reflexivity. Qed.
Lemma read {choices phase states st te} (snap:S.snapshot choices phase states st te) sp :
 base (key sp) (C.current_values st)=C.fit (Fuint 64) (Store.acc (root sp) (C.current_values st)).
Proof.
 pose op:=key sp.
 have [_ [_ Op]]:=includes _ _ (row_ok op).
 have Ty:=RFLoadOffset.A.Types.typed snap (RFLoadOffset.A.operand (row op)) ltac:(rewrite RFLoadOffset.A.layout;apply List.in_or_app;right;apply List.in_or_app;by right).
 have [X [y [Ey V]]]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ (node sp)).
 change (Some (Store.acc (root sp) (C.current_values st))=Some y) in Ey. have Y:=Some_inj Ey. subst y. unfold base. unfold RFJointLoadIssue.rs in X,V. fold op in X,V |- *. by rewrite V -X Ty.
Qed.
Theorem low_base old (Valid:RFJoint.proved old) choices init start xs final u w newer x older sp :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 issue sp u w newer x older ->
 low 3 (Store.acc 7574%num x)=low 3 (base (key sp) u).
Proof.
 move=> Init Log Earlier Access.
 have L:Store.acc (root sp) u=Store.acc 76117%num x.
 { destruct sp.
   - exact (RFJointMixed.operand _ Valid _ _ _ _ _ _ _ _ _ _ RFJointRouted.Stack false Init Log Earlier Access).
   - have [c [K [Eq A]]]:=Access.
     change (Store.acc 74416%num u=Store.acc 76117%num x).
     rewrite -Eq. exact (prime _ Valid _ _ _ _ _ _ _ _ _ _ c Init Log Earlier K A). }
 have [p [s [i [v [_ [_ [st [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [a [b [c [vx [_ [_ [r [t [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Cut:=RFJointBus.value VX false false. cbn zeta in Cut. rewrite X1 in Cut.
 change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in Cut.
 have W:=path_value VX _ _ _ _ RFLoadIssue.left. rewrite X1 in W.
 have B:=read Snap sp. rewrite U in B.
 by rewrite B L Cut W !RFLoadOffset.T.fit_uint_low !(low_low _ (Logic.eq_refl true : 3<=64)).
Qed.
Print Assumptions low_base.
End RFJointLoadPair.
