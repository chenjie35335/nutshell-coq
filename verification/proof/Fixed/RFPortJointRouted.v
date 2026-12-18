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
Module RFJointRouted.
Module Q:=RFJointCompressed.
Module O:=RFJointOperands.
Module D:=RFJointReads.
Module E:=RFIntegerEffects.
Module CYC:=RFJointCycle.
Inductive origin:=Direct (right:bool) | Compressed (c:Q.column) | Stack | Zero.
Definition known a:=match a with Compressed c=>List.In c Q.columns|_=>True end.
Definition number a u:=match a with
 | Direct r=>to_nat (Store.acc (D.addr r) u)
 | Compressed c=>to_nat (Store.acc (Q.addr c) u)
 | Stack=>2 | Zero=>0 end.
Definition sink a:=match a with Direct r=>D.data r|Compressed c=>Q.output c|Stack=>11596%num|Zero=>11599%num end.
Definition issued a r u w newer x older :=
 known a /\ O.access (number a u) r w newer x older.
Lemma sp:chain S.table S.base regs 64 11596%num 11595%num [::91030].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem operand choices init start xs final u w newer x older a r :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 CYC.all_before E.rules (w::newer++x::older) ->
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
 have Old:=D.H.prior _ E.verified _ _ _ _ _ _ _ Init Hist Log Earlier.
 rewrite (O.bus _ _ _ _ _ _ _ _ _ _ false r _ Init Log Access).
 destruct a as [b|c| |].
 - have H:=D.read _ E.verified _ _ _ _ _ _ _ _ _ Snap Init Hist Log Nonempty Earlier b.
   rewrite U in H. exact H.
 - have H:=Q.read Snap c K _ Old X0. rewrite U in H. exact H.
 - have B:=Old lane_2 member_2.
   have W:=path_value Snap _ _ _ _ sp.
   rewrite U in W,B. rewrite /sink W P.fit_uint_low. exact B.
 - rewrite U in X0. exact X0.
Qed.
Print Assumptions operand.
End RFJointRouted.
