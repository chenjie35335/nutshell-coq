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
From NutFixed Require Import RFPortJointActive RFPortJointBus RFPortJointReads RFPortJointOperands
 EventPortCommit EventPortCommitRegisters CSRPortRS1Bank CSRPortZeroRead CSRPortRS1 CSRPortLog.
Module RFJointLastRead.
Import EventPortCommitRegisters.EventPortCommitRegisters.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes.
(* At a current RS1 read, only the most recent enabled comparison for
   the actual nonzero register can still contribute its old contents. *)
Definition agrees:RFJoint.rule:=fun e y w past=>
 low 64 (Store.acc (reference_source e y) y)=source (latest (index e) (w::past)).
Lemma sound:RFJoint.proved agrees.
Proof. move=> choices start xs states e w past phase sample final v Log Good. exact Good. Qed.
Fixpoint recent e (stores:seq Store.t):Prop:=match stores with
 |[::]=>True
 |y::rest=>if is_zero (Store.acc 11610%num y) then recent e rest
           else match rest with [::]=>True |w::past=>agrees e y w past end
 end.
Lemma saved e choices initial input xs states st :
 List.In e lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFTrace.history choices initial xs states st ->
 exists stores, logged choices initial xs states stores /\
  (recent e stores ->low 64 (Store.acc (state_reg e) (C.next_registers st))=RFJoint.before (index e) stores).
Proof.
 move=> Member Init Hist. induction Hist as [st Root Zero|p prev old j states st Trace IH Eval Root Update].
 - have [r [H [Cur Next]]]:=RFStorage.initial e choices input initial Member Init.
   rewrite Root in H. have Eq:=Some_inj H. subst r.
   exists [::]. split;first constructor. move=> _. rewrite Next. exact RFJoint.low_zero.
 have [past [Log Earlier]]:=IH.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have H:=view_root v. rewrite Root in H. have Eq:=Some_inj H. subst st.
 have L:=RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root.
 have [other [Logged [Old [_ [Current _]]]]]:=RFJoint.both_banks agrees sound e _ _ _ _ _ _ Member Init
   (RFTrace.cycle _ _ _ _ _ _ _ _ Trace Eval Root Update).
 have EqS:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Logged L. subst other.
 pose y:=lane_store v.
 exists (y::past). split;first exact L.
 move=> Taken.
 have Match:low 64 (Store.acc (reference_source e y) y)=source (latest (index e) past).
 { cbn [recent] in Taken. case Flag:(is_zero (Store.acc 11610%num y)) in Taken.
   - apply (RFJoint.update_from_controls agrees sound e _ _ _ _ past _ _ _ v Log).
     + have [_ [_ [At _]]]:=RFJoint.both_banks agrees sound e _ _ _ _ _ _ Member Init Trace.
       rewrite (RFStorage.carry v e _ Member At). exact (Earlier Taken).
     apply (RFJointActive.step agrees e _ _ _ _ _ _ _ Init L).
     destruct past as [|w [|x tail]];try exact Logic.I.
     move=> Live. exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Flag) Live))).
   destruct past as [|w older];last exact Taken.
   have Cold:=RFJointActive.initial_bank _ _ _ _ _ _ ValidCommit Init L.
   have Live:=EventPortCommit.EventPortCommit.from_reference (RFStorage.snapshot v) Flag.
   cbn [reg] in Cold. by rewrite Cold in Live. }
 rewrite (RFStorage.transition v e Member).
 change (low 64 (if is_zero (Store.acc 8544%num y) then
   if is_zero (Store.acc 10430%num y) then low 64 (Store.acc (reference_source e y) y)
   else low 64 (Store.acc (RFTrace.bank (index e)) y) else nseq 64 false)=prior (index e) y past).
 rewrite /prior. case:(is_zero (Store.acc 8544%num y));last exact RFJoint.low_zero.
 case:(is_zero (Store.acc 10430%num y)).
 - rewrite Match. exact (RFJoint.low_source _).
 change (Store.acc (RFTrace.bank (index e)) y=source (latest (index e) past)) in Current.
 by rewrite Current !RFJoint.low_source.
Qed.
Theorem current e choices initial input xs states st stores:
 List.In e lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFTrace.history choices initial xs states st ->logged choices initial xs states stores ->
 recent e (behead stores) ->
 low 64 (Store.acc (state_reg e) (C.current_values st))=RFJoint.before (index e) (behead stores).
Proof.
 move=> Member Init Hist Log.
 destruct Hist as [st Root Zero|p prev old j states st Trace Eval Root Update].
 - have Eq:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log (RFObservation.empty _ _). subst stores.
   have [r [H [Cur Next]]]:=RFStorage.initial e choices input initial Member Init.
   rewrite Root in H. have E:=Some_inj H. subst r.
   move=> _. rewrite Cur. exact RFJoint.low_zero.
 have [past [Earlier Stored]]:=saved _ _ _ _ _ _ _ Member Init Trace.
 have L:=RFObservation.append _ _ _ _ _ _ _ _ Earlier Eval Root.
 have Eq:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log L. subst stores.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have H:=view_root v. rewrite Root in H. have E:=Some_inj H. subst st.
 have [_ [_ [At _]]]:=RFJoint.both_banks agrees sound e _ _ _ _ _ _ Member Init Trace.
 move=> Taken. rewrite (RFStorage.carry v e _ Member At). exact (Stored Taken).
Qed.
Definition requested y past:=forall e,List.In e lanes ->
 index e=to_nat (Store.acc 26367%num y) ->recent e past.
Theorem read choices initial input xs states st u past phase te (snap:S.snapshot choices phase states st te):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFTrace.history choices initial xs states st ->logged choices initial xs states (u::past) ->
 C.current_values st=u ->requested u past ->
 Store.acc 30773%num u=CSRPortRS1Bank.CSRPortRS1Bank.select (fun i=>RFJoint.before i past) (Store.acc 26367%num u).
Proof.
 move=> Init Hist Log Eq Need. subst u.
 have W:size (Store.acc 26367%num (C.current_values st))=5:=RFJointReads.widths snap false.
 have X:=(proj2 (RFJointReads.zero _ _ _ _ _ _ Init Hist)) (RFJointBus.samples _ _ _ _ _ _ Log).
 pose a:=Store.acc 26367%num (C.current_values st).
 have Enc:=from_nat_to_nat a. have Bound:=to_nat_bounded a.
 unfold a in Enc,Bound. rewrite W in Enc,Bound.
 rewrite /CSRPortRS1Bank.CSRPortRS1Bank.select. case Z:(to_nat (Store.acc 26367%num (C.current_values st))==0).
 - rewrite (eqP Z) in Enc. exact (CSRPortZeroRead.CSRPortZeroRead.zero snap X (Logic.eq_sym Enc)).
 have Pos:0<to_nat a by rewrite /a lt0n Z.
 have [e [Member Id]]:=CSRPortRS1Bank.CSRPortRS1Bank.entry_at _ Pos Bound.
 have Addr:a=from_nat 5 (index e) by rewrite Id.
 have Value:=current _ _ _ _ _ _ _ _ Member Init Hist Log (Need _ Member Id).
 rewrite (CSRPortRS1.CSRPortRS1.read snap e Member Addr) Value Id. reflexivity.
Qed.
Theorem operand choices init start xs final y w x older:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (y::w::x::older) ->
 requested y (w::x::older) ->RFJointOperands.issued false y w [::] x older ->
 Store.acc 30773%num y=Store.acc 76117%num x.
Proof.
 move=> Init Log Need Issue.
 have Exec:=RFJointBus.execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
 have Ref:=read _ _ _ _ _ _ _ _ _ _ Snap Init Hist Log U Need.
 rewrite Ref. symmetry. exact (RFJointBus.bus _ _ _ _ _ _ _ [::] x older false false _ Init Log Issue).
Qed.
End RFJointLastRead.
Definition last_read_audit:=
 (@RFJointLastRead.saved,@RFJointLastRead.current,@RFJointLastRead.read,@RFJointLastRead.operand).
Print Assumptions last_read_audit.
