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
From NutFixed Require Import RFPortStorage RFPortCSRHistory EventPortSignals PCPortQueue CSRPortQueueRead CSRPortQueuePush CSRPortQueueStep CSRPortIssueRegisters CSRPortIssueCapture.
Module IssuePorts.
Module G:=CSRPortIssueRegisters.CSRPortIssueRegisters.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import RFCSRIssue.
Definition inst s := C.fit (Fuint 64) (Store.acc 8978%num s).
Definition right s := C.fit (Fuint 64) (Store.acc 8925%num s).
Definition unit s := C.fit (Fuint 3) (Store.acc 8937%num s).
Theorem ports choices initial xs states past origin phase sample final
 (v:edge_view choices phase states sample final) :
 logged choices initial xs states past -> issued past=Some origin ->
 Store.acc 76035%num (lane_store v) = inst origin /\
 Store.acc 8355%num (lane_store v) = right origin /\
 Store.acc 8367%num (lane_store v) = unit origin.
Proof.
 move=> Log Q. have H:=history choices initial _ _ Q _ _ _ _ _ v Log.
 split; last exact (conj (H G.Right) (H G.Unit)).
 have Link:=path_value (RFStorage.snapshot v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have I:Store.acc 8408%num (lane_store v)=inst origin:=H G.Inst.
 unfold lane_store in I |- *. by rewrite Link I /inst T.fit_idempotent.
Qed.
End IssuePorts.
Module RFCSRPush.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Compute both queue write pointers from actual control stores. The second
   write overrides the first in the same slot, matching the emitted mux. *)
Definition misses f b :=
 is_zero (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint (size (PCPortQueue.PCPortQueue.code f))) (Fuint 2)
   (PCPortQueue.PCPortQueue.code f) b).
Definition select f s :=
 let a := if is_zero (Store.acc 3002%num s) then None
   else if misses f (Store.acc 3223%num s) then None
   else Some (~~ is_zero (Store.acc 3334%num s)) in
 if is_zero (Store.acc 2225%num s) then None
 else if is_zero (Store.acc 2450%num s) then a
 else if misses f (Store.acc 2890%num s) then a else Some false.
Lemma hits : check_node dictionary lo_module_0_stmt_100392 &&
 check_node dictionary lo_module_0_stmt_100393.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma second : TE.vtyp 2890%num te=Fuint 2.
Proof.
 have [A B]:=andP hits. have [H _]:=andP PCPortQueue.PCPortQueue.wires.
 have [T1 _]:=S.nodes snap _ _ (find_member lo_module_0_stmt_100392 A).
 have [T2 _]:=S.nodes snap _ _ (find_member lo_module_0_stmt_100393 B).
 cbn [LoFirrtl.type_of_fexpr] in T1,T2. rewrite T2 T1 (wire snap _ _ H). reflexivity.
Qed.
Lemma test f p : TE.vtyp p te=Fuint 2 ->
 is_zero (C.value (PCPortQueue.PCPortQueue.cond f p) s te)=misses f (Store.acc p s).
Proof.
 move=> Ty. unfold PCPortQueue.PCPortQueue.cond,PCPortQueue.PCPortQueue.ref. rewrite LoExpressionFacts.value_binary T.value_literal T.value_ref.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Ty subnn zext0. reflexivity.
Qed.
Lemma port f : select_source f s te = select f s.
Proof. by rewrite /select_source (test f _ second) (test f _ (PCPortQueue.PCPortQueue.pointer snap)). Qed.
End Runtime.
Fixpoint written f (past:seq Store.t) : option (Store.t * bool) :=
 if past is x::xs then
   if is_zero (Store.acc 2%num x) then
     if select f x is Some p then Some (x,p) else written f xs
   else None
 else None.
Fixpoint issued f (past:seq Store.t) :=
 if past is x::xs then
   if is_zero (Store.acc 8924%num x) then issued f xs
   else written f xs
 else None.
Lemma capture choices initial past f packet p :
 written f past=Some (packet,p) ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 forall z, retained (z,f) (lane_store v)=decoded z p packet.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [written]. case Rst:(is_zero _); last discriminate.
 case Port:(select f s)=>[q|]; move=> Eq xs states phase sample final v Log z;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 subst s; have Step:=CSRPortQueueStep.CSRPortQueueStep.step w v f Rst z;
 have Tag:select_source f (lane_store w) (view_types w)=select f (lane_store w)
   := (port (RFStorage.snapshot w) f);
 rewrite Tag Port in Step.
 - injection Eq as V P. subst packet. subst p. exact Step.
 - exact (Logic.eq_trans Step (IH Eq _ _ _ _ _ w Tail z)).
Qed.
End RFCSRPush.
Module RFCSRInstruction.
Lemma stored past f packet p : RFCSRPush.written f past=Some (packet,p) -> List.In packet past.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRPush.written]. case:(is_zero _); last discriminate.
 case:(RFCSRPush.select f s)=>[q|].
 - move=> Eq. injection Eq as Val P. by left.
 - move=> Eq. right. exact (IH Eq).
Qed.
Lemma issued past f packet p : RFCSRPush.issued f past=Some (packet,p) -> List.In packet past.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRPush.issued]. case:(is_zero _); move=> Eq; right.
 - exact (IH Eq).
 - exact (stored _ _ _ _ Eq).
Qed.
Lemma logged_snap choices initial past packet :
 List.In packet past ->
 forall xs states, logged choices initial xs states past ->
 exists phase st te end_states, S.snapshot choices phase end_states st te /\ C.current_values st=packet.
Proof.
 induction past as [|s ss IH]; first by [].
 move=> In xs states Log.
 have [p [pre [i [w [Tail [_ [st [te [Snap Val]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 case:In=>Eq.
 - subst s. exists (F.Cycle (size p)), st, te, states. by split.
 - exact (IH Eq _ _ Tail).
Qed.
End RFCSRInstruction.
Module RFLoadDispatch.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Lemma fields choices initial past issue f pkt p :
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 forall xs states, logged choices initial xs states past ->
 forall z, Store.acc (output z) issue=decoded z p pkt.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRIssue.issued RFCSRPush.issued]. case E:(is_zero _); move=> Eq Src Pos xs states Log z;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - exact (IH Eq Src Pos _ _ Tail z).
 - have V:=Some_inj Eq. subst issue. subst s.
   have H:retained (z,f) (lane_store w)=decoded z p pkt:=
     RFCSRPush.capture _ _ _ _ _ _ Src _ _ _ _ _ w Tail z.
   exact (Logic.eq_trans (joint (RFStorage.snapshot w) f Pos z) H).
Qed.
End RFLoadDispatch.
Print Assumptions RFLoadDispatch.fields.
