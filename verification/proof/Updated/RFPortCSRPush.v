From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutProof Require ValueFlowCertificates.
From NutUpdated Require Import RFPortCSR64 RFPortCSRAddress RFPortCSRHistory RFPortCSRUnit.
From NutUpdated Require Import RFPortCSROwned RFPortCSRRight.
From NutUpdated Require CSRPortQueueRead PCPortQueue.
From NutUpdated Require Import RFPortCSRQueue.
From NutUpdated Require CSRPortQueuePush CSRPortQueueStep.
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
Lemma hits : check_node dictionary lo_module_0_stmt_100374 &&
 check_node dictionary lo_module_0_stmt_100375.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma second : TE.vtyp 2890%num te=Fuint 2.
Proof.
 have [A B]:=andP hits. have [H _]:=andP PCPortQueue.PCPortQueue.wires.
 have [T1 _]:=S.nodes snap _ _ (find_member lo_module_0_stmt_100374 A).
 have [T2 _]:=S.nodes snap _ _ (find_member lo_module_0_stmt_100375 B).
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
Definition input_packet packet p :=
 decoded SrcKind p packet=[::true] /\ decoded RfSrc p packet=zeros 5 /\
 decoded FunctionalUnit p packet=from_nat 3 3 /\
 decoded Immediate p packet=sext 52 (RFCSRAddress.A.address (RFCSRAddress.J.payload (decoded Instruction p packet))).
Lemma rewind choices initial past issue f packet p :
 RFCSRIssue.issued past=Some issue -> issued f past=Some (packet,p) ->
 forall xs states, logged choices initial xs states past ->
 input_packet packet p -> RFCSRQueue.slot_packet issue f.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRIssue.issued issued]. case E:(is_zero _); move=> Eq Src xs states Log P;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - exact (IH Eq Src _ _ Tail P).
 - have V:=Some_inj Eq. subst issue. subst s.
   have H z:RFCSRQueue.field_at (lane_store w) f z=decoded z p packet:=
     capture _ _ _ _ _ _ Src _ _ _ _ _ w Tail z.
   unfold RFCSRQueue.slot_packet. by rewrite !H.
Qed.
Inductive accepts e s prev : seq Store.t -> Prop :=
 | commit k origin rest issue f packet p :
   selected e s = Some (RFCSR.output k) -> wrote (index e) prev = true ->
   RFCSRIssue.issued rest=Some issue ->
   Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
   issued f rest=Some (packet,p) ->
   input_packet packet p -> CSRXLen.rv64 s ->
   CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) origin) ->
   accepts e s prev (origin::rest).
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final u Log Event.
 destruct Event as [k origin rest issue f packet p Sel Hit Issued Pos Write Packet Mode Align].
 have [ys [prior Prior]]:=RFProduct.suffix _ _ _ _ _ Log [::prev;origin] rest Logic.eq_refl.
 have Valid:=rewind _ _ _ _ _ _ _ Issued Write _ _ Prior Packet.
 apply (RFCSRQueue.checked _ _ _ _ _ _ _ _ _ _ u Log).
 exact (RFCSRQueue.commit _ _ _ k _ _ _ _ Sel Hit Issued Pos Valid Mode Align).
Qed.
Print Assumptions capture.
Print Assumptions checked.
End RFCSRPush.
