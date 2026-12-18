From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import LSUResponseTransition LSUResponseStateCone LSUResponsePredecessor.
Module RFJointBusyOrigin.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module K:=LSUResponseStateCone.LSUResponseStateCone.
Lemma reset:chain S.table S.base regs 1 80175%num 1297%num [::18551;23512;94048].
Proof. vm_compute;reflexivity. Qed.
Lemma code finish enable valid reqready ready reqvalid pf partial a b :
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b))<>zeros 2 ->
 [::a;b]<>zeros 2 \/ reqvalid=true.
Proof.
 destruct a,b;try by left;discriminate.
 destruct reqvalid;first by right.
 by destruct reqready;move=> Bad;exfalso;apply Bad.
Qed.
Definition pending s:=Store.acc 80458%num s<>zeros 2.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem origin choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 pending (C.next_registers (view_state view)) ->
 is_zero (Store.acc 1297%num (lane_store view))=true /\
 (pending (lane_store view) \/ Store.acc 80196%num (lane_store view)=[::true]).
Proof.
 move=> Init Exec Next.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Exec.
 unfold pending in Next. rewrite Step in Next.
 case Low:(is_zero (Store.acc 80175%num (lane_store view))) in Next;last by exfalso;apply Next.
 split.
 - unfold lane_store in Low |- *. rewrite (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ reset) in Low.
   have P:chain S.table S.base regs 1 1297%num 2%num [::102334] by vm_compute;reflexivity.
   rewrite (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ P) fit_idempotent in Low.
   by rewrite (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ P).
 - have [Prior|Req]:=code _ _ _ _ _ _ _ _ _ _ Next.
   + left. have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
     { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
       unfold K.frontier;cbn [List.In];tauto. }
     by unfold pending;rewrite Curr.
   + right. subst reqvalid. eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
     unfold K.frontier;cbn [List.In];tauto.
Qed.
Print Assumptions origin.
End RFJointBusyOrigin.
