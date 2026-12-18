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
From NutFixed Require Import RFPortJointMulSignals RFPortJointMulBusy RFPortJointMulOutput
 RFPortJointReadReset RFPortJointMulStages RFPortJointMulReset.
From NutFixed Require Import RFPortJointMulBank RFPortJointMulHold.
Module RFJointMulPhase.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointMulSignals RFJointMulBank.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition held (s:Store.t):=is_zero (Store.acc 8924%num s)=true.
Definition previous k (past:seq Store.t):= k <= size past /\ List.Forall held (take k past).
Definition phase s past (k:nat) (m:bool):=
 bank s (k != 0) (k == 1) (k == 2) (k == 3) (k == 4) m /\
 k <= 4 /\ previous k past /\ (k != 0 -> wants s=true /\ m=false).
Definition legal s past:=exists k m, phase s past k m.
Lemma idle s past m:bank s false false false false false m -> legal s past.
Proof.
 move=> B. exists 0,m. split;first exact B. split;first reflexivity.
 split;last discriminate. split;first reflexivity. rewrite take0. constructor.
Qed.
Lemma extend s past k:previous k past -> held s -> previous k.+1 (s::past).
Proof. move=> [A B] D. split;first exact A. exact (List.Forall_cons s D B). Qed.
Lemma shift s y k :
 k < 4 -> wants s=true ->
 bank y (occupied s (k != 0) (k == 4)) (request s (k != 0))
 (k == 1) (k == 2) (k == 3) (division s) ->
 bank y (k.+1 != 0) (k.+1 == 1) (k.+1 == 2) (k.+1 == 3) (k.+1 == 4) false.
Proof.
 move=> Bound V. have /andP[_ /negbTE D]:=V. rewrite /occupied /request V D.
 case:k Bound=>[|[|[|[|n]]]];try discriminate;by move=> _.
Qed.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Theorem advance past : legal x past ->
 (wants x=true -> is_zero (Store.acc 1297%num x)=true) ->
 legal y (x::past).
Proof.
 move=> [k [m [B [Bound [History Active]]]]] Low.
 have F:(k != 0 -> m=false) by move=> P; exact (proj2 (Active P)).
 have Req:(occupied x (k != 0) (k == 4)=true -> is_zero (Store.acc 1297%num x)=true).
 { move=> /andP[_ /orP[W|N]]; [exact (Low W)|exact (Low (proj1 (Active N)))]. }
 have Next:=cycle v w _ _ _ _ _ _ B Req.
 case Done:(k==4).
 - move/eqP:Done=> H. subst k. apply (idle _ _ (division x)). exact Next.
 - have Lt:k < 4 by rewrite ltn_neqAle Done Bound.
   case W:(wants x).
   + have [A [_ [_ [_ [D M]]]]]:=B. rewrite Done in D.
     have Stop:=RFJointMulOutput.stopped (PCPortRegisters.PCPortRegisters.snap v) _ _ A M F W D.
     have [Silent Carry]:=RFJointMulHold.stable v w W Stop (Low W).
     exists k.+1,false. split;first exact (shift x y k Lt W Next).
     split;first exact Lt. split;first exact (extend x _ k History Silent).
     move=> _. exact (conj Carry Logic.eq_refl).
   + have Z:k=0.
     { case T0:(k==0);first exact (eqP T0).
       have E:=proj1 (Active (negbT T0)). by rewrite E in W. }
     subst k. rewrite /request /occupied W in Next. exact (idle _ _ _ Next).
Qed.
End Step.
Theorem result {choices phase0 states state te} (snap:S.snapshot choices phase0 states state te) past:
 let s:=C.current_values state in
 legal s past -> wants s=true -> is_zero (Store.acc 8856%num s)=false -> previous 4 past.
Proof.
 move=> s [k [m [[A [_ [_ [_ [D M]]]]] [_ [History Active]]]]] W Fire.
 case Done:(k==4).
 - move/eqP:Done=> Eq. by subst k.
 - rewrite Done in D. have F:(k != 0 -> m=false) by move=> P; exact (proj2 (Active P)).
   have Stop:=RFJointMulOutput.stopped snap _ _ A M F W D. by rewrite Stop in Fire.
Qed.
Print Assumptions advance.
Print Assumptions result.
End RFJointMulPhase.
