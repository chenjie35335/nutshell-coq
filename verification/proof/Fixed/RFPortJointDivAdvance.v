From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CheckerRows CheckerSnapshot CheckerWiring ForwardNodes
 RFPortJointDivTypes RFPortJointDivCounter RFPortJointDivTerminal.
From NutFixed Require Import RFPortJointDivDrive RFPortJointDivSignals RFPortJointDivControl
 RFPortJointDivRegister RFPortJointMulStages RFPortJointMulOutput RFPortJointMulSignals.
Module RFJointDivAdvance.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ForwardNodes
 RFJointDivSignals RFJointDivControl RFJointMulSignals.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Lemma p1297:chain S.table S.base regs 1 1297%num 2%num [::102334].
Proof. vm_compute;reflexivity. Qed.
Definition shape s n m:=
 Store.acc 79724%num s=from_nat 3 n /\ size (Store.acc 79712%num s) = 6 /\
 Store.acc 79598%num s=[::m].
Lemma initial {choices phase start init i0 s0}
 (v:edge_view choices phase start i0 s0):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 shape (lane_store v) 0 false.
Proof.
 move=> Init.
 have [a [A [_ X]]]:=RFJointDivRegister.initialized _ _ _ Init.
 have [b [B [_ Y]]]:=RFJointDivCounter.initialized _ _ _ Init.
 have [c [D [_ Z]]]:=RFJointMulStages.Mode.initialized _ _ _ Init.
 split;first exact (Logic.eq_trans (RFJointDivRegister.current_carry v a A) X).
 split;last exact (Logic.eq_trans (RFJointMulStages.Mode.current_carry v c D) Z).
 exact (Logic.eq_trans (f_equal (@size bool) (Logic.eq_trans (RFJointDivCounter.current_carry v b B) Y)) (size_zeros 6)).
Qed.
Section Run.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Lemma reset: Store.acc 79608%num x=[:: ~~is_zero (Store.acc 1297%num x)].
Proof.
 unfold lane_store. rewrite (path_value snap _ _ _ _ RFJointDivDrive.reset_route) (path_value snap _ _ _ _ p1297).
 have [b E]:=ActualEdgeSnapshot.fit_bit (Store.acc 2%num (C.current_values (view_state v))).
 rewrite E once. by destruct b.
Qed.
Lemma width_next:size (Store.acc 79712%num y) = 6.
Proof.
 rewrite (RFJointDivCounter.current_carry w _ (view_root v)) (RFJointDivDrive.next_from_raw v _ reset).
 case:(~~is_zero _);first exact (size_zeros _). exact (size_low _ _).
Qed.
Theorem drive n m:
 n<5 -> shape x n m ->
 (next_state n (wants_div x) (terminal x) != 0 -> is_zero (Store.acc 1297%num x)=true) ->
 shape y (next_state n (wants_div x) (terminal x)) (division x).
Proof.
 move=> Bound [A [B D]] Low.
 have [Ty Eq]:=RFJointDivSignals.actual snap n Bound A B 79723%num (Fuint 3)
   (from_nat 3 (next_state n (wants_div x) (terminal x))) ltac:(left;reflexivity).
 split.
 - rewrite (RFJointDivRegister.current_carry w _ (view_root v)) (RFJointDivRegister.next_value v Ty) reset.
   change (Store.acc 79723%num x=from_nat 3 (next_state n (wants_div x) (terminal x))) in Eq.
   rewrite Eq (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_from_nat 3 (next_state n (wants_div x) (terminal x)))).
   case E:(next_state n (wants_div x) (terminal x) == 0).
   + rewrite (eqP E). by case:(is_zero _).
   + by rewrite (Low (negbT E)).
 - split;first exact width_next.
   rewrite (RFJointMulStages.Mode.current_carry w _ (view_root v)) (RFJointMulStages.Mode.next_value v) /lane_store
     (RFJointMulOutput.function snap) once. reflexivity.
Qed.
Theorem count_next n m:
 n<5 -> n != 0 -> shape x n m -> is_zero (Store.acc 1297%num x)=true ->
 Store.acc 79712%num y=low 6 (if n==1 then Store.acc 79745%num x else
 if n==2 then Store.acc 79712%num x else if n==3 then Store.acc 79754%num x else Store.acc 79712%num x).
Proof.
 move=> Bound NZ [A [B D]] Low.
 have H:=RFJointDivSignals.actual snap n Bound A B.
 have Q:=proj2 (H 79738%num (Fuint 1) [::(n==0)&&wants_div x] ltac:(do 3 right;left;reflexivity)).
 rewrite (negbTE NZ) in Q.
 have R0:=reset. rewrite Low in R0.
 rewrite (RFJointDivCounter.current_carry w _ (view_root v)).
 exact (RFJointDivDrive.update v (n==1) (n==2) (n==3) R0 Q
  (proj2 (H 79742%num (Fuint 1) [::n==1] ltac:(do 4 right;left;reflexivity)))
  (proj2 (H 79747%num (Fuint 1) [::n==2] ltac:(do 5 right;left;reflexivity)))
  (proj2 (H 79753%num (Fuint 1) [::n==3] ltac:(do 6 right;left;reflexivity)))).
Qed.
End Run.
Print Assumptions drive.
Print Assumptions count_next.
End RFJointDivAdvance.
