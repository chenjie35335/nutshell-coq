From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot CheckerRows CSRRegister X0Logic X0Derivation X0Certificate.

Module X0Observation.
Import X0Logic.X0Logic X0Derivation.X0Derivation X0Certificate.X0Certificate.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table S.base TE.vtyp positions rules.
Lemma member st : List.In st selected -> List.In st lo_module_0_stmts.
Proof.
 move=> H. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 - move=> i M. exact (N.all_list_member _ _ _ _ bounded M).
 - by rewrite actual.
Qed.
Lemma present st : List.In st endpoints -> List.In st lo_module_0_stmts.
Proof. move=> M. apply member. apply List.in_or_app. by right. Qed.
Lemma pending v e : List.In (@Sfcnct VarOrder.T v e) endpoints ->
 List.In (@Sfcnct VarOrder.T v e) nut_pending.
Proof.
 move=> M. unfold nut_pending, C.pending. apply List.filter_In. split; first exact (present _ M).
 have U : List.In (@Sfcnct VarOrder.T v e) selected by apply List.in_or_app; right.
 exact (N.all_list_member _ _ _ _ supported_all U).
Qed.
Local Opaque C.pending.

Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma width v : List.In v wires -> TE.vtyp v te = Fuint 64.
Proof. move=> M. exact (Q.wire snap v 64 (N.all_list_member _ _ _ _ typed M)). Qed.
Lemma constant v : List.In (node v (@Econst VarOrder.T (Fuint 64) (zeros 64))) endpoints -> at_zero s v.
Proof.
 move=> M. have Eq := S.nodes snap v _ (present _ M).
 have [_ V] := Z.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 exists 64. exact V.
Qed.
Lemma transferred v x : List.In (@Sfcnct VarOrder.T v (ref x)) endpoints ->
 List.In v wires -> at_zero s x -> Store.acc v s = zeros 64.
Proof.
 move=> M W. exact (conn _ _ _ _ v x (S.connections snap v _ (pending _ _ M)) (width v W)).
Qed.
Lemma copied v x : List.In (node v (ref x)) endpoints -> at_zero s x -> at_zero s v.
Proof. move=> M. exact (alias _ _ _ _ v x (S.nodes snap v _ (present _ M))). Qed.
Lemma transition : at_zero s 19286%num -> at_zero s 19142%num.
Proof.
 move=> H. apply (sound choices phase te s rules _ _ ready).
 - move=> v e M. apply (S.nodes snap). apply member. apply List.in_or_app. by left.
 - move=> v. rewrite in_cons in_nil orbF. move/eqP=> ->. exact H.
Qed.
Lemma operands : Store.acc 11599%num s = zeros 64 ->
 Store.acc 9937%num s = Store.acc 10655%num s /\
 (forall env, zero (C.value drive s env)).
Proof.
 move=> Base.
 have A := constant 81205%num ltac:(by left).
 have B := transferred 8610%num 81205%num ltac:(right; by left) ltac:(by left) A.
 have D := copied 8245%num 8610%num ltac:(do 2 right; by left) (ex_intro _ 64 B).
 have E := transferred 8246%num 8245%num ltac:(do 3 right; by left) ltac:(right; by left) D.
 have G := copied 9599%num 8246%num ltac:(do 4 right; by left) (ex_intro _ 64 E).
 have H := transferred 9600%num 9599%num ltac:(do 5 right; by left) ltac:(do 2 right; by left) G.
 have DUT := transferred 9937%num 9600%num ltac:(do 6 right; by left) ltac:(do 3 right; by left) (ex_intro _ 64 H).
 have I0 := transferred 11600%num 11599%num ltac:(do 7 right; by left) ltac:(do 4 right; by left) (ex_intro _ 64 Base).
 have Init := copied 19286%num 11600%num ltac:(do 8 right; by left) (ex_intro _ 64 I0).
 have Step := copied 13803%num 19142%num ltac:(do 9 right; by left) (transition Init).
 have Next := transferred 12624%num 13803%num ltac:(do 10 right; by left) ltac:(do 5 right; by left) Step.
 have Ref := transferred 10655%num 12624%num ltac:(do 11 right; by left) ltac:(do 6 right; by left) (ex_intro _ 64 Next).
 split; first by rewrite DUT Ref.
 have Sync := transferred 10427%num 9937%num ltac:(do 12 right; by left) ltac:(do 7 right; by left) (ex_intro _ 64 DUT).
 have Feedback := both choices phase te s 12148%num 10430%num 10427%num 12624%num
  (S.nodes snap _ _ (present _ ltac:(do 13 right; by left))) (ex_intro _ 64 Sync) (ex_intro _ 64 Next).
 have Reset := constant 12149%num ltac:(do 14 right; by left).
 move=> env. exact (select_zero env s _ _ _ (fun _ => Reset) Feedback).
Qed.
End Runtime.
End X0Observation.
