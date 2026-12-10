From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CRegisterAddSourceTags DUTRVCDestinationTag DUTBitwiseDestinationControl.
Module CRegisterAddDestinationTag.
Module O:=CRegisterAddSourceTags.CRegisterAddSourceTags.
Module B:=DUTRVCDestinationTag.DUTRVCDestinationTag.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Lemma split_rows op:B.rows=take(O.row op)B.rows++(B.condition(O.row op),2)::drop(O.row op).+1 B.rows.
Proof. destruct op;reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 O.pattern op(Store.acc 3388%num(L.lane_store view)) ->Store.acc 50303%num(L.lane_store view)=from_nat 4 2.
Proof.
 move=>Guard.
 have Conditions:forall i,i<O.row op ->is_zero(Store.acc(B.condition i)(L.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false _ i _ (O.bound op)Earlier Guard.
   by rewrite(B.actual_condition view i(ltn_trans Earlier(O.bound op)))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(L.lane_store view))=true)(take(O.row op)B.rows).
 { destruct op.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 9 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 10 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 11 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 12 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 13 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 14 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 15 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 16 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 17 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 18 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 19 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 20 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 21 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 22 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 23 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 24 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 25 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 26 Logic.eq_refl)|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 9 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 10 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 11 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 12 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 13 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 14 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 15 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 16 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 17 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 18 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 19 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 20 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 21 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 22 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 23 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 24 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 25 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 26 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 27 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 28 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 29 Logic.eq_refl)|].
   constructor.
 }
 have Active:is_zero(Store.acc(B.condition(O.row op))(L.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(B.actual_condition view _ (O.bound op))Match. }
 rewrite(proj2(B.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority B.rows(L.lane_store view))=from_nat 4 2).
 by rewrite(split_rows op)(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (B.condition(O.row op),2) _ _ Prefix Active).
Qed.
End CRegisterAddDestinationTag.
