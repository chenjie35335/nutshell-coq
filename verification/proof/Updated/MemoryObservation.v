From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic CheckerRows CheckerSnapshot CSRTypePath X0Logic
 MemoryLane MemoryCertificate MemorySource.
Module MemoryObservation.
Import X0Logic.X0Logic MemoryLane.MemoryLane MemoryCertificate.MemoryCertificate MemorySource.MemorySource.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp positions widths.
Lemma member st : List.In st selected -> List.In st lo_module_0_stmts.
Proof.
 move=> H. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 - move=> i M. exact (N.all_list_member _ _ _ _ bounded M).
 - by rewrite actual.
Qed.
Lemma subset st : List.In st endpoints -> List.In st selected.
Proof. move=> H. do 3 (apply List.in_or_app; right). exact H. Qed.
Lemma pending v e : List.In (@Sfcnct VarOrder.T v e) endpoints ->
 List.In (@Sfcnct VarOrder.T v e) nut_pending.
Proof.
 move=> M. unfold nut_pending, C.pending. apply List.filter_In. split; first exact (member _ (subset _ M)).
 exact (N.all_list_member _ _ _ _ supported_all (subset _ M)).
Qed.
Local Opaque C.pending.
Section Runtime.
Context {choices phase states state te} (snap : CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma endpoint v e : List.In (node v e) endpoints -> eqn choices phase te s v e.
Proof. move=> H. exact (CheckerSnapshot.CheckerSnapshot.nodes snap v e (member _ (subset _ H))). Qed.
Lemma type1 v : List.In v wires -> TE.vtyp v te = Fuint 1.
Proof.
 move=> M. have /andP [W _] := checked.
 exact (CheckerRows.CheckerRows.wire snap v 1 (N.all_list_member _ _ _ _ W M)).
Qed.
Lemma wire_zero v x : List.In (@Sfcnct VarOrder.T v (ref x)) endpoints ->
 at_zero s x -> at_zero s v.
Proof.
 move=> M Val. have [word [E A]] := CheckerSnapshot.CheckerSnapshot.connections snap v _ (pending _ _ M).
 change (Some (Store.acc x s) = Some word) in E.
 rewrite /at_zero A -(Some_inj E). exact (fitted _ _ Val).
Qed.
Lemma wire_false v x : List.In (@Sfcnct VarOrder.T v (ref x)) endpoints ->
 List.In v wires -> at_zero s x -> bit te s v false.
Proof.
 move=> M W [k Val]. have T := type1 v W. split; first exact T.
 have [word [E A]] := CheckerSnapshot.CheckerSnapshot.connections snap v _ (pending _ _ M).
 change (Some (Store.acc x s) = Some word) in E.
 by rewrite A -(Some_inj E) T Val Z.fit_zero.
Qed.

Lemma source_zero : clean s -> at_zero s 76612%num.
Proof.
 move=> Quiet. have T := type1 75982%num ltac:(by left).
 have I := reduce _ _ _ _ 77844%num 78530%num (endpoint _ _ ltac:(by left)).
 have E := reduce _ _ _ _ 76924%num 78454%num (endpoint _ _ ltac:(right; by left)).
 apply (union_off _ _ _ _ 76612%num 77846%num 77845%num (endpoint _ _ ltac:(do 4 right; by left))).
 - apply (gate_off _ _ _ _ _ _ _ _ (endpoint _ _ ltac:(do 2 right; by left)) I T).
   move/orP: Quiet => [H|/andP [_ H]]; [by left|by right].
 - apply (gate_off _ _ _ _ _ _ _ _ (endpoint _ _ ltac:(do 3 right; by left)) E T).
   move/orP: Quiet => [H|/andP [H _]]; [by left|by right].
Qed.

Lemma predicates : Store.acc 76611%num s = zeros 1 ->
 Store.acc 10108%num s = [::true] /\ Store.acc 10115%num s = [::true].
Proof.
 move=> V.
 have A := alias _ _ _ _ 76923%num 76611%num (endpoint _ _ ltac:(do 5 right; by left)) (ex_intro _ 1 V).
 have B := wire_zero 76352%num 76923%num ltac:(do 6 right; by left) A.
 have D := wire_zero 8616%num 76352%num ltac:(do 7 right; by left) B.
 have E := alias _ _ _ _ 8181%num 8616%num (endpoint _ _ ltac:(do 8 right; by left)) D.
 have G := wire_zero 8182%num 8181%num ltac:(do 9 right; by left) E.
 have H := alias _ _ _ _ 9063%num 8182%num (endpoint _ _ ltac:(do 10 right; by left)) G.
 have I0 := wire_zero 9064%num 9063%num ltac:(do 11 right; by left) H.
 have Event := wire_false 9942%num 9064%num ltac:(do 12 right; by left) ltac:(right; by left) I0.
 split.
 - exact (proj2 (invert _ _ _ _ 10108%num _ _ (endpoint _ _ ltac:(do 13 right; by left)) Event)).
 - exact (proj2 (invert _ _ _ _ 10115%num _ _ (endpoint _ _ ltac:(do 14 right; by left)) Event)).
Qed.
Lemma aligned_type r : List.In r (stores ++ loads) -> TE.vtyp (aligned r) te = Fuint 1.
Proof.
 move=> M.
 have /andP [Available Verified] := N.all_list_member _ _ _ _ typed M.
 have Nodes v e : List.In (node v e) widths -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> H. have M0 : List.In (node v e) selected.
   { apply List.in_or_app. left. exact H. }
   exact (proj1 (CheckerSnapshot.CheckerSnapshot.nodes snap v e (member _ M0))). }
 have Agree := CSRTypePath.CSRTypePath.infer_sound te widths [::] (TE.empty _) Nodes ready
   ltac:(move=> v H; inversion H).
 exact (Logic.eq_trans (Agree _ (CSRTypePath.CSRTypePath.available _ _ Available)) (eqP Verified)).
Qed.

Lemma write_invalid : blocked s stores -> Store.acc 10103%num s = [::false].
Proof.
 move=> H.
 have T : at_zero s 19183%num.
 { apply (tree_zero choices phase te s stores 19182%num); last exact H.
   - move=> v e M. apply (CheckerSnapshot.CheckerSnapshot.nodes snap v e). apply member.
     apply List.in_or_app. right. apply List.in_or_app. by left.
   - move=> r M. apply aligned_type. apply List.in_or_app. by left. }
 have [K V] := Z.node _ _ _ _ _ _ _ (CheckerSnapshot.CheckerSnapshot.nodes snap
   19182%num bit0 (member _ ltac:(apply List.in_or_app; right; apply List.in_or_app; left; do 48 right; left; reflexivity))) Logic.eq_refl.
 have A := both _ _ _ _ 19042%num 11610%num 19183%num 19182%num (endpoint _ _ ltac:(do 15 right; by left))
   T (ex_intro _ 1 V).
 have B := alias _ _ _ _ 13838%num 19042%num (endpoint _ _ ltac:(do 16 right; by left)) A.
 have D := wire_zero 12952%num 13838%num ltac:(do 17 right; by left) B.
 exact (proj2 (wire_false 10103%num 12952%num ltac:(do 18 right; by left) ltac:(do 2 right; by left) D)).
Qed.

Lemma read_invalid : blocked s loads -> Store.acc 10112%num s = [::false].
Proof.
 move=> H.
 have T : at_zero s 19187%num.
 { apply (tree_zero choices phase te s loads 19186%num); last exact H.
   - move=> v e M. apply (CheckerSnapshot.CheckerSnapshot.nodes snap v e). apply member.
     do 2 (apply List.in_or_app; right). apply List.in_or_app. by left.
   - move=> r M. apply aligned_type. apply List.in_or_app. by right. }
 have [K V] := Z.node _ _ _ _ _ _ _ (CheckerSnapshot.CheckerSnapshot.nodes snap
   19186%num bit0 (member _ ltac:(do 2 (apply List.in_or_app; right); apply List.in_or_app; left; do 66 right; left; reflexivity))) Logic.eq_refl.
 have A := both _ _ _ _ 19044%num 11610%num 19187%num 19186%num (endpoint _ _ ltac:(do 19 right; by left))
   T (ex_intro _ 1 V).
 have B := alias _ _ _ _ 13841%num 19044%num (endpoint _ _ ltac:(do 20 right; by left)) A.
 have D := wire_zero 12955%num 13841%num ltac:(do 21 right; by left) B.
 exact (proj2 (wire_false 10112%num 12955%num ltac:(do 22 right; by left) ltac:(do 3 right; by left) D)).
Qed.
End Runtime.
End MemoryObservation.
