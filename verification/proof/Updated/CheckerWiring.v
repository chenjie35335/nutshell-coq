From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic CheckerRows DUTAdd64Cone.
Import CheckerRows.CheckerRows.

(* A path runs backwards from an assertion operand to a register, a data
   selector or a computation. Only direct, width-preserving aliases qualify. *)
Record route := Route {
 target : row;
 left_source : VarOrder.T;
 left_positions : seq nat;
 right_source : VarOrder.T;
 right_positions : seq nat
}.
Definition select positions := map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions.
Definition ok_link table base regs w v (st:C.stmt) :=
 match st with
 | Snode sink (Eref x) => (v == sink) && check_wire table base x w
 | Sfcnct sink (Eref _) =>
   (v == sink) && ((~~ KeyTrie.seen sink regs) && check_wire table base sink w)
 | _ => false
 end.
Definition source (st:C.stmt) :=
 match st with Snode _ (Eref x) | Sfcnct _ (Eref x) => x | _ => 0%num end.
Fixpoint follows table base regs w v terminal (ss:seq C.stmt) :=
 match ss with
 | [::] => v == terminal
 | st::tl => ok_link table base regs w v st &&
             follows table base regs w (source st) terminal tl
 end.
Definition chain table base regs w v terminal (ps:seq nat) :=
 (0 < size ps) && (all (fun i => i < size lo_module_0_stmts) ps &&
   follows table base regs w v terminal (select ps)).
Definition checked_route table base regs path :=
 let r := target path in
 chain table base regs (width r) (lhs r) (left_source path) (left_positions path) &&
 chain table base regs (width r) (rhs r) (right_source path) (right_positions path).
Definition regs := KeyTrie.collect (C.reg_ids lo_module_0_stmts).
Lemma fitted_twice w word : C.fit (Fuint w) (C.fit (Fuint w) word) = C.fit (Fuint w) word.
Proof. apply dut_fit_at_width. by rewrite dut_fit_uint_low size_low. Qed.

Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp.
Lemma connection_pending v body :
 List.In (@Sfcnct VarOrder.T v body) lo_module_0_stmts ->
 ~~ KeyTrie.seen v regs ->
 List.In (@Sfcnct VarOrder.T v body) nut_pending.
Proof.
 unfold regs. rewrite KeyTrie.seen_collect. move=> Member Absent.
 unfold nut_pending,C.pending. apply List.filter_In. exact (conj Member Absent).
Qed.
Local Opaque C.pending.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).

Lemma hop w v st : List.In st lo_module_0_stmts -> ok_link S.table S.base regs w v st ->
 Store.acc v s = C.fit (Fuint w) (Store.acc (source st) s).
Proof.
 move=> Member Ok.
 destruct st as [|wid wt|reg|mem|inst|sink body|sink body|sink|cond yes no|clk en ret];
  try discriminate Ok.
 - destruct body as [| | | | | |x]; try discriminate Ok.
   move/andP: Ok => [/eqP Same Width]. subst v.
   have [_ [word [Ev Save]]] := S.nodes snap sink _ Member.
   change (Some (Store.acc x s) = Some word) in Ev.
   change (Store.acc sink s = C.fit (TE.vtyp x te) word) in Save.
   by rewrite Save -(Some_inj Ev) (wire snap _ _ Width).
 - destruct body as [| | | | | |x]; try discriminate Ok.
   move/andP: Ok => [/eqP Same /andP [Outside Width]]. subst v.
   have [word [Ev Save]] := S.connections snap _ _ (connection_pending _ _ Member Outside).
   change (Some (Store.acc x s) = Some word) in Ev.
   by rewrite Save -(Some_inj Ev) (wire snap _ _ Width).
Qed.

Lemma walk w terminal ss : forall v,
 (forall st, List.In st ss -> List.In st lo_module_0_stmts) ->
 follows S.table S.base regs w v terminal ss ->
 C.fit (Fuint w) (Store.acc v s) = C.fit (Fuint w) (Store.acc terminal s).
Proof.
 elim: ss => [|st tl IH] v Members.
 - by move/eqP=> ->.
 - move/andP=> [Head Tail].
   rewrite (hop w v st (Members _ (or_introl Logic.eq_refl)) Head) fitted_twice.
   eapply IH; last exact Tail. move=> node InTail. apply Members. by right.
Qed.
Lemma path_value w v terminal ps :
 chain S.table S.base regs w v terminal ps ->
 Store.acc v s = C.fit (Fuint w) (Store.acc terminal s).
Proof.
 move/andP=> [Nonempty /andP [Bounds Steps]].
 have Members : forall st, List.In st (select ps) -> List.In st lo_module_0_stmts.
 { apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts ps).
   move=> i Member. exact (N.all_list_member _ _ _ _ Bounds Member). }
 have Len : 0 < size (select ps) by rewrite /select size_map.
 destruct (select ps) as [|st tl]; first discriminate.
 move/andP: Steps=> [Head Tail].
 rewrite (hop w v st (Members _ (or_introl Logic.eq_refl)) Head).
 eapply walk; last exact Tail. move=> node InTail. apply Members. by right.
Qed.
Lemma routed_operands path :
 checked_route S.table S.base regs path ->
 Store.acc (lhs (target path)) s =
  C.fit (Fuint (width (target path))) (Store.acc (left_source path) s) /\
 Store.acc (rhs (target path)) s =
  C.fit (Fuint (width (target path))) (Store.acc (right_source path) s).
Proof.
 move/andP=> [Left Right]. split; [exact (path_value _ _ _ _ Left)|exact (path_value _ _ _ _ Right)].
Qed.
End Runtime.
