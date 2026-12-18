From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoSettledMemorySnapshot.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 CheckerWiring MemoryDataBypass MemoryDataQueueMemory.
Module MemoryDataQueuePorts.
Import CheckerRows.CheckerRows MemoryDataBypass.MemoryDataBypass MemoryDataQueueMemory.MemoryDataQueueMemory.
Definition fields := [::StoreWidth; StoreAddress; LoadWidth; LoadAddress].
Lemma inside f : List.In f fields.
Proof. destruct f; cbn [fields List.In];tauto. Qed.
Definition is_load f := match f with LoadWidth|LoadAddress=>true|_=>false end.
Definition fire f := if is_load f then 11052%num else 10982%num.
Definition ena f := if is_load f then 11003%num else 10933%num.
Definition key f := if is_load f then 11005%num else 10935%num.
Definition allow f := if is_load f then 10997%num else 10927%num.
Definition payload f := match f with
 | StoreWidth=>10929%num | StoreAddress=>10950%num | LoadWidth=>10999%num | LoadAddress=>11020%num end.
Definition start f := match f with StoreWidth=>91455 | StoreAddress=>91439
 | LoadWidth=>91371 | LoadAddress=>91355 end.
Definition addr_pos f := if is_load f then 91325 else 91409.
Definition positions f :=
 let p := start f in let q := addr_pos f in
 [::p;(p + 1);(q + 2);q;(q + 3);if size_of (link f) == 7 then (q + 6) else (q + 4)].
Definition lit b := @Econst VarOrder.T (Fuint 1) [::b].
Definition ref v := @Eref VarOrder.T v.
Definition at_write f v body := @Snode VarOrder.T v (@Evalidif VarOrder.T (ref (fire f)) body).
Definition rows f :=
 [::@Sfcnct VarOrder.T (addr (read_port f)) (lit false);
    @Sfcnct VarOrder.T (en (read_port f)) (lit true);
    @Snode VarOrder.T (ena f) (@Emux VarOrder.T (ref (fire f)) (lit true) (lit false));
    at_write f (key f) (lit false); at_write f (allow f) (lit true);
    at_write f (payload f) (ref (incoming (link f)))].
Definition wires table base idx f :=
 let p := start f in let w := write_port f in let r := read_port f in
 chain table base idx 1 (en0 w) (ena f) [::(p + 4)] &&
 (chain table base idx 1 (addr0 w) (key f) [::(p + 3)] &&
 (chain table base idx 1 (mask w) (allow f) [::(p + 7)] &&
 (chain table base idx (size_of (link f)) (data0 w) (payload f) [::(p + 6)] &&
 ((~~ KeyTrie.seen (addr r) idx && check_wire table base (addr r) 1) &&
 (~~ KeyTrie.seen (en r) idx && check_wire table base (en r) 1))))).
Lemma validated : all (wires S.table S.base regs) fields.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : select (flatten (map positions fields)) = flatten (map rows fields).
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i=>i<n) (flatten (map positions fields)).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp.
Lemma member f x : List.In x (rows f) -> List.In x lo_module_0_stmts.
Proof.
 move=> M. apply (selected_nth_member (@Sskip VarOrder.T) _ (flatten (map positions fields))).
 - move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
 - change (List.In x (select (flatten (map positions fields)))). rewrite locations.
   destruct f; cbn [map flatten fields]; repeat (apply List.in_or_app; first [left;exact M | right]).
   all: exact M.
Qed.
Lemma memory_pending f : List.In (@Smem VarOrder.T (memory f)) (C.pending lo_module_0_stmts).
Proof. unfold C.pending. apply List.filter_In. split; first exact (actual_member f).
 by destruct f.
Qed.
Definition cell f memories := C.get_memory (mid (memory f)) memories [::false].
Definition previous_ram prev := match C.state_at [::] prev with
 | Some prior => C.next_memories prior | None => C.initial_memories lo_module_0_stmts end.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma constant f v b : List.In (@Sfcnct VarOrder.T v (lit b)) (rows f) ->
 ~~ KeyTrie.seen v regs && check_wire S.table S.base v 1 -> Store.acc v s = [::b].
Proof.
 move=> H /andP[Outside Typ].
 have [word [E V]] := S.connections snap _ _ (connection_pending _ _ (member f _ H) Outside).
 change (Some [::b] = Some word) in E. rewrite V -(Some_inj E) (wire snap _ _ Typ).
 by destruct b.
Qed.
Lemma when_active f v b : List.In (at_write f v (lit b)) (rows f) ->
 Store.acc (fire f) s = [::true] -> Store.acc v s = [::b].
Proof.
 move=> H Gate. unfold at_write,lit,ref in H.
 have [_ [word [E V]]] := S.nodes snap _ _ (member f _ H).
 cbn [F.formal_value F.formal_value_at] in E. rewrite Gate in E.
 inversion E; subst word. rewrite V. by destruct b.
Qed.
Lemma writer f bit : Store.acc (fire f) s = [::bit] ->
 Store.acc (en0 (write_port f)) s = [::bit] /\
 (bit = true -> Store.acc (mask (write_port f)) s = [::true] /\
 Store.acc (addr0 (write_port f)) s = [::false] /\
 Store.acc (data0 (write_port f)) s =
 C.fit (Fuint (size_of (link f))) (Store.acc (report (link f)) s)).
Proof.
 move=> Gate.
 have /andP [EN /andP [AD /andP [MS /andP [DA _]]]] := N.all_list_member _ _ _ _ validated (inside f).
 have /andP [Chain /andP [In _]] := N.all_list_member _ _ _ _ MemoryDataBypass.MemoryDataBypass.validated (linked f).
 split.
 - have [_ [word [E V]]] := S.nodes snap (ena f)
     (@Emux VarOrder.T (ref (fire f)) (lit true) (lit false)) (member f _ ltac:(do 2 right;by left)).
   unfold ref,lit in E,V.
   cbn [F.formal_value F.formal_value_at L.type_of_fexpr] in E. rewrite Gate in E.
   rewrite (path_value snap _ _ _ _ EN). destruct bit; inversion E; subst word; by rewrite V.
 - move=> Active. subst bit.
   have Mask := when_active f (allow f) true ltac:(do 4 right;by left) Gate.
   have Key := when_active f (key f) false ltac:(do 3 right;by left) Gate.
   have [_ [word [E V]]] := S.nodes snap (payload f)
     (@Evalidif VarOrder.T (ref (fire f)) (ref (incoming (link f)))) (member f _ ltac:(do 5 right;by left)).
   unfold ref in E,V. cbn [F.formal_value F.formal_value_at] in E. rewrite Gate in E.
   inversion E; subst word. cbn [L.type_of_fexpr] in V.
   rewrite (wire snap _ _ In) (path_value snap _ _ _ _ Chain) fitted_twice in V.
   rewrite (path_value snap _ _ _ _ MS) Mask (path_value snap _ _ _ _ AD) Key
     (path_value snap _ _ _ _ DA) V fitted_twice. by split; last split.
Qed.
Lemma reader f : Store.acc (addr (read_port f)) s = [::false] /\ Store.acc (en (read_port f)) s = [::true].
Proof.
 have /andP [_ /andP [_ /andP [_ /andP [_ /andP [AD EN]]]]] := N.all_list_member _ _ _ _ validated (inside f).
 exact (conj (constant f _ false ltac:(by left) AD) (constant f _ true ltac:(right;by left) EN)).
Qed.
End Runtime.
End MemoryDataQueuePorts.
