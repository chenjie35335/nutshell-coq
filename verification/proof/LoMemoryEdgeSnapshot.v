From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots.
Module LoMemoryEdgeSnapshot.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
(* A successful hardware edge commits the actual memory writers.  This
   projection is absent from the register-only edge_view. *)
Lemma successful_memory_edge choices phase fuel modules module_id path previous inputs states :
 R.eval_module choices phase fuel modules module_id path previous inputs false = Some states ->
 exists state ports statements known,
 C.state_at path states = Some state /\
 C.find_module module_id modules = Some (@FInmod VarOrder.T module_id ports statements) /\
 C.edge_memories statements known (C.current_values state)
 (match C.state_at path previous with Some prev => C.next_memories prev | None => C.initial_memories statements end)
 (match C.state_at path previous with Some prev => C.next_reads prev | None => Store.empty end) =
 Some (C.next_memories state,C.next_reads state).
Proof.
 destruct fuel as [|fuel]; first discriminate.
 cbn [R.eval_module]. intro Run.
 repeat match type of Run with
 | context [match ?test with _ => _ end] =>
   let Branch := fresh "Branch" in destruct test eqn:Branch; cbn in Run; try discriminate
 end.
 all: inversion Run; subst.
 all: match goal with
 | Lookup : C.find_module ?identifier ?modules = Some (@FInmod _ ?actual ?ports ?statements) |- _ =>
 let Equal := fresh "Identifier" in
 have Equal : actual = identifier by (eapply LoFormalSnapshots.LoFormalSnapshots.find_module_actual_identifier; exact Lookup);
 subst actual
 end.
 all: eexists; do 3 eexists; split; [cbn; rewrite eqseqE eqxx; reflexivity|].
 all: split; first (rewrite Identifier; reflexivity).
 all: repeat match goal with
 | Lookup : C.state_at ?path ?previous = ?value |- context [C.state_at ?path ?previous] => rewrite Lookup
 end.
 all: cbn [C.current_values C.next_memories C.next_reads]; eassumption.
Qed.
(* Successful single-writer edges preserve every other cell, and select
   exactly the fitted payload at an enabled write address. No clock or bus
   assumption is added: success itself discharged clock/range checks. *)
Lemma single_writer_contents port mem store before after used :
 C.writes [::port] mem store before used = Some after ->
 forall address, after address =
 if (Store.acc (en0 port) store == [::false]) ||
    (Store.acc (mask port) store == [::false]) then before address
 else if address == Store.acc (addr0 port) store
      then C.fit (data_type mem) (Store.acc (data0 port) store)
      else before address.
Proof.
 cbn [C.writes].
 case Disabled: ((Store.acc (en0 port) store == [::false]) ||
   (Store.acc (mask port) store == [::false])).
 - by move=> [= <-] address.
 - case Clock: (Store.acc (clk0 port) store != [::true]); first discriminate.
   case Valid: ((Store.acc (en0 port) store == [::true]) &&
     (Store.acc (mask port) store == [::true]) &&
     (to_nat (Store.acc (addr0 port) store) < depth mem) &&
     ~~ (Store.acc (addr0 port) store \in used)); last discriminate.
   move=> [= <-] address. reflexivity.
Qed.
Print Assumptions single_writer_contents.
Print Assumptions successful_memory_edge.
End LoMemoryEdgeSnapshot.
