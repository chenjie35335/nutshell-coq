From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots.
From NutProof Require NutCoreModel NutCoreInitialMemoryWidths CSRReplayStaticAction.
Module CSRReplayInitialMemoryState.
Theorem successful_initial_memories choices phase fuel modules identifier path previous sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules identifier path previous sample true=Some states ->
 exists state ports statements,
 LoCircuit.LoCircuit.state_at path states=Some state /\
 LoCircuit.LoCircuit.find_module identifier modules=Some(@FInmod VarOrder.T identifier ports statements) /\
 LoCircuit.LoCircuit.next_memories state=LoCircuit.LoCircuit.initial_memories statements.
Proof.
 destruct fuel as[|fuel];first discriminate.
 cbn[LoFormalCircuit.LoFormalCircuit.eval_module]. intro Run.
 repeat match type of Run with
 | context[match ?test with _ => _ end] =>
   let Branch:=fresh "Branch" in destruct test eqn:Branch;cbn in Run;try discriminate end.
 all:inversion Run;subst.
 all:match goal with
 | Lookup:LoCircuit.LoCircuit.find_module ?id ?ms=Some(@FInmod _ ?actual ?ps ?ss) |- _ =>
   have Identifier:actual=id by(eapply LoFormalSnapshots.LoFormalSnapshots.find_module_actual_identifier;exact Lookup)
 end.
 all:eexists;do 2 eexists;split;[cbn;rewrite eqseqE eqxx;reflexivity|].
 all:split;first(rewrite Identifier;reflexivity).
 all:reflexivity.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports.
Theorem actual_initial_memories_typed choices phase previous sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::NutCoreModel.lo_module_0]0%num[::]previous sample true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed(LoCircuit.LoCircuit.next_memories state).
Proof.
 intros Run.
 have[state[ports[statements[Root[Lookup Memories]]]]]:=successful_initial_memories choices phase 1[::NutCoreModel.lo_module_0]0%num[::]previous sample states Run.
 have Top:LoCircuit.LoCircuit.find_module 0%num[::NutCoreModel.lo_module_0]=Some(@FInmod VarOrder.T 0%num NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts)by reflexivity.
 rewrite Top in Lookup. injection Lookup as Ports Statements. subst ports statements.
 exists state. split;first exact Root.
 rewrite Memories. intros mem Member address.
 exact(NutCoreInitialMemoryWidths.NutCoreInitialMemoryWidths.actual_initial_memory_word_width mem address Member).
Qed.
Print Assumptions actual_initial_memories_typed.
End CSRReplayInitialMemoryState.
