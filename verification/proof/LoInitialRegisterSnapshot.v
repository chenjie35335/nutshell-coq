From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots.
Module LoInitialRegisterSnapshot.


Theorem successful_initial_registers choices phase fuel modules module_id path previous inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules module_id path previous inputs true=Some states ->
 exists state ports statements store,
 firrtl.LoCircuit.LoCircuit.state_at path states=Some state /\
 firrtl.LoCircuit.LoCircuit.find_module module_id modules=Some (@FInmod VarOrder.T module_id ports statements) /\
 firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path statements None
 (LoFirrtl.upd_typenv_fports (filter firrtl.LoCircuit.LoCircuit.is_input ports) (TE.empty _))
 (firrtl.LoCircuit.LoCircuit.input_store inputs) Store.empty=Some (store,firrtl.LoCircuit.LoCircuit.next_registers state).
Proof.
 destruct fuel as [|fuel]; first discriminate.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.eval_module]. intro Run.
 repeat match type of Run with
 | context [match ?test with _ => _ end] =>
 let Branch:=fresh "Branch" in destruct test eqn:Branch; cbn in Run; try discriminate end.
 all: inversion Run; subst.
 all: match goal with
 | Lookup : firrtl.LoCircuit.LoCircuit.find_module ?identifier ?modules=Some (@FInmod _ ?actual ?ports ?statements) |- _ =>
 have Identifier : actual=identifier by (eapply LoFormalSnapshots.LoFormalSnapshots.find_module_actual_identifier; exact Lookup)
 end.
 all: eexists; do 3 eexists; split; [cbn; rewrite eqseqE eqxx; reflexivity|].
 all: split; first (rewrite Identifier; reflexivity).
 all: cbn [firrtl.LoCircuit.LoCircuit.next_registers]; eassumption.
Qed.
Print Assumptions successful_initial_registers.
End LoInitialRegisterSnapshot.
