From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreSegmentCertificates FastLoSegments.
Module CSRReplayPreviousInitialization.
Definition synchronous_statement input_types (st : fstmt VarOrder.T) := match st with
 | Sreg r => match LoCircuit.LoCircuit.initialization_reset r with
   | NRst => true
   | Rst condition body => LoCircuit.LoCircuit.ready condition (map fst (TE.elements input_types)) &&
     LoCircuit.LoCircuit.ready body (map fst (TE.elements input_types)) &&
     match LoFirrtl.type_of_fexpr condition input_types with Fuint 1 => true | _ => false end end
 | _ => true end.
Definition input_types := LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports) (TE.empty _).
Lemma actual_synchronous_initializations : all (synchronous_statement input_types) NutCoreModel.lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma previous_initialization_total choices phase path input_types ss previous :
 all (synchronous_statement input_types) ss = true -> forall store regs,
 exists next_store next_regs, LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path ss (Some previous) input_types store regs = Some (next_store,next_regs).
Proof.
 induction ss as [|st tail IH]; intros Check store regs.
 - exists store,regs. reflexivity.
 - move/andP:Check=>[Head Tail].
   destruct st; try (exact (IH Tail store regs)).
   cbn [synchronous_statement] in Head.
   cbn [LoFormalCircuit.LoFormalCircuit.initialize_regs].
   case Reset:(LoCircuit.LoCircuit.initialization_reset f)=>[|condition body] in Head.
   + rewrite Reset. exact (IH Tail _ _).
   + move/andP:Head=>[Ready TypCheck].
     case Typ:(LoFirrtl.type_of_fexpr condition input_types)=>[width|width|width|width||||] in TypCheck; try discriminate.
     destruct width as [|[|width]]; try discriminate.
     rewrite Reset Ready Typ. exact (IH Tail _ _).
Qed.
Theorem actual_previous_initialization choices phase previous inputs : exists store regs,
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] NutCoreModel.lo_module_0_stmts (Some previous) input_types
 (LoCircuit.LoCircuit.input_store inputs) Store.empty = Some (store,regs).
Proof. exact (previous_initialization_total choices phase [::] input_types _ previous actual_synchronous_initializations _ _). Qed.
Print Assumptions actual_synchronous_initializations.
Print Assumptions actual_previous_initialization.
End CSRReplayPreviousInitialization.
