From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastLoEvaluation FastLoSegments FastKeyCertificates.

Definition nut_seg_inputs := FC.zero_sample lo_module_0_ports.
Definition nut_seg_known := map fst nut_seg_inputs ++ FC.reg_ids lo_module_0_stmts.
Definition nut_seg_initial_registers :=
 FR.initialize_regs nut_witness_choices FF.Initial [::] lo_module_0_stmts None
  (FR.L.upd_typenv_fports (filter FC.is_input lo_module_0_ports) (TE.empty _))
  (FC.input_store nut_seg_inputs) Store.empty.
Definition nut_seg_prepare ids : option indexed_segment :=
 match nut_seg_initial_registers with
 | Some (store,_) => Some (IndexedSegment ids nut_seg_known (key_set nut_seg_known)
   store (FC.type_env lo_module_0_ports lo_module_0_stmts) [::])
 | None => None end.
Definition nut_seg_memories := FC.initial_memories lo_module_0_stmts.
Definition nut_seg_child : FR.child_evaluator := fun _ _ _ => None.
Definition nut_seg_advance code count :=
 indexed_advance nut_witness_choices FF.Initial [::] [::lo_module_0]
  nut_seg_memories Store.empty nut_seg_child code count.

Lemma segment_some_injective (A : Type) (a b : A) : Some a = Some b -> a = b.
Proof. intros H. injection H. exact (fun H => H). Qed.

Lemma nut_seg_prepare_cache ids q : nut_seg_prepare ids = Some q ->
 known_cache_agrees (idx_known q) (idx_cache q).
Proof.
 unfold nut_seg_prepare.
 case: nut_seg_initial_registers => [[store registers]|]; last discriminate.
 intros Eq. have Same := segment_some_injective _ _ _ Eq.
 rewrite -Same. exact (build_known_cache_correct nut_seg_known).
Qed.
