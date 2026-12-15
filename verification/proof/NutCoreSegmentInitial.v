From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastLoEvaluation FastLoSegments FastKeyCertificates NutCoreSegmentSetup NutCoreSegmentCertificates MapCheckpoints.

Definition nut_seg_compressed_initial :=
 firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs nut_witness_choices firrtl.LoFormalExpr.LoFormalExpr.Initial [::] nut_segment_registers None
  (firrtl.LoFormalCircuit.LoFormalCircuit.L.upd_typenv_fports (filter firrtl.LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
  (firrtl.LoCircuit.LoCircuit.input_store nut_seg_inputs) Store.empty.
Lemma nut_seg_compressed_initial_correct :
 nut_seg_initial_registers = nut_seg_compressed_initial.
Proof.
 unfold nut_seg_initial_registers, nut_seg_compressed_initial.
 rewrite initialize_regs_filter nut_segment_registers_correct. reflexivity.
Qed.

Definition nut_seg_initial_data :=
 match nut_seg_compressed_initial with
 | Some (store,regs) => Some (Store.M.this store, Store.M.this regs)
 | None => None end.
Time Definition nut_seg_initial_data_value := Eval vm_compute in nut_seg_initial_data.
Lemma nut_seg_initial_data_value_correct : nut_seg_initial_data=nut_seg_initial_data_value.
Proof. Time vm_compute. reflexivity. Qed.
Lemma nut_seg_initial_data_successful : exists store regs,
 nut_seg_initial_data_value = Some(store,regs).
Proof. eexists. eexists. reflexivity. Qed.

Definition nut_seg_compressed_types := firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations.
Lemma nut_seg_compressed_types_correct :
 firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts = nut_seg_compressed_types.
Proof.
 unfold nut_seg_compressed_types. rewrite type_env_filter nut_segment_declarations_correct. reflexivity.
Qed.
Time Definition nut_seg_types_data := Eval vm_compute in VM.this nut_seg_compressed_types.
Lemma nut_seg_types_data_correct : VM.this nut_seg_compressed_types = nut_seg_types_data.
Proof. Time vm_compute. reflexivity. Qed.
Definition nut_seg_types_value := types_repack nut_seg_compressed_types nut_seg_types_data nut_seg_types_data_correct.
Lemma nut_seg_types_value_correct : nut_seg_types_value = nut_seg_compressed_types.
Proof. exact (types_repack_equal _ _ _). Qed.
