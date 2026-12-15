From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoEvaluation NutCoreSegmentSetup NutCoreSegmentInitial NutCoreSegmentStart.
Lemma initial_success_from_raw (initial:option(Store.t*Store.t)) :
 (exists a b, initial_raw_projection initial=Some(a,b)) ->
 exists store regs,initial=Some(store,regs).
Proof.
 destruct initial as[[store regs]|].
 - intros _. exists store,regs. reflexivity.
 - intros[a[b Impossible]]. discriminate Impossible.
Qed.
Theorem nut_seg_actual_initialization_some : exists store regs,
 nut_seg_initial_registers=Some(store,regs).
Proof.
 rewrite nut_seg_compressed_initial_correct.
 apply initial_success_from_raw.
 change(exists a b,nut_seg_initial_data=Some(a,b)).
 rewrite nut_seg_initial_data_value_correct.
 exact nut_seg_initial_data_successful.
Qed.
Print Assumptions nut_seg_actual_initialization_some.
Lemma initial_store_some initial store regs : initial=Some(store,regs) ->
 initial_store_projection initial=store.
Proof. intro Same. rewrite Same. reflexivity. Qed.
Theorem nut_seg_actual_initialization_start_store : exists regs,
 nut_seg_initial_registers=Some(nut_seg_store_value,regs).
Proof.
 have [store [regs Initialized]] := nut_seg_actual_initialization_some.
 have StoreSame : nut_seg_store_value=store.
 { rewrite nut_seg_store_value_correct.
   change(initial_store_projection nut_seg_compressed_initial=store).
   apply(initial_store_some _ store regs).
   rewrite -nut_seg_compressed_initial_correct. exact Initialized. }
 exists regs. rewrite StoreSame. exact Initialized.
Qed.
Local Opaque nut_seg_start_known nut_seg_known nut_seg_store_value nut_seg_types_value nut_seg_compressed_types firrtl.LoCircuit.LoCircuit.type_env.
Theorem nut_seg_actual_preparation_some :
 nut_seg_prepare NutCoreSegmentPending.nut_segment_pending_ids=Some nut_seg_start.
Proof.
 have [regs Initialized] := nut_seg_actual_initialization_start_store.
 have Known : nut_seg_start_known=nut_seg_known := nut_seg_start_known_correct.
 have Types : nut_seg_types_value=firrtl.LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts.
 { rewrite nut_seg_types_value_correct. symmetry. exact nut_seg_compressed_types_correct. }
 unfold nut_seg_prepare. rewrite Initialized -Known -Types.
 reflexivity.
Qed.
Print Assumptions nut_seg_actual_preparation_some.
