From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel TLBRegisterProjection.
Module TC := LoCircuit.LoCircuit.
Module TR := LoFormalCircuit.LoFormalCircuit.
Module TF := LoFormalExpr.LoFormalExpr.

Lemma tlb_sequence_split_at {A} (default : A) ss : forall n,
 n < size ss -> ss = take n ss ++ nth default ss n :: drop n.+1 ss.
Proof.
 induction ss as [|head tail IH]; intros [|n] Bound; try discriminate.
 - cbn [take drop nth cat]. rewrite drop0. reflexivity.
 - cbn [take drop nth cat]. rewrite <- (IH n Bound). reflexivity.
Qed.
Definition tlb_actual_reg_ids := TC.reg_ids lo_module_0_stmts.
Definition tlb_enable_driver_body : fexpr VarOrder.T :=
 match lo_module_0_stmt_60766 with Sfcnct _ body => body | _ => Econst _ (Fuint 1) [::false] end.
Definition tlb_valid_driver_body : fexpr VarOrder.T :=
 match lo_module_0_stmt_60767 with Sfcnct _ body => body | _ => Econst _ (Fuint 1) [::false] end.
Definition tlb_enable_prefix := take 60766 lo_module_0_stmts.
Definition tlb_enable_suffix := drop 60767 lo_module_0_stmts.
Definition tlb_valid_prefix := take 60767 lo_module_0_stmts.
Definition tlb_valid_suffix := drop 60768 lo_module_0_stmts.

Lemma tlb_enable_driver_in_bounds : 60766 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_driver_in_bounds : 60767 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_enable_actual_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60766 = lo_module_0_stmt_60766.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_actual_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60767 = lo_module_0_stmt_60767.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_enable_actual_split : lo_module_0_stmts =
 tlb_enable_prefix ++ @Sfcnct VarOrder.T (4227%num) tlb_enable_driver_body :: tlb_enable_suffix.
Proof.
 have Split := tlb_sequence_split_at (@Sskip VarOrder.T) lo_module_0_stmts 60766 tlb_enable_driver_in_bounds.
 rewrite tlb_enable_actual_nth in Split. exact Split.
Qed.
Lemma tlb_valid_actual_split : lo_module_0_stmts =
 tlb_valid_prefix ++ @Sfcnct VarOrder.T (4281%num) tlb_valid_driver_body :: tlb_valid_suffix.
Proof.
 have Split := tlb_sequence_split_at (@Sskip VarOrder.T) lo_module_0_stmts 60767 tlb_valid_driver_in_bounds.
 rewrite tlb_valid_actual_nth in Split. exact Split.
Qed.
Lemma tlb_enable_no_later_driver : all (register_outside (4227%num)) tlb_enable_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_no_later_driver : all (register_outside (4281%num)) tlb_valid_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_enable_actual_register : (4227%num) \in tlb_actual_reg_ids.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_actual_register : (4281%num) \in tlb_actual_reg_ids.
Proof. vm_compute. reflexivity. Qed.

Local Opaque lo_module_0_stmts tlb_actual_reg_ids tlb_enable_prefix tlb_enable_suffix tlb_valid_prefix tlb_valid_suffix.
Theorem tlb_full_enable_register_driver_projection choices phase path known store types initial final :
 TR.register_drives choices phase path lo_module_0_stmts tlb_actual_reg_ids known store types initial = Some final ->
 exists word,
 TC.ready tlb_enable_driver_body known = true /\
 TF.formal_value choices phase path (TF.ConnectionBody (4227%num)) tlb_enable_driver_body store types = Some word /\
 Store.acc (4227%num) final = word.
Proof.
 move=> Run. rewrite tlb_enable_actual_split in Run.
 exact (register_drives_connection_projection choices phase path tlb_enable_prefix tlb_enable_suffix
 tlb_actual_reg_ids known store types initial final (4227%num) tlb_enable_driver_body
 tlb_enable_actual_register tlb_enable_no_later_driver Run).
Qed.
Theorem tlb_full_valid_register_driver_projection choices phase path known store types initial final :
 TR.register_drives choices phase path lo_module_0_stmts tlb_actual_reg_ids known store types initial = Some final ->
 exists word,
 TC.ready tlb_valid_driver_body known = true /\
 TF.formal_value choices phase path (TF.ConnectionBody (4281%num)) tlb_valid_driver_body store types = Some word /\
 Store.acc (4281%num) final = word.
Proof.
 move=> Run. rewrite tlb_valid_actual_split in Run.
 exact (register_drives_connection_projection choices phase path tlb_valid_prefix tlb_valid_suffix
 tlb_actual_reg_ids known store types initial final (4281%num) tlb_valid_driver_body
 tlb_valid_actual_register tlb_valid_no_later_driver Run).
Qed.
Print Assumptions tlb_enable_actual_split.
Print Assumptions tlb_valid_actual_split.
Print Assumptions tlb_full_enable_register_driver_projection.
Print Assumptions tlb_full_valid_register_driver_projection.
