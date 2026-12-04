From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel RFInitializationBase CSRIdBindings.
Module CSRIdInitial.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module B := CSRIdBindings.CSRIdBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma mhartid_delay_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41904%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41904%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41904%num) 64 (41545%num)
 B.mhartid_delay_decl_prefix B.mhartid_delay_decl_suffix Logic.eq_refl
 B.mhartid_delay_decl_split B.mhartid_delay_decl_after B.mhartid_delay_pending_frame Run).
Qed.
Lemma mhartid_dut_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41903%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41903%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41903%num) 64 (41545%num)
 B.mhartid_dut_decl_prefix B.mhartid_dut_decl_suffix Logic.eq_refl
 B.mhartid_dut_decl_split B.mhartid_dut_decl_after B.mhartid_dut_pending_frame Run).
Qed.
Lemma mhartid_reference_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (9689%num) (C.current_values state) = nseq 64 false /\
 Store.acc (9689%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9689%num) 64 (8903%num)
 B.mhartid_reference_decl_prefix B.mhartid_reference_decl_suffix Logic.eq_refl
 B.mhartid_reference_decl_split B.mhartid_reference_decl_after B.mhartid_reference_pending_frame Run).
Qed.
Lemma mimpid_delay_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41906%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41906%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41906%num) 64 (41545%num)
 B.mimpid_delay_decl_prefix B.mimpid_delay_decl_suffix Logic.eq_refl
 B.mimpid_delay_decl_split B.mimpid_delay_decl_after B.mimpid_delay_pending_frame Run).
Qed.
Lemma mimpid_dut_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41905%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41905%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41905%num) 64 (41545%num)
 B.mimpid_dut_decl_prefix B.mimpid_dut_decl_suffix Logic.eq_refl
 B.mimpid_dut_decl_split B.mimpid_dut_decl_after B.mimpid_dut_pending_frame Run).
Qed.
Lemma mimpid_reference_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (9691%num) (C.current_values state) = nseq 64 false /\
 Store.acc (9691%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9691%num) 64 (8903%num)
 B.mimpid_reference_decl_prefix B.mimpid_reference_decl_suffix Logic.eq_refl
 B.mimpid_reference_decl_split B.mimpid_reference_decl_after B.mimpid_reference_pending_frame Run).
Qed.
Lemma marchid_delay_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41908%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41908%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41908%num) 64 (41545%num)
 B.marchid_delay_decl_prefix B.marchid_delay_decl_suffix Logic.eq_refl
 B.marchid_delay_decl_split B.marchid_delay_decl_after B.marchid_delay_pending_frame Run).
Qed.
Lemma marchid_dut_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41907%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41907%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41907%num) 64 (41545%num)
 B.marchid_dut_decl_prefix B.marchid_dut_decl_suffix Logic.eq_refl
 B.marchid_dut_decl_split B.marchid_dut_decl_after B.marchid_dut_pending_frame Run).
Qed.
Lemma marchid_reference_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (9693%num) (C.current_values state) = nseq 64 false /\
 Store.acc (9693%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9693%num) 64 (8903%num)
 B.marchid_reference_decl_prefix B.marchid_reference_decl_suffix Logic.eq_refl
 B.marchid_reference_decl_split B.marchid_reference_decl_after B.marchid_reference_pending_frame Run).
Qed.
Lemma mvendorid_delay_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41910%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41910%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41910%num) 64 (41545%num)
 B.mvendorid_delay_decl_prefix B.mvendorid_delay_decl_suffix Logic.eq_refl
 B.mvendorid_delay_decl_split B.mvendorid_delay_decl_after B.mvendorid_delay_pending_frame Run).
Qed.
Lemma mvendorid_dut_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41909%num) (C.current_values state) = nseq 64 false /\
 Store.acc (41909%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41909%num) 64 (41545%num)
 B.mvendorid_dut_decl_prefix B.mvendorid_dut_decl_suffix Logic.eq_refl
 B.mvendorid_dut_decl_split B.mvendorid_dut_decl_after B.mvendorid_dut_pending_frame Run).
Qed.
Lemma mvendorid_reference_initial_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (9695%num) (C.current_values state) = nseq 64 false /\
 Store.acc (9695%num) (C.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9695%num) 64 (8903%num)
 B.mvendorid_reference_decl_prefix B.mvendorid_reference_decl_suffix Logic.eq_refl
 B.mvendorid_reference_decl_split B.mvendorid_reference_decl_after B.mvendorid_reference_pending_frame Run).
Qed.
Print Assumptions mhartid_delay_initial_zero.
Print Assumptions mhartid_dut_initial_zero.
Print Assumptions mhartid_reference_initial_zero.
Print Assumptions mimpid_delay_initial_zero.
Print Assumptions mimpid_dut_initial_zero.
Print Assumptions mimpid_reference_initial_zero.
Print Assumptions marchid_delay_initial_zero.
Print Assumptions marchid_dut_initial_zero.
Print Assumptions marchid_reference_initial_zero.
Print Assumptions mvendorid_delay_initial_zero.
Print Assumptions mvendorid_dut_initial_zero.
Print Assumptions mvendorid_reference_initial_zero.
End CSRIdInitial.
