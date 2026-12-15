From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel RFInitializationBase CSRIdBindings.
Module CSRIdInitial.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma mhartid_delay_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41904%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41904%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41904%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_pending_frame Run).
Qed.
Lemma mhartid_dut_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41903%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41903%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41903%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_pending_frame Run).
Qed.
Lemma mhartid_reference_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (9689%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (9689%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9689%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_pending_frame Run).
Qed.
Lemma mimpid_delay_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41906%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41906%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41906%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_pending_frame Run).
Qed.
Lemma mimpid_dut_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41905%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41905%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41905%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_pending_frame Run).
Qed.
Lemma mimpid_reference_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (9691%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (9691%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9691%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_pending_frame Run).
Qed.
Lemma marchid_delay_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41908%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41908%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41908%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_pending_frame Run).
Qed.
Lemma marchid_dut_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41907%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41907%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41907%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_pending_frame Run).
Qed.
Lemma marchid_reference_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (9693%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (9693%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9693%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_pending_frame Run).
Qed.
Lemma mvendorid_delay_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41910%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41910%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41910%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_pending_frame Run).
Qed.
Lemma mvendorid_dut_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41909%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (41909%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41909%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_pending_frame Run).
Qed.
Lemma mvendorid_reference_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (9695%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (9695%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (9695%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_suffix Logic.eq_refl
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_pending_frame Run).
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
