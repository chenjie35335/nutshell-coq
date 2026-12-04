From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel RFInitializationBase EXValidBindings WBUControlBindings.
Module PipelineValidInitialization.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
(* Initial evaluator state, not a claim that an external reset is asserted. *)
Theorem initial_ex_valid_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (7680%num) (C.current_values state) = [::false] /\
 Store.acc (7680%num) (C.next_registers state) = [::false].
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
   choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
   lo_module_0_ports lo_module_0_stmts (7680%num) 1 (1298%num)
   EXValidBindings.EXValidBindings.valid_decl_prefix EXValidBindings.EXValidBindings.valid_decl_suffix
   Logic.eq_refl EXValidBindings.EXValidBindings.valid_decl_split EXValidBindings.EXValidBindings.valid_decl_after
   EXValidBindings.EXValidBindings.valid_pending_frame Run).
Qed.
Print Assumptions initial_ex_valid_zero.
Theorem initial_wb_valid_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (7568%num) (C.current_values state) = [::false] /\
 Store.acc (7568%num) (C.next_registers state) = [::false].
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
   choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
   lo_module_0_ports lo_module_0_stmts (7568%num) 1 (1298%num)
   WBUControlBindings.WBUControlBindings.valid_decl_prefix WBUControlBindings.WBUControlBindings.valid_decl_suffix
   Logic.eq_refl WBUControlBindings.WBUControlBindings.valid_decl_split WBUControlBindings.WBUControlBindings.valid_decl_after
   WBUControlBindings.WBUControlBindings.valid_pending_frame Run).
Qed.
Print Assumptions initial_wb_valid_zero.
End PipelineValidInitialization.
