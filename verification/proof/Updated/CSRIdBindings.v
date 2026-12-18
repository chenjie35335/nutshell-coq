From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRRegister CSRZero.

Module CSRIdBindings.
Module B := CSRRegister.CSRRegister.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module Z := CSRZero.CSRZero.

Definition mhartid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76589%num))).
Lemma mhartid_dut_binding : B.binding lo_module_0_stmts (76589%num) 64 (76031%num) 19606 22824 mhartid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mhartid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76589%num)).
Lemma mhartid_delay_binding : B.binding lo_module_0_stmts (76590%num) 64 (76031%num) 21584 22878 mhartid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mhartid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12077%num)) (@Eref VarOrder.T (12076%num))).
Lemma mhartid_spec_binding : B.binding lo_module_0_stmts (11527%num) 64 (10445%num) 88875 90766 mhartid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mimpid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76591%num))).
Lemma mimpid_dut_binding : B.binding lo_module_0_stmts (76591%num) 64 (76031%num) 19605 22823 mimpid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mimpid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76591%num)).
Lemma mimpid_delay_binding : B.binding lo_module_0_stmts (76592%num) 64 (76031%num) 21583 22877 mimpid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mimpid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12079%num)) (@Eref VarOrder.T (12078%num))).
Lemma mimpid_spec_binding : B.binding lo_module_0_stmts (11529%num) 64 (10445%num) 88874 90765 mimpid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition marchid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76593%num))).
Lemma marchid_dut_binding : B.binding lo_module_0_stmts (76593%num) 64 (76031%num) 19604 22822 marchid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition marchid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76593%num)).
Lemma marchid_delay_binding : B.binding lo_module_0_stmts (76594%num) 64 (76031%num) 21582 22876 marchid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition marchid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12081%num)) (@Eref VarOrder.T (12080%num))).
Lemma marchid_spec_binding : B.binding lo_module_0_stmts (11531%num) 64 (10445%num) 88873 90764 marchid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mvendorid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76595%num))).
Lemma mvendorid_dut_binding : B.binding lo_module_0_stmts (76595%num) 64 (76031%num) 19603 22821 mvendorid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mvendorid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76595%num)).
Lemma mvendorid_delay_binding : B.binding lo_module_0_stmts (76596%num) 64 (76031%num) 21581 22875 mvendorid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mvendorid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12083%num)) (@Eref VarOrder.T (12082%num))).
Lemma mvendorid_spec_binding : B.binding lo_module_0_stmts (11533%num) 32 (10445%num) 88872 90763 mvendorid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRIdBindings.
