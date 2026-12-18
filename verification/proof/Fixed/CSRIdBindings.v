From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import CSRRegister CSRZero.

Module CSRIdBindings.
Module B := CSRRegister.CSRRegister.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module Z := CSRZero.CSRZero.

Definition mhartid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76601%num))).
Lemma mhartid_dut_binding : B.binding lo_module_0_stmts (76601%num) 64 (76043%num) 19612 22830 mhartid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mhartid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76601%num)).
Lemma mhartid_delay_binding : B.binding lo_module_0_stmts (76602%num) 64 (76043%num) 21590 22884 mhartid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mhartid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12077%num)) (@Eref VarOrder.T (12076%num))).
Lemma mhartid_spec_binding : B.binding lo_module_0_stmts (11527%num) 64 (10445%num) 88893 90784 mhartid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mimpid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76603%num))).
Lemma mimpid_dut_binding : B.binding lo_module_0_stmts (76603%num) 64 (76043%num) 19611 22829 mimpid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mimpid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76603%num)).
Lemma mimpid_delay_binding : B.binding lo_module_0_stmts (76604%num) 64 (76043%num) 21589 22883 mimpid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mimpid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12079%num)) (@Eref VarOrder.T (12078%num))).
Lemma mimpid_spec_binding : B.binding lo_module_0_stmts (11529%num) 64 (10445%num) 88892 90783 mimpid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition marchid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76605%num))).
Lemma marchid_dut_binding : B.binding lo_module_0_stmts (76605%num) 64 (76043%num) 19610 22828 marchid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition marchid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76605%num)).
Lemma marchid_delay_binding : B.binding lo_module_0_stmts (76606%num) 64 (76043%num) 21588 22882 marchid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition marchid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12081%num)) (@Eref VarOrder.T (12080%num))).
Lemma marchid_spec_binding : B.binding lo_module_0_stmts (11531%num) 64 (10445%num) 88891 90782 marchid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mvendorid_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76607%num))).
Lemma mvendorid_dut_binding : B.binding lo_module_0_stmts (76607%num) 64 (76043%num) 19609 22827 mvendorid_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mvendorid_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76607%num)).
Lemma mvendorid_delay_binding : B.binding lo_module_0_stmts (76608%num) 64 (76043%num) 21587 22881 mvendorid_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mvendorid_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12083%num)) (@Eref VarOrder.T (12082%num))).
Lemma mvendorid_spec_binding : B.binding lo_module_0_stmts (11533%num) 32 (10445%num) 88890 90781 mvendorid_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRIdBindings.
