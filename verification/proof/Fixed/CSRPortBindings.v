From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import CSRRegister CSRZero.

Module CSRPortBindings.
Module B := CSRRegister.CSRRegister.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module Z := CSRZero.CSRZero.

Definition mscratch_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76679%num))).
Lemma mscratch_dut_binding : B.binding lo_module_0_stmts (76597%num) 64 (76043%num) 19641 22834 mscratch_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mscratch_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76597%num)).
Lemma mscratch_delay_binding : B.binding lo_module_0_stmts (76598%num) 64 (76043%num) 21592 22886 mscratch_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mscratch_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12055%num)) (@Eref VarOrder.T (12054%num))).
Lemma mscratch_spec_binding : B.binding lo_module_0_stmts (11505%num) 64 (10445%num) 88904 90795 mscratch_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sscratch_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76665%num))).
Lemma sscratch_dut_binding : B.binding lo_module_0_stmts (76567%num) 64 (76043%num) 19656 22848 sscratch_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sscratch_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76567%num)).
Lemma sscratch_delay_binding : B.binding lo_module_0_stmts (76568%num) 64 (76043%num) 21607 22901 sscratch_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sscratch_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11627%num)) (@Eref VarOrder.T (11626%num))).
Lemma sscratch_spec_binding : B.binding lo_module_0_stmts (11077%num) 64 (10445%num) 89118 91009 sscratch_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg0_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76678%num))).
Lemma pmpcfg0_dut_binding : B.binding lo_module_0_stmts (76563%num) 64 (76043%num) 19642 22835 pmpcfg0_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg0_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76563%num)).
Lemma pmpcfg0_delay_binding : B.binding lo_module_0_stmts (76564%num) 64 (76043%num) 21609 22903 pmpcfg0_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg0_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12037%num)) (@Eref VarOrder.T (12036%num))).
Lemma pmpcfg0_spec_binding : B.binding lo_module_0_stmts (11487%num) 64 (10445%num) 88913 90804 pmpcfg0_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg1_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76677%num))).
Lemma pmpcfg1_dut_binding : B.binding lo_module_0_stmts (76561%num) 64 (76043%num) 19643 22836 pmpcfg1_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg1_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76561%num)).
Lemma pmpcfg1_delay_binding : B.binding lo_module_0_stmts (76562%num) 64 (76043%num) 21610 22904 pmpcfg1_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg1_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12035%num)) (@Eref VarOrder.T (12034%num))).
Lemma pmpcfg1_spec_binding : B.binding lo_module_0_stmts (11485%num) 64 (10445%num) 88914 90805 pmpcfg1_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortBindings.
