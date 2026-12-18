From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRRegister CSRZero.

Module CSRPortBindings.
Module B := CSRRegister.CSRRegister.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module Z := CSRZero.CSRZero.

Definition mscratch_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76667%num))).
Lemma mscratch_dut_binding : B.binding lo_module_0_stmts (76585%num) 64 (76031%num) 19635 22828 mscratch_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mscratch_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76585%num)).
Lemma mscratch_delay_binding : B.binding lo_module_0_stmts (76586%num) 64 (76031%num) 21586 22880 mscratch_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mscratch_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12055%num)) (@Eref VarOrder.T (12054%num))).
Lemma mscratch_spec_binding : B.binding lo_module_0_stmts (11505%num) 64 (10445%num) 88886 90777 mscratch_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sscratch_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76653%num))).
Lemma sscratch_dut_binding : B.binding lo_module_0_stmts (76555%num) 64 (76031%num) 19650 22842 sscratch_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sscratch_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76555%num)).
Lemma sscratch_delay_binding : B.binding lo_module_0_stmts (76556%num) 64 (76031%num) 21601 22895 sscratch_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sscratch_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11627%num)) (@Eref VarOrder.T (11626%num))).
Lemma sscratch_spec_binding : B.binding lo_module_0_stmts (11077%num) 64 (10445%num) 89100 90991 sscratch_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg0_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76666%num))).
Lemma pmpcfg0_dut_binding : B.binding lo_module_0_stmts (76551%num) 64 (76031%num) 19636 22829 pmpcfg0_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg0_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76551%num)).
Lemma pmpcfg0_delay_binding : B.binding lo_module_0_stmts (76552%num) 64 (76031%num) 21603 22897 pmpcfg0_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg0_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12037%num)) (@Eref VarOrder.T (12036%num))).
Lemma pmpcfg0_spec_binding : B.binding lo_module_0_stmts (11487%num) 64 (10445%num) 88895 90786 pmpcfg0_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg1_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76665%num))).
Lemma pmpcfg1_dut_binding : B.binding lo_module_0_stmts (76549%num) 64 (76031%num) 19637 22830 pmpcfg1_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg1_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76549%num)).
Lemma pmpcfg1_delay_binding : B.binding lo_module_0_stmts (76550%num) 64 (76031%num) 21604 22898 pmpcfg1_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg1_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12035%num)) (@Eref VarOrder.T (12034%num))).
Lemma pmpcfg1_spec_binding : B.binding lo_module_0_stmts (11485%num) 64 (10445%num) 88896 90787 pmpcfg1_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortBindings.
