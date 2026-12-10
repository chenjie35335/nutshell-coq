From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel CSRIdBindings CSRIdInitial CSRIdEdge CSRIdObservation
 CSRIdSemantics ActualFlatEdgeView ActualRegisterLane IBFHistory.
From NutProof Require Import CSRIdMHartIdHistory CSRIdMImpIdHistory CSRIdMArchIdHistory CSRIdMVendorIdHistory.
Module CSRIdHistory.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := CSRIdBindings.CSRIdBindings.
Module I := CSRIdInitial.CSRIdInitial.
Module E := CSRIdEdge.CSRIdEdge.
Module O := CSRIdObservation.CSRIdObservation.
Module Z := CSRIdSemantics.CSRIdSemantics.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Definition mhartid_invariant := CSRIdMHartIdHistory.CSRIdMHartIdHistory.mhartid_invariant.
Definition mhartid_initialize := CSRIdMHartIdHistory.CSRIdMHartIdHistory.mhartid_initialize.
Definition mhartid_step := CSRIdMHartIdHistory.CSRIdMHartIdHistory.mhartid_step.
Definition mhartid_run_zero := CSRIdMHartIdHistory.CSRIdMHartIdHistory.mhartid_run_zero.
Definition mimpid_invariant := CSRIdMImpIdHistory.CSRIdMImpIdHistory.mimpid_invariant.
Definition mimpid_initialize := CSRIdMImpIdHistory.CSRIdMImpIdHistory.mimpid_initialize.
Definition mimpid_step := CSRIdMImpIdHistory.CSRIdMImpIdHistory.mimpid_step.
Definition mimpid_run_zero := CSRIdMImpIdHistory.CSRIdMImpIdHistory.mimpid_run_zero.
Definition marchid_invariant := CSRIdMArchIdHistory.CSRIdMArchIdHistory.marchid_invariant.
Definition marchid_initialize := CSRIdMArchIdHistory.CSRIdMArchIdHistory.marchid_initialize.
Definition marchid_step := CSRIdMArchIdHistory.CSRIdMArchIdHistory.marchid_step.
Definition marchid_run_zero := CSRIdMArchIdHistory.CSRIdMArchIdHistory.marchid_run_zero.
Definition mvendorid_invariant := CSRIdMVendorIdHistory.CSRIdMVendorIdHistory.mvendorid_invariant.
Definition mvendorid_initialize := CSRIdMVendorIdHistory.CSRIdMVendorIdHistory.mvendorid_initialize.
Definition mvendorid_step := CSRIdMVendorIdHistory.CSRIdMVendorIdHistory.mvendorid_step.
Definition mvendorid_run_zero := CSRIdMVendorIdHistory.CSRIdMVendorIdHistory.mvendorid_run_zero.
End CSRIdHistory.
