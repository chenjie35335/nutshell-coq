From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionQueueReference.

Module IMCExceptionMemoryBranch.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows IMCExceptionQueueReference.IMCExceptionQueueReference.
Import MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.
Local Opaque TE.vtyp lo_module_0_stmts Store.acc.

(* This is the case split already made by the current checker transition.
   Neither arm imposes any property on a different cycle. *)
Definition classified (s:Store.t) :=
 Store.acc 8462%num s = [::false] \/
 exists i, is_zero (Store.acc (key i) s) = false /\ fault_address i s.

Section Actual.
Context {choices p older inputs states}(obs:edge_view choices p older inputs states).
Local Notation wires := (lane_store obs).
Theorem write :
 classified wires ->
 LoFormalVerification.LoFormalVerification.expr_true choices p [::]
   (LoFormalExpr.LoFormalExpr.PropertyEnable 78) lo_module_0_ports lo_module_0_stmts lo_assert_78_enable (view_state obs) ->
 Store.acc 8462%num wires=[::false].
Proof.
 move=> [Ordinary|[i [Selected Failed]]] Enabled;first exact Ordinary.
 have [Off _]:=inactive obs i Selected Failed.
 rewrite (write_enable_valid obs Enabled) in Off. discriminate Off.
Qed.
Theorem read :
 classified wires ->
 LoFormalVerification.LoFormalVerification.expr_true choices p [::]
   (LoFormalExpr.LoFormalExpr.PropertyEnable 81) lo_module_0_ports lo_module_0_stmts lo_assert_81_enable (view_state obs) ->
 Store.acc 8462%num wires=[::false].
Proof.
 move=> [Ordinary|[i [Selected Failed]]] Enabled;first exact Ordinary.
 have [_ Off]:=inactive obs i Selected Failed.
 rewrite (read_enable_valid obs Enabled) in Off. discriminate Off.
Qed.
End Actual.
Print Assumptions write.
Print Assumptions read.
End IMCExceptionMemoryBranch.
