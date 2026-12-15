From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMisalignmentException ActualFlatEdgeView ActualRegisterLane.
From NutProof Require IMCExceptionFaultOwnerValid IMCExceptionMisalignmentWires.
Module IMCExceptionMisalignmentGate.
Import IMCExceptionMisalignmentWires.IMCExceptionMisalignmentWires.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Theorem trap_clear_misalignment_clear :
 Store.acc 44938%num wires=zeros 3 ->
 is_zero(Store.acc 42680%num wires)=true -> is_zero(Store.acc 43598%num wires)=true.
Proof.
 move=>Idle NoTrap.
 case Live:(is_zero(Store.acc 41496%num wires));first exact(inactive_idle_misalignment view Idle Live).
 case Mis:(is_zero(Store.acc 43598%num wires));first reflexivity.
 have Fault:Store.acc 44971%num wires=[::true] \/ Store.acc 44972%num wires=[::true].
 { have Sources:=source_bits view.
   have Lb:=wire_bits view 44971%num 45247%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
   have Sb:=wire_bits view 44972%num 45248%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
   case L:(is_zero(Store.acc 44971%num wires)).
   - case S:(is_zero(Store.acc 44972%num wires)).
     + by rewrite Sources L S in Mis.
     + right. by rewrite Sb S.
   - left. by rewrite Lb L. }
 have Exception:=DUTMisalignmentException.DUTMisalignmentException.misalignment_exception view Fault.
 have [_ [_ [Trap _]]]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control view.
 by rewrite Trap Exception Live /= in NoTrap.
Qed.
End Actual.
End IMCExceptionMisalignmentGate.
