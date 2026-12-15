From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCExceptionMisalignmentWires.
Module IMCExceptionInactiveLSU.
Import IMCExceptionMisalignmentWires.IMCExceptionMisalignmentWires.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Ltac member := apply pending;cbn[statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation env := (ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Theorem inactive : Store.acc 44938%num wires=zeros 3 ->
 is_zero(Store.acc 41573%num wires)=true ->
 is_zero(Store.acc 44971%num wires)=true /\ is_zero(Store.acc 44972%num wires)=true.
Proof.
 move=>Idle NoInput.
 have [_ AtIdle]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num
   (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [::false;false;false])
   (@Eref VarOrder.T 44938%num)) ltac:(member)) Logic.eq_refl.
 rewrite value_binary !value_ref !value_literal in AtIdle.
 cbn[LoFirrtl.type_of_fexpr] in AtIdle.
 rewrite(field_type view 44938%num 3 Logic.eq_refl) Idle in AtIdle.
 change(Store.acc 44911%num wires=[::true]) in AtIdle.
 have G:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45029%num 41573%num 45151%num ltac:(member) NoInput.
 have M:=mux_zero view 44958%num 44911%num 45029%num 45028%num
   ltac:(cbn[statements List.In];tauto) ltac:(rewrite AtIdle;exact G).
 have I:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view
   44959%num 44958%num ltac:(member) M.
 have L0:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45291%num 44959%num 45293%num ltac:(member) I.
 have L1:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45247%num 45291%num 45290%num ltac:(member) L0.
 have L:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view
   44971%num 45247%num ltac:(member) L1.
 have S0:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45300%num 44959%num 45301%num ltac:(member) I.
 have S1:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45297%num 45300%num 45299%num ltac:(member) S0.
 have S2:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45248%num 45297%num 45296%num ltac:(member) S1.
 have S:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view
   44972%num 45248%num ltac:(member) S2.
 exact(conj L S).
Qed.
Theorem active_fault:
 (is_zero(Store.acc 44971%num wires) && is_zero(Store.acc 44972%num wires))=false ->
 Store.acc 44971%num wires=[::true] \/ Store.acc 44972%num wires=[::true].
Proof.
 move=>Fault.
 have L:=wire_bits view 44971%num 45247%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
 have S:=wire_bits view 44972%num 45248%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
 case A:(is_zero(Store.acc 44971%num wires)) in Fault.
 - case B:(is_zero(Store.acc 44972%num wires)) in Fault;first discriminate Fault.
   right. by rewrite B in S.
 - left. by rewrite A in L.
Qed.
End Actual.
Print Assumptions inactive.
Print Assumptions active_fault.
End IMCExceptionInactiveLSU.
