From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTLSUFunctionWidthTypes DUTLSUOwnerIdle RFWriteCone LoExpressionFacts ALUWritebackPipelineContracts.
Module DUTLSUFunctionWidth.

Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.member_pending;
 cbn [DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.statements List.In]; tauto.
Ltac wire_type := apply DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wire_type;
 cbn [DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires List.In];tauto.
Theorem idle_function_is_ex_function {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (44938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc (44954%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7966%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Idle.
 have OwnerType:TE.vtyp (44938%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by wire_type.
 have InputType:TE.vtyp (41569%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by wire_type.
 have OtherType:TE.vtyp (45024%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLSUFunctionWidthTypes.DUTLSUFunctionWidthTypes.node_type.
   cbn [DUTLSUFunctionWidthTypes.DUTLSUFunctionWidthTypes.targets List.In]; tauto. }
 have IdleEquation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44911%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [::false;false;false]) (@Eref VarOrder.T (44938%num))) ltac:(member).
 have [_ IdleValue]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ IdleEquation Logic.eq_refl.
 rewrite value_binary RFWriteCone.RFWriteCone.value_ref DUTLSUOwnerIdle.DUTLSUOwnerIdle.value_constant in IdleValue.
 cbn [LoFirrtl.type_of_fexpr] in IdleValue. rewrite OwnerType Idle in IdleValue. cbn in IdleValue.
 have Equation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44953%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (41569%num)) (@Eref VarOrder.T (45024%num))) ltac:(member).
 have [_ Value]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ Equation Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite InputType OtherType !RFWriteCone.RFWriteCone.value_ref IdleValue in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change (Store.acc (44953%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (41569%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) in Value.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (44954%num) (44953%num) 7 ltac:(member) ltac:(wire_type).
 have Input:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41569%num) (7966%num) 7 ltac:(member) ltac:(wire_type).
 rewrite Output Value Input !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 reflexivity.
Qed.
Print Assumptions idle_function_is_ex_function.
End DUTLSUFunctionWidth.
