From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSURequestPropertiesBindings DUTLSUMisalignmentBindings DUTLSExecMisaligned DUTLSURequestOwner DUTLSUInputBindings ActualRegisterLane ParameterizedRFTransitionCone EffectiveWriteIntent.
Module DUTLSURequestIdleState.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
From NutProof Require DUTLSURequestOwnerTypes DUTMemoryRequestRouting UIntComparisonZero BooleanNodeZero.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem request_requires_idle_state :is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Active.
 have T45243:TE.vtyp 45243%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
 { apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto. }
 have T44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto. }
 have T45431:TE.vtyp 45431%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have T45430:TE.vtyp 45430%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have T45429:TE.vtyp 45429%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have T45428:TE.vtyp 45428%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have T45427:TE.vtyp 45427%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45431%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 45243%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
 have[_ Equal]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Equal.
 cbn[LoFirrtl.type_of_fexpr]in Equal. rewrite T45243 in Equal.
 change(Store.acc 45431%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]])in Equal.
 case Match:(UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false])in Equal.
 - have Zero:=UIntComparisonZero.UIntComparisonZero.equality_preserves_zero _ _ Match. exact Zero.
 - have N45430:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45430%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44959%num)(@Eref VarOrder.T 45431%num))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
   have A:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45430%num 44959%num 45431%num T44959 T45431(or_intror Equal)N45430.
   have N45428:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45428%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45430%num)(@Eref VarOrder.T 45429%num))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
   have B:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45428%num 45430%num 45429%num T45430 T45429(or_introl A)N45428.
   have N45255:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45255%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45428%num)(@Eref VarOrder.T 45427%num))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
   have C:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45255%num 45428%num 45427%num T45428 T45427(or_introl B)N45255.
   rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source view)C in Active. discriminate Active.
Qed.
End Actual.
Print Assumptions request_requires_idle_state.
End DUTLSURequestIdleState.
