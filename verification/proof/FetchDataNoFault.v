From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchDataNoFaultBindings DUTFrontendPipelineBits EffectiveWriteIntent.
Module FetchDataNoFault.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field := apply FetchDataNoFaultBindings.FetchDataNoFaultBindings.field_type;cbn[FetchDataNoFaultBindings.FetchDataNoFaultBindings.typed_fields List.In];tauto.
Ltac pending := apply FetchDataNoFaultBindings.FetchDataNoFaultBindings.control_equation_pending;cbn[FetchDataNoFaultBindings.FetchDataNoFaultBindings.control_equation_statements List.In];tauto.
Theorem actual_fault_false {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 5843%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have [T5867 _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5867%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5868%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])))ltac:(pending).
 change(TE.vtyp 5867%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5867.
 have [T5866 _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5866%num((@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (168%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])))ltac:(pending).
 change(TE.vtyp 5866%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5866.
 have [T5845 _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5845%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5867%num)) (@Eref VarOrder.T (5866%num))))ltac:(pending).
 cbn[LoFirrtl.type_of_fexpr]in T5845. rewrite T5867 T5866 in T5845.
 have [T5844 _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5844%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5842%num)) (@Eref VarOrder.T (5845%num))))ltac:(pending).
 have T5842:TE.vtyp 5842%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field. cbn[LoFirrtl.type_of_fexpr]in T5844. rewrite T5842 T5845 in T5844.
 have [flag Flag]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.node_bit view 5844%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5842%num)) (@Eref VarOrder.T (5845%num))))ltac:(pending)T5844.
 have [zero[Eval Zero]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 161%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(pending).
 change(Some[::false]=Some zero)in Eval. inversion Eval;subst zero.
 have T161:TE.vtyp 161%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T161 in Zero. change(Store.acc 161%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Zero.
 have Empty:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 162%num 161%num 1 ltac:(pending)ltac:(field).
 rewrite Zero in Empty. change(Store.acc 162%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Empty.
 have Value:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 5843%num 5844%num 162%num flag false ltac:(pending)T5844 ltac:(field)Flag Empty.
 by rewrite andbF in Value.
Qed.
Theorem actual_data {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46396%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 181%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have False:=actual_fault_false view.
 have Equation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5799%num((@Emux VarOrder.T (@Eref VarOrder.T (5843%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (182%num))))ltac:(pending).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 5799%num _ Equation(erefl true).
 have Right:TE.vtyp 182%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by field.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Right in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal False in Value.
 have Maximum:Nat.max 1 64=64 by reflexivity.
 have TypeMaximum:maxn 1 64=64 by reflexivity.
 rewrite Maximum TypeMaximum subnn zext0 in Value.
 change(Store.acc 5799%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 182%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
 have W182:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 182%num 181%num 64 ltac:(pending)ltac:(field).
 have W1335:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1335%num 5799%num 64 ltac:(pending)ltac:(field).
 have W1336:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1336%num 1335%num 64 ltac:(pending)ltac:(field).
 have W46590:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46590%num 1336%num 64 ltac:(pending)ltac:(field).
 have W46395:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46395%num 46590%num 64 ltac:(pending)ltac:(field).
 have W46396:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46396%num 46395%num 64 ltac:(pending)ltac:(field).
 rewrite W46396 W46395 W46590 W1336 W1335 Value W182 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_fault_false.
Print Assumptions actual_data.
End FetchDataNoFault.
