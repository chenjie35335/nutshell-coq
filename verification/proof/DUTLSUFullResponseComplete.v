From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSExecIncompleteBindings DUTLSUResponseRoute DUTLSExecPartialResponse ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTLSUFullResponseComplete.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.member_pending;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wire_type;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wires List.In];tauto.
Theorem full_response_completes {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Word Full Response.
 have Ready:=DUTLSUResponseRoute.DUTLSUResponseRoute.inner_ready view.
 have Present:=DUTLSExecPartialResponse.DUTLSExecPartialResponse.response_one view Response.
 have T45243:TE.vtyp 45243%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 by typ.
 have T44975:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44946:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have N45421:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45421%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])))ltac:(member).
 have T45421:=proj1 N45421. cbn[LoFirrtl.type_of_fexpr]in T45421.
 have N45422:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45422%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true])))ltac:(member).
 have T45422:=proj1 N45422. cbn[LoFirrtl.type_of_fexpr]in T45422.
 have N45423:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45423%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44975%num)) (@Eref VarOrder.T (44946%num))))ltac:(member).
 have T45423:=proj1 N45423. cbn[LoFirrtl.type_of_fexpr]in T45423.
 rewrite T44975 T44946 in T45423.
 have N45420:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45420%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45423%num)) (@Eref VarOrder.T (45422%num))))ltac:(member).
 have T45420:=proj1 N45420. cbn[LoFirrtl.type_of_fexpr]in T45420.
 rewrite T45423 T45422 in T45420.
 have N45418:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45418%num((@Emux VarOrder.T (@Eref VarOrder.T (45304%num)) (@Eref VarOrder.T (45421%num)) (@Eref VarOrder.T (45420%num))))ltac:(member).
 have T45418:=proj1 N45418. cbn[LoFirrtl.type_of_fexpr]in T45418.
 rewrite T45421 T45420 in T45418.
 have N45257:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45257%num((@Emux VarOrder.T (@Eref VarOrder.T (45419%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45418%num))))ltac:(member).
 have T45257:=proj1 N45257. cbn[LoFirrtl.type_of_fexpr]in T45257.
 have[_ EqState]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45422 erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in EqState. cbn[LoFirrtl.type_of_fexpr]in EqState. rewrite T45243 Word in EqState.
 have State2:Store.acc 45422%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact EqState.
 have[_ Fire]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45423 erefl.
 rewrite value_binary in Fire. cbn[LoFirrtl.type_of_fexpr]in Fire. rewrite T44975 T44946 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Ready Present in Fire.
 have Fired:Store.acc 45423%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Fire.
 have[_ Valid]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45420 erefl.
 rewrite value_binary in Valid. cbn[LoFirrtl.type_of_fexpr]in Valid. rewrite T45423 T45422 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Fired State2 in Valid.
 have Normal:Store.acc 45420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Valid.
 have[_ Select]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45418 erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Select. cbn[LoFirrtl.type_of_fexpr]in Select. rewrite T45421 T45420 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Full Normal in Select.
 have Selected:Store.acc 45418%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Select.
 have[_ Out]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45257 erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Out. cbn[LoFirrtl.type_of_fexpr]in Out. rewrite T45418 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Selected in Out.
 destruct(is_zero(Store.acc 45419%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Out.
Qed.
Print Assumptions full_response_completes.
End DUTLSUFullResponseComplete.
