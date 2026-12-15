From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadReferenceReceiptInputBindings.
Module LoadReferenceReceiptInput.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.wire_type;unfold NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.wires;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma alias sink source:List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.statements ->List.In(sink,Fuint 64)NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.wires ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source store).
Proof. move=>Member Ty. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view _ _ _ (NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.member_pending _ Member)(NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.wire_type choices phase previous inputs states view _ _ Ty)). Qed.
Theorem actual_input_cases:
 Store.acc 24316%num store=if is_zero(Store.acc 8781%num store)then zeros 64 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9132%num store).
Proof.
 have T9132:TE.vtyp 9132%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 have T9771:TE.vtyp 9771%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8898%num (@Emux VarOrder.T(@Eref VarOrder.T 8781%num)(@Eref VarOrder.T 9132%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.member_pending;member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T9132 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 change(Store.acc 8898%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 8781%num store)then zext 0(Store.acc 9132%num store)else zext 63(zext 0[::false])))in Value.
 rewrite !zext0 in Value.
 have A8899:Store.acc 8899%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8898%num store).
 { apply alias;[member|unfold NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.wires;cbn[List.In];tauto]. }
 have A9771:Store.acc 9771%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8899%num store).
 { apply alias;[member|unfold NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.wires;cbn[List.In];tauto]. }
 have NR:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24316%num (@Eref VarOrder.T 9771%num)ltac:(apply NutProof.LoadReferenceReceiptInputBindings.LoadReferenceReceiptInputBindings.member_pending;member).
 have[_ Raw]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Raw. rewrite T9771 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Raw.
 rewrite Raw A9771 A8899 Value !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 case:(is_zero(Store.acc 8781%num store));reflexivity.
Qed.
End Actual.
Print Assumptions actual_input_cases.
End LoadReferenceReceiptInput.
