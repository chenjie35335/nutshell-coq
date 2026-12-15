From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMULResultBindings DUTMULResultFacts DUTMULResultTypes.
Module DUTMULResult.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTMULResultBindings.DUTMULResultBindings.pending;cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply NutProof.DUTMULResultFacts.DUTMULResultFacts.type64;cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Lemma mux64 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)sink control left right bit:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T control)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))NutProof.DUTMULResultBindings.DUTMULResultBindings.statements ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc control(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if bit then Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member LT RT Control.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.DUTMULResultBindings.DUTMULResultBindings.pending _ Member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT maxnn NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Control Nat.max_id subnn zext0 in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext]in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Theorem actual_result {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 ->
 Store.acc 41693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have CD:=NutProof.DUTMULResultFacts.DUTMULResultFacts.control_value view NutProof.DUTMULResultFacts.DUTMULResultFacts.MulOp 44382%num false Function ltac:(cbn[NutProof.DUTMULResultFacts.DUTMULResultFacts.control_fields List.In];tauto).
 have CW:=NutProof.DUTMULResultFacts.DUTMULResultFacts.control_value view NutProof.DUTMULResultFacts.DUTMULResultFacts.MulOp 44427%num false Function ltac:(cbn[NutProof.DUTMULResultFacts.DUTMULResultFacts.control_fields List.In];tauto).
 have CM:=NutProof.DUTMULResultFacts.DUTMULResultFacts.control_value view NutProof.DUTMULResultFacts.DUTMULResultFacts.MulOp 44440%num true Function ltac:(cbn[NutProof.DUTMULResultFacts.DUTMULResultFacts.control_fields List.In];tauto).
 have EW:=mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CW.
 have ED:=mux64 view 44425%num 44382%num 44433%num 44432%num false ltac:(cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CD.
 have EM:=mux64 view 44432%num 44440%num 44439%num 44438%num true ltac:(cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CM.
 have[_ Low]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44439%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44439%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44441%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 44439%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Low.
 have OT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)(or_intror(or_introl Logic.eq_refl)).
 have Out:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41693%num 44406%num 64 ltac:(member)OT.
 rewrite Out EW ED EM Low !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite -(@low_as_extract 64 _ Logic.eq_refl) !low_low;reflexivity.
Qed.
Theorem actual_mul_output {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 64(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 64(Store.acc 44896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have RT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 44896%num(Fsint 130)(or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have[_ Cast]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44901%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44901%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 44896%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Cast. rewrite RT in Cast.
 change(Store.acc 44901%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(Store.acc 44896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Cast.
 have OT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 44441%num(Fuint 130)(or_intror(or_intror(or_introl Logic.eq_refl))).
 have Out:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44441%num 44901%num 130 ltac:(member)OT.
 rewrite Out Cast !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity.
Qed.
Print Assumptions actual_result.
Print Assumptions actual_mul_output.
End DUTMULResult.
