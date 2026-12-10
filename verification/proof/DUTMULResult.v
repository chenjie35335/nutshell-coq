From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMULResultBindings DUTMULResultFacts DUTMULResultTypes.
Module DUTMULResult.
Module B:=DUTMULResultBindings.DUTMULResultBindings.
Module F:=DUTMULResultFacts.DUTMULResultFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac wide:=apply F.type64;cbn[B.targets64 List.In];tauto.
Lemma mux64 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)sink control left right bit:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T control)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))B.statements ->
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint 64 ->
 Store.acc control(L.lane_store view)=[::bit] ->
 Store.acc sink(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if bit then Store.acc left(L.lane_store view)else Store.acc right(L.lane_store view)).
Proof.
 move=>Member LT RT Control.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ sink _(V.view_nodes view _ _(B.pending _ Member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT maxnn P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !P.value_ref Control Nat.max_id subnn zext0 in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext]in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Theorem actual_result {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41547%num(L.lane_store view)=from_nat 7 0 ->
 Store.acc 41693%num(L.lane_store view)=low 64(Store.acc 44441%num(L.lane_store view)).
Proof.
 move=>Function.
 have CD:=F.control_value view F.MulOp 44382%num false Function ltac:(cbn[F.control_fields List.In];tauto).
 have CW:=F.control_value view F.MulOp 44427%num false Function ltac:(cbn[F.control_fields List.In];tauto).
 have CM:=F.control_value view F.MulOp 44440%num true Function ltac:(cbn[F.control_fields List.In];tauto).
 have EW:=mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(cbn[B.statements List.In];tauto)ltac:(wide)ltac:(wide)CW.
 have ED:=mux64 view 44425%num 44382%num 44433%num 44432%num false ltac:(cbn[B.statements List.In];tauto)ltac:(wide)ltac:(wide)CD.
 have EM:=mux64 view 44432%num 44440%num 44439%num 44438%num true ltac:(cbn[B.statements List.In];tauto)ltac:(wide)ltac:(wide)CM.
 have[_ Low]:=P.node_legacy choices phase[::]_ _ 44439%num _(V.view_nodes view 44439%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44441%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 44439%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 44441%num(L.lane_store view))))in Low.
 have OT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)(or_intror(or_introl Logic.eq_refl)).
 have Out:=L.lane_reference_connection view 41693%num 44406%num 64 ltac:(member)OT.
 rewrite Out EW ED EM Low !P.fit_uint_low.
 rewrite -(@low_as_extract 64 _ Logic.eq_refl) !low_low;reflexivity.
Qed.
Theorem actual_mul_output {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 low 64(Store.acc 44441%num(L.lane_store view))=low 64(Store.acc 44896%num(L.lane_store view)).
Proof.
 have RT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 44896%num(Fsint 130)(or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have[_ Cast]:=P.node_legacy choices phase[::]_ _ 44901%num _(V.view_nodes view 44901%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 44896%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Cast. rewrite RT in Cast.
 change(Store.acc 44901%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(Store.acc 44896%num(L.lane_store view)))in Cast.
 have OT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 44441%num(Fuint 130)(or_intror(or_intror(or_introl Logic.eq_refl))).
 have Out:=L.lane_reference_connection view 44441%num 44901%num 130 ltac:(member)OT.
 rewrite Out Cast !P.fit_uint_low !low_low;reflexivity.
Qed.
Print Assumptions actual_result.
Print Assumptions actual_mul_output.
End DUTMULResult.
