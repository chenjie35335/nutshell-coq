From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MUL64Arithmetic DUTMULFullProduct DUTMULProductInputs DUTMULResultBindings DUTMULResultTypes DUTMULHighResult MDUMultiplierPipelineAlignment ParameterizedRFTransitionCone ReferenceRFStandardSourceLeaves.
Module DUTMULFullPipelineArithmetic.
Module A:=MUL64Arithmetic.MUL64Arithmetic.
Module B:=DUTMULResultBindings.DUTMULResultBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Theorem actual_mul_output {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 44441%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(Store.acc 44896%num(L.lane_store view)).
Proof.
 have RT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 44896%num(Fsint 130)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
 have[_ Cast]:=P.node_legacy choices phase[::]_ _ 44901%num _(V.view_nodes view 44901%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 44896%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Cast. rewrite RT in Cast.
 change(Store.acc 44901%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(Store.acc 44896%num(L.lane_store view)))in Cast.
 have OT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 44441%num(Fuint 130)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=L.lane_reference_connection view 44441%num 44901%num 130 ltac:(member)OT.
 by rewrite Out Cast P.fit_idempotent.
Qed.
Section Views.
Context choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2)
 (v3:V.edge_view choices p3 s2 i3 s3)
 (v4:V.edge_view choices p4 s3 i4 s4).
Theorem four_edge_high_data:
 extract 127 64(Store.acc 44441%num(L.lane_store v4))=
 extract 127 64(LoFirrtl.Sfull_mul
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 44400%num(L.lane_store v0))))
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 44398%num(L.lane_store v0))))).
Proof.
 have[_[Left[Right Output]]]:=MDUMultiplierPipelineAlignment.MDUMultiplierPipelineAlignment.four_edge_alignment choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 v0 v1 v2 v3 v4.
 have Width:=DUTMULProductInputs.DUTMULProductInputs.actual_product_width v1.
 rewrite !(@A.signed_fit_exact _ _ Width)in Output.
 have Product:=DUTMULFullProduct.DUTMULFullProduct.actual_product v1.
 have[CastLeft CastRight]:=DUTMULProductInputs.DUTMULProductInputs.actual_casts v1.
 rewrite(actual_mul_output v4)P.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl)
 Output Product CastLeft CastRight Left Right. reflexivity.
Qed.
Theorem four_edge_high_result op:
 Store.acc 41547%num(L.lane_store v4)=from_nat 7(DUTMULHighResultFacts.DUTMULHighResultFacts.tag op) ->
 Store.acc 41693%num(L.lane_store v4)=
 extract 127 64(LoFirrtl.Sfull_mul
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 44400%num(L.lane_store v0))))
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 44398%num(L.lane_store v0))))).
Proof.
 move=>Function. rewrite(DUTMULHighResult.DUTMULHighResult.actual_result v4 op Function).
 exact four_edge_high_data.
Qed.
End Views.
Print Assumptions actual_mul_output.
Print Assumptions four_edge_high_data.
Print Assumptions four_edge_high_result.
End DUTMULFullPipelineArithmetic.
