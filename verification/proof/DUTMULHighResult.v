From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMULResultBindings DUTMULResultFacts DUTMULResultTypes DUTMULResult DUTMULHighResultFacts.
Module DUTMULHighResult.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTMULResultBindings.DUTMULResultBindings.pending;cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply NutProof.DUTMULResultFacts.DUTMULResultFacts.type64;cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Theorem actual_result {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag op) ->
 Store.acc 41693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have CD:=NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.control_value view op 44382%num false Function ltac:(cbn[NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.fields List.In];tauto).
 have CW:=NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.control_value view op 44427%num false Function ltac:(cbn[NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.fields List.In];tauto).
 have CM:=NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.control_value view op 44440%num false Function ltac:(cbn[NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.fields List.In];tauto).
 have EW:=DUTMULResult.DUTMULResult.mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CW.
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num false ltac:(cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CD.
 have EM:=DUTMULResult.DUTMULResult.mux64 view 44432%num 44440%num 44439%num 44438%num false ltac:(cbn[NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CM.
 have[_ Low]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44438%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44438%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 44441%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 44438%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Low.
 have OT:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)(or_intror(or_introl Logic.eq_refl)).
 have Out:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41693%num 44406%num 64 ltac:(member)OT.
 rewrite Out EW ED EM Low !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite !(low_low _ (leqnn 64)).
 have EWSize:size(extract 127 64(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=64 by rewrite size_extract.
 rewrite -{1}EWSize. exact(low_size _).
Qed.
Print Assumptions actual_result.
End DUTMULHighResult.
