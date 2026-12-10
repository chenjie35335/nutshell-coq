From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMULWControlFacts MDUWordResult Word32SignExtensionFacts DUTMULResult DUTMULResultFacts.
Module DUTMULWResult.
Module B:=DUTMULResultBindings.DUTMULResultBindings.
Module F:=DUTMULResultFacts.DUTMULResultFacts.
Module W:=DUTMULWControlFacts.DUTMULWControlFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque TE.vtyp LoCircuit.LoCircuit.fit LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac wide:=apply F.type64;cbn[B.targets64 List.In];tauto.
Theorem actual_result {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 41547%num(L.lane_store view)=from_nat 7 8 ->
 Store.acc 41693%num(L.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 44441%num(L.lane_store view)).
Proof.
 move=>Function.
 have CD:=W.control_value view 44382%num false Function ltac:(cbn[W.fields List.In];tauto).
 have CW:=W.control_value view 44427%num true Function ltac:(cbn[W.fields List.In];tauto).
 have CM:=W.control_value view 44440%num true Function ltac:(cbn[W.fields List.In];tauto).
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num false ltac:(cbn[B.statements List.In];tauto)ltac:(wide)ltac:(wide)CD.
 have EM:=DUTMULResult.DUTMULResult.mux64 view 44432%num 44440%num 44439%num 44438%num true ltac:(cbn[B.statements List.In];tauto)ltac:(wide)ltac:(wide)CM.
 have[_ Low]:=P.node_legacy choices phase[::]_ _ 44439%num _(V.view_nodes view 44439%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44441%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 44439%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 44441%num(L.lane_store view))))in Low.
 rewrite(MDUWordResult.MDUWordResult.selected_word view CW) ED EM Low /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !P.fit_uint_low -(@low_as_extract 64 _ Logic.eq_refl).
 rewrite !(low_low _ (Logic.eq_refl true:32<=64)). reflexivity.
Qed.
Print Assumptions actual_result.
End DUTMULWResult.
