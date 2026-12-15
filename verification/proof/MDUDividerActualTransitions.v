From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerShiftDriver MDUDividerCounterWidth MDUDividerDividendWidth MDUDividerShiftMath.
Module MDUDividerActualTransitions.








Theorem compute_transition choices k older i0 s0 i1 s1 tokens stores
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=NutProof.MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word 64
 (Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))
 (zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
Proof.
 move=>History State.
 rewrite(MDUDividerRegister44507.MDUDividerRegister44507.actual_current choices _ _ _ _ _ _ _ before after)
 (NutProof.MDUDividerShiftDriver.MDUDividerShiftDriver.compute_driver before State)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent
 (NutProof.MDUDividerSubtractActual.MDUDividerSubtractActual.history_compute_word choices k s0 tokens stores older i0 before History).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 have LowWidth:size(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))= 64 by rewrite(proj2(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts before))size_extract.
 by rewrite /NutProof.MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word /NutProof.MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.reduced_word size_cat size_cat LowWidth size_low.
Qed.
Theorem shifted_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44535%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)
 (NutProof.MDUDividerShiftMath.MDUDividerShiftMath.shifted(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have Left:=NutProof.MDUDividerShiftDriver.MDUDividerShiftDriver.field_type view 44499%num(Fuint 65)ltac:(cbn[NutProof.MDUDividerShiftDriver.MDUDividerShiftDriver.fields List.In];tauto).
 have Right:=NutProof.MDUDividerShiftDriver.MDUDividerShiftDriver.field_type view 44497%num(Fuint 6)ltac:(cbn[NutProof.MDUDividerShiftDriver.MDUDividerShiftDriver.fields List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44535%num(@Eprim_binop VarOrder.T Bdshl(@Eref VarOrder.T 44499%num)(@Eref VarOrder.T 44497%num))ltac:(cbn[MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Theorem shift_transition choices k older i0 s0 i1 s1 tokens stores
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=
 (to_Zpos(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))*
 2^Z.of_nat(to_nat(Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))))%Z.
Proof.
 move=>History State.
 rewrite(MDUDividerRegister44507.MDUDividerRegister44507.actual_current choices _ _ _ _ _ _ _ before after)
 (NutProof.MDUDividerShiftDriver.MDUDividerShiftDriver.shift_driver before State)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(shifted_value before).
 apply NutProof.MDUDividerShiftMath.MDUDividerShiftMath.initialized_value.
 - exact(MDUDividerDividendWidth.MDUDividerDividendWidth.history_width choices k s0 tokens stores History older i0 before).
 - exact(MDUDividerCounterWidth.MDUDividerCounterWidth.history_width choices k s0 tokens stores History older i0 before).
Qed.
Print Assumptions compute_transition.
Print Assumptions shifted_value.
Print Assumptions shift_transition.
End MDUDividerActualTransitions.
