From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves DUTFrontendOpcodeBindings DUTFrontendOpcodeTypes DUTFrontendOpcodeWord DecoderMaskSelectedLow DecoderMaskSemantics ImmediatePayloadNodeSemantics UIntForwardingFacts LoRootInstances.
From NutProof Require DUTFrontendAssumeSufficient DUTFrontendAssumeCanonicalTypes.
Module DUTFrontendAssumeDisabled.
Local Opaque lo_module_0_stmts.
Theorem original_disabled {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] \/ Store.acc 46225%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) -> lo_assume_frontend_assume_100 choices phase states.
Proof. intro Disabled.
 apply(proj2(LoRootInstances.instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 100 choices phase lo_assume_100_enable lo_assume_100_predicate states x0_top_lookup x0_instance_free)).
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view). intro Enabled. exfalso.
 have [_ Value]:=Enabled.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 100)lo_assume_100_enable(ActualRegisterLane.ActualRegisterLane.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assume_100_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 100)(ActualRegisterLane.ActualRegisterLane.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types(erefl true))in Value.
 unfold lo_assume_100_enable in Value. rewrite !value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite DUTFrontendAssumeCanonicalTypes.DUTFrontendAssumeCanonicalTypes.canonical_valid (DUTFrontendAssumeCanonicalTypes.DUTFrontendAssumeCanonicalTypes.canonical_node 46225%num (or_introl Logic.eq_refl))in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(andB(andB(andB[::true](Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 46225%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))[::true])=Some[::true])in Value.
 injection Value as Value. have Heads:=f_equal(head false)Value.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Heads.
 destruct Disabled as[Off|Off];rewrite Off in Heads;cbn[head]in Heads;rewrite ?andbF ?andbT in Heads;discriminate Heads.
Qed.
Print Assumptions original_disabled.
End DUTFrontendAssumeDisabled.
