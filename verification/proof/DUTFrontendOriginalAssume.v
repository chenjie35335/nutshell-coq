From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts ActualFlatEdgeView ActualRegisterLane DUTFrontendPipelineWitness DUTFrontendAssumeCanonicalTypes DUTFrontendCaptureAssumeGate.
Module DUTFrontendOriginalAssume.
Local Opaque lo_module_0_stmts.
Lemma enabled choices phase state :
 Store.acc (46226%num) (OX_C.current_values state)=[::true] ->
 Store.acc (46225%num) (OX_C.current_values state)=[::true] ->
 OX_P.expr_true choices phase [::] (OX_F.PropertyEnable 100) lo_module_0_ports lo_module_0_stmts lo_assume_100_enable state.
Proof.
 move=> Valid Reset.
 have V:=DUTFrontendAssumeCanonicalTypes.DUTFrontendAssumeCanonicalTypes.canonical_valid.
 have R:=DUTFrontendAssumeCanonicalTypes.DUTFrontendAssumeCanonicalTypes.canonical_node (46225%num) ltac:(cbn [DUTFrontendAssumeCanonicalTypes.DUTFrontendAssumeCanonicalTypes.nodes List.In];tauto).
 unfold OX_P.expr_true. fold OX_T.canonical_types. split.
 - change (OX_L.type_of_fexpr lo_assume_100_enable OX_T.canonical_types=Fuint 1).
   cbv beta iota zeta delta [lo_assume_100_enable OX_L.type_of_fexpr]. rewrite V R. reflexivity.
 - rewrite (OX_F.invalid_free_value lo_assume_100_enable choices phase [::] (OX_F.PropertyEnable 100) (OX_C.current_values state) OX_T.canonical_types Logic.eq_refl).
   unfold lo_assume_100_enable. rewrite !value_binary.
   cbv beta iota zeta delta [OX_L.type_of_fexpr]. rewrite V R.
   change (Some (OX_L.ebinop_op Band (Fuint 1) (Fuint 1)
     (OX_L.ebinop_op Band (Fuint 1) (Fuint 1)
       (OX_L.ebinop_op Band (Fuint 1) (Fuint 1) [::true] (Store.acc (46226%num) (OX_C.current_values state)))
       (Store.acc (46225%num) (OX_C.current_values state))) [::true])=Some [::true]).
   rewrite Valid Reset. reflexivity.
Qed.
Theorem capture_predicate {choices id previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (OX_F.Cycle id) previous inputs states) :
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 lo_assume_frontend_assume_100 choices (OX_F.Cycle id) states ->
 Store.acc (46224%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Capture Assume.
 have [Valid Reset]:=DUTFrontendCaptureAssumeGate.DUTFrontendCaptureAssumeGate.actual_capture_gate _ _ _ Capture.
 have Local:=OX_P.all_instances_at_root _ _ _ _ _ _ _ _ _ _ _ Assume x0_top_lookup (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have [_ Value]:=Local (enabled choices (OX_F.Cycle id) _ Valid Reset).
 change (Some (Store.acc (46224%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=Some [::true]) in Value.
 exact (Some_inj Value).
Qed.
Print Assumptions enabled.
Print Assumptions capture_predicate.
End DUTFrontendOriginalAssume.
