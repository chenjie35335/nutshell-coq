From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances FastLoSegments NutCoreSegmentCertificates.
From NutProof Require GPRPhaseOriginalBindings.
From NutTLB Require TLBObservationFieldComparisons.
From NutTLBAddresses Require FieldBindings.
Module FieldObservation.
Import FieldBindings.FieldBindings.
Definition number(k:kind):nat:=match k with
| F86=>86
| F87=>87
| F88=>88
| F89=>89
| F90=>90
| F91=>91
| F92=>92
| F93=>93
| F95=>95
| F96=>96
| F97=>97 end.
Definition predicate(k:kind):VarOrder.T:=match k with
| F86=>8793%num
| F87=>8795%num
| F88=>8797%num
| F89=>8799%num
| F90=>8801%num
| F91=>8803%num
| F92=>8805%num
| F93=>8807%num
| F95=>8811%num
| F96=>8813%num
| F97=>8815%num end.
Definition enable(k:kind):fexpr VarOrder.T:=match k with
| F86=>lo_assert_86_enable
| F87=>lo_assert_87_enable
| F88=>lo_assert_88_enable
| F89=>lo_assert_89_enable
| F90=>lo_assert_90_enable
| F91=>lo_assert_91_enable
| F92=>lo_assert_92_enable
| F93=>lo_assert_93_enable
| F95=>lo_assert_95_enable
| F96=>lo_assert_96_enable
| F97=>lo_assert_97_enable end.
Definition original(k:kind) choices phase states:Prop:=match k with
| F86=>lo_assert_backend_wbu_checker_assert_11_86 choices phase states
| F87=>lo_assert_backend_wbu_checker_assert_10_87 choices phase states
| F88=>lo_assert_backend_wbu_checker_assert_9_88 choices phase states
| F89=>lo_assert_backend_wbu_checker_assert_8_89 choices phase states
| F90=>lo_assert_backend_wbu_checker_assert_7_90 choices phase states
| F91=>lo_assert_backend_wbu_checker_assert_6_91 choices phase states
| F92=>lo_assert_backend_wbu_checker_assert_5_92 choices phase states
| F93=>lo_assert_backend_wbu_checker_assert_4_93 choices phase states
| F95=>lo_assert_backend_wbu_checker_assert_2_95 choices phase states
| F96=>lo_assert_backend_wbu_checker_assert_1_96 choices phase states
| F97=>lo_assert_backend_wbu_checker_assert_97 choices phase states end.
Lemma canonical_predicates k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(predicate k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma original_shape k choices phase states:original k choices phase states=
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states.
Proof. destruct k;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma observed k choices phase states state:
 LoCircuit.LoCircuit.state_at[::]states=Some state ->
 Store.acc(predicate k)(LoCircuit.LoCircuit.current_values state)=[::true] ->
 original k choices phase states.
Proof.
 move=>Root Value.
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite Root. move=>_. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(canonical_predicates k)).
 - change(Some(Store.acc(predicate k)(LoCircuit.LoCircuit.current_values state))=Some[::true]). by rewrite Value.
Qed.
Lemma actual {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) k:
 Store.acc(reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros(width k) ->
 original k choices phase states.
Proof.
 move=>Zero. apply(observed k choices phase states _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
 destruct k.
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion86_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion87_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion88_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion89_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion90_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion91_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion92_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion93_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion95_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion96_comparison view Zero).
 - exact(TLBObservationFieldComparisons.TLBObservationFieldComparisons.assertion97_comparison view Zero).
Qed.
End FieldObservation.
