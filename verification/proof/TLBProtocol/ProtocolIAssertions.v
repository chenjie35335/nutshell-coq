From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLBProtocol Require Import ProtocolBindings ProtocolTypes ProtocolConnections ProtocolIRead ProtocolIRegs.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane ProtocolIRegs.ProtocolIRegs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
From NutTLBProtocol Require Import ProtocolIObservation ProtocolCanonical ProtocolGuards.
From NutProof Require Import OriginalX0Assertion LoRootInstances X0TypeEnvironment.
From firrtl Require Import LoFormalVerification LoVerification.
Import ProtocolIObservation.ProtocolIObservation X0TypeEnvironment.X0TypeEnvironment.
Module ProtocolIAssertions.
Lemma fire_bit : TE.vtyp (5929%num) canonical_types = Fuint 1.
Proof.
 have Member : List.In ((5929%num),1) ProtocolTypes.ProtocolTypes.fields.
 { unfold ProtocolTypes.ProtocolTypes.fields. repeat (first [left;reflexivity|right]). }
 have Ty := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.ProtocolTypes.field_types Member.
 have Frame := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.ProtocolTypes.field_frames Member.
 unfold canonical_types. rewrite (complete_types_frame _ _ Frame). exact (elimT eqP Ty).
Qed.
Local Opaque LoVerification.LoVerification.complete_types TE.vtyp.
Theorem check3 choices phase states state :
 C.state_at [::] states = Some state -> safe (C.current_values state) ->
 lo_assert_itlb_tlbExec_assert_2_3 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_itlb_tlbExec_assert_2_3.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 3 choices phase lo_assert_3_enable lo_assert_3_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|[Data [Address Valid]]].
 - rewrite (F.invalid_free_value lo_assert_3_enable choices phase [::] (F.PropertyEnable 3)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_3_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.ProtocolGuards.assert3_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (5928%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.ProtocolCanonical.assert3_canonical_predicate_type.
   change (Some (Store.acc (5927%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Data).
Qed.
Theorem check4 choices phase states state :
 C.state_at [::] states = Some state -> safe (C.current_values state) ->
 lo_assert_itlb_tlbExec_assert_1_4 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_itlb_tlbExec_assert_1_4.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 4 choices phase lo_assert_4_enable lo_assert_4_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|[Data [Address Valid]]].
 - rewrite (F.invalid_free_value lo_assert_4_enable choices phase [::] (F.PropertyEnable 4)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_4_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.ProtocolGuards.assert4_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (5931%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.ProtocolCanonical.assert4_canonical_predicate_type.
   change (Some (Store.acc (5930%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Address).
Qed.
Theorem check5 choices phase states state :
 C.state_at [::] states = Some state -> safe (C.current_values state) ->
 lo_assert_itlb_tlbExec_assert_5 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_itlb_tlbExec_assert_5.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 5 choices phase lo_assert_5_enable lo_assert_5_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|[Data [Address Valid]]].
 - rewrite (F.invalid_free_value lo_assert_5_enable choices phase [::] (F.PropertyEnable 5)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_5_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.ProtocolGuards.assert5_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (5933%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.ProtocolCanonical.assert5_canonical_predicate_type.
   change (Some (Store.acc (5932%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Valid).
Qed.
End ProtocolIAssertions.
