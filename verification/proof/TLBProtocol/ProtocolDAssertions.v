From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLBProtocol Require Import ProtocolBindings ProtocolTypes ProtocolConnections ProtocolDRead ProtocolDRegs.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane ProtocolDRegs.ProtocolDRegs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
From NutTLBProtocol Require Import ProtocolDObservation ProtocolCanonical ProtocolGuards.
From NutProof Require Import OriginalX0Assertion LoRootInstances X0TypeEnvironment.
From firrtl Require Import LoFormalVerification LoVerification.
Import ProtocolDObservation.ProtocolDObservation X0TypeEnvironment.X0TypeEnvironment.
Module ProtocolDAssertions.
Lemma fire_bit : TE.vtyp (4227%num) canonical_types = Fuint 1.
Proof.
 have Member : List.In ((4227%num),1) ProtocolTypes.ProtocolTypes.fields.
 { unfold ProtocolTypes.ProtocolTypes.fields. repeat (first [left;reflexivity|right]). }
 have Ty := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.ProtocolTypes.field_types Member.
 have Frame := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.ProtocolTypes.field_frames Member.
 unfold canonical_types. rewrite (complete_types_frame _ _ Frame). exact (elimT eqP Ty).
Qed.
Local Opaque LoVerification.LoVerification.complete_types TE.vtyp.
Theorem check0 choices phase states state :
 C.state_at [::] states = Some state -> safe (C.current_values state) ->
 lo_assert_dtlb_tlbExec_assert_2_0 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_dtlb_tlbExec_assert_2_0.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 0 choices phase lo_assert_0_enable lo_assert_0_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|[Data [Address Valid]]].
 - rewrite (F.invalid_free_value lo_assert_0_enable choices phase [::] (F.PropertyEnable 0)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_0_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.ProtocolGuards.assert0_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (4226%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.ProtocolCanonical.assert0_canonical_predicate_type.
   change (Some (Store.acc (4225%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Data).
Qed.
Theorem check1 choices phase states state :
 C.state_at [::] states = Some state -> safe (C.current_values state) ->
 lo_assert_dtlb_tlbExec_assert_1_1 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_dtlb_tlbExec_assert_1_1.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 1 choices phase lo_assert_1_enable lo_assert_1_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|[Data [Address Valid]]].
 - rewrite (F.invalid_free_value lo_assert_1_enable choices phase [::] (F.PropertyEnable 1)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_1_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.ProtocolGuards.assert1_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (4229%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.ProtocolCanonical.assert1_canonical_predicate_type.
   change (Some (Store.acc (4228%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Address).
Qed.
Theorem check2 choices phase states state :
 C.state_at [::] states = Some state -> safe (C.current_values state) ->
 lo_assert_dtlb_tlbExec_assert_2 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_dtlb_tlbExec_assert_2.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 2 choices phase lo_assert_2_enable lo_assert_2_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|[Data [Address Valid]]].
 - rewrite (F.invalid_free_value lo_assert_2_enable choices phase [::] (F.PropertyEnable 2)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_2_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.ProtocolGuards.assert2_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (4231%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.ProtocolCanonical.assert2_canonical_predicate_type.
   change (Some (Store.acc (4230%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Valid).
Qed.
End ProtocolDAssertions.
