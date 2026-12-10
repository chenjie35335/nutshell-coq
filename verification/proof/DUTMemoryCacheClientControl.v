From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates LoExpressionFacts.
From NutProof Require DUTMemoryCacheClientBindings DUTMemoryArbiterHandshake DUTMemoryCacheTransition UIntComparisonZero.
Module DUTMemoryCacheClientControl.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.control_equation_pending;cbn[DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_3436:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.initial_3436.
 - exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.frame_3436. Qed.
Lemma type_213:TE.vtyp 213%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.initial_213.
 - exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.frame_213. Qed.
Lemma type_59:TE.vtyp 59%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.initial_59.
 - exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.frame_59. Qed.
Lemma type_271:TE.vtyp 271%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.initial_271.
 - exact DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.frame_271. Qed.
Theorem busy_no_request :is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Busy.
 have Excluded:=UIntComparisonZero.UIntComparisonZero.nonzero_literal_excluded (Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false;false]Busy Logic.eq_refl.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3443%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3436%num)(@Econst VarOrder.T(Fuint 3)[::false;false;false]))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite type_3436 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison ?zext0 Excluded in Value.
 change(Store.acc 3443%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Value.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 213%num 3443%num 1 ltac:(member)type_213.
 rewrite Value in Port. change(Store.acc 213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Port.
 have Band:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3517%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 213%num)(@Eref VarOrder.T 58%num))ltac:(apply DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_pending;cbn[DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_statements List.In];tauto).
 have [_ Result]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3517%num 213%num 58%num type_213(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.type_58 view)Band.
 by rewrite Port DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in Result.
Qed.
Theorem resets_equal :Store.acc 271%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Cache:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 59%num 2%num 1 ltac:(member)type_59.
 have Arb:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 271%num 2%num 1 ltac:(member)type_271.
 by rewrite Arb Cache.
Qed.
Theorem next_busy_reset_off :size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 ->
 is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 271%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Width Busy. have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Width.
 rewrite resets_equal.
 case Reset:(is_zero(Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;first exact Reset.
 rewrite Next in Busy. discriminate Busy.
Qed.
End Actual.
Print Assumptions busy_no_request.
Print Assumptions next_busy_reset_off.
End DUTMemoryCacheClientControl.
