From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCBDecision ReferenceCBGuardExclusion ReferenceCJumpSetPC ReferenceJumpSetPCControl ReferenceCControlExclusion ReferenceCJumpExplicitPC ReferenceImmediateMuxSemantics ReferenceMULGuardExclusion IMNoExceptionPCControl.
Module ReferenceCBSetPC.










Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma value_26738:Store.acc 26738%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26737%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else[::true]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(308,24)26738%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_type 26737%num ltac:(cbn[NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.targets List.In];tauto)view)!zext0 in Value.
 case:(is_zero(Store.acc 26748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_26684:Store.acc 26684%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26694%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26683%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else[::true]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(308,74)26684%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_type 26683%num ltac:(cbn[NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.targets List.In];tauto)view)!zext0 in Value.
 case:(is_zero(Store.acc 26694%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma tail_clear op:
 is_zero(Store.acc(NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 26737%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=>Active.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 26790%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_26737 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 26805%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_26793 view)Zero. clear Zero.
 have Zero:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view.
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_26806 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 26832%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_26819 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 32743%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_26833 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 32768%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_32748 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 32793%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_32773 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 32818%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_32798 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 32843%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_32823 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 32868%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_32848 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 32893%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_32873 view)Zero. clear Zero.
 have Zero:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 33018%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_32962 view)Zero. clear Zero.
 reflexivity.
Qed.
Theorem raw_setpc op:
 is_zero(Store.acc(NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 15249%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.ReferenceCBDecision.ReferenceCBDecision.taken op(NutProof.ReferenceCBDecision.ReferenceCBDecision.register_value view)].
Proof.
 move=>Active. have Tail:=tail_clear op Active. have Decision:=NutProof.ReferenceCBDecision.ReferenceCBDecision.actual_condition view op Active.
 have Z20870:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 20870%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 have Z21070:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes op view(erefl true)Active 21070%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)ltac:(destruct op;reflexivity).
 rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_15249 view)Z20870(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_20871 view)Z21070.
 destruct op.
 - have Other:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 26682%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_21071 view)Other(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_26683 view)Active value_26738 Decision Tail.
   by case:(NutProof.ReferenceCBDecision.ReferenceCBDecision.taken NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ(NutProof.ReferenceCBDecision.ReferenceCBDecision.register_value view)).
 - rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_21071 view)Active value_26684 Decision.
   have Other:=NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 26736%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_26683 view)Other Tail.
   by case:(NutProof.ReferenceCBDecision.ReferenceCBDecision.taken NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ(NutProof.ReferenceCBDecision.ReferenceCBDecision.register_value view)).
Qed.
Lemma sequential_flag op:
 is_zero(Store.acc(NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~NutProof.ReferenceCBDecision.ReferenceCBDecision.taken op(NutProof.ReferenceCBDecision.ReferenceCBDecision.register_value view)].
Proof.
 move=>Active Clear Reset.
 have[Valid _]:=ReferenceCBPrimeSource.ReferenceCBPrimeSource.active_instruction view op Active.
 have NoTrap:=IMNoExceptionPCControl.IMNoExceptionPCControl.reference_raise_clear view Clear Reset.
 have Raw:=raw_setpc op Active.
 have FlagType:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,87)15241%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite FlagType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_15246 view)(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_15247 view)Valid(NutProof.ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.actual_value_15248 view)NoTrap Raw in Value.
 by case:(NutProof.ReferenceCBDecision.ReferenceCBDecision.taken op(NutProof.ReferenceCBDecision.ReferenceCBDecision.register_value view))in Value|-*.
Qed.
End Actual.
Print Assumptions raw_setpc.
Print Assumptions sequential_flag.
End ReferenceCBSetPC.
