From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryPrelaunchWindow DUTLSUInputOwner DUTLSUInputNoFlush DUTLiveTrap DUTMisalignmentException EXValidFields DUTLSUMisalignmentBindings.
Module DUTMemoryPrelaunchNoTrap.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma input_live : is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intros Active.
 have Alias:Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply(EXValidFields.EXValidFields.control_reference view);cbn[EXValidBindings.EXValidBindings.control_equation_statements EXValidBindings.EXValidBindings.control_frontier List.In];tauto. }
 have Width:size(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 destruct(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width) as [bit Word].
 destruct bit;first exact Word.
 have Disabled:=DUTLSUInputOwner.DUTLSUInputOwner.invalid_ex_disables_lsu choices phase previous inputs states view Word.
 rewrite Disabled in Active. discriminate Active.
Qed.
Lemma input_no_trap_alignment :
 is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Active NoTrap.
 have Live:=input_live Active.
 have Flush:=DUTLSUInputNoFlush.DUTLSUInputNoFlush.active_input_no_flush choices phase previous inputs states view Active.
 split.
 - have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44972%num 45248%num 1
   ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto)
   ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto).
   have Width:size(Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
   { by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
   destruct(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width) as [bit Word].
   destruct bit;last exact Word.
   have Exception:=DUTMisalignmentException.DUTMisalignmentException.misalignment_exception view(or_intror Word).
   have Trap:=DUTLiveTrap.DUTLiveTrap.exception_trap view Live Flush Exception.
   rewrite Trap in NoTrap. discriminate NoTrap.
 - have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44971%num 45247%num 1
   ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto)
   ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto).
   have Width:size(Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
   { by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
   destruct(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width) as [bit Word].
   destruct bit;last exact Word.
   have Exception:=DUTMisalignmentException.DUTMisalignmentException.misalignment_exception view(or_introl Word).
   have Trap:=DUTLiveTrap.DUTLiveTrap.exception_trap view Live Flush Exception.
   rewrite Trap in NoTrap. discriminate NoTrap.
Qed.
Lemma function_bit_false b0 b1 b2 b3 b4 b6 :
 Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b0;b1;b2;b3;b4;false;b6] ->
 Store.acc 45171%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Function.
 have Typ:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45171%num
 (@Eprim_unop VarOrder.T(Uextr 5 5)(@Eref VarOrder.T 41569%num))
 ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Node Logic.eq_refl.
 change(Store.acc 45171%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.eunop_op(Uextr 5 5)(TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite Typ Function in Value. exact Value.
Qed.
Theorem input_no_trap_window b0 b1 b2 b3 b4 b6 :
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b0;b1;b2;b3;b4;false;b6] ->
 is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intros Outer Function Input NoTrap.
 have[Load Store]:=input_no_trap_alignment Input NoTrap.
 exact(DUTMemoryPrelaunchWindow.DUTMemoryPrelaunchWindow.prelaunch_window view Outer Input(function_bit_false b0 b1 b2 b3 b4 b6 Function)Load Store).
Qed.
End Actual.
Print Assumptions input_no_trap_alignment.
Print Assumptions input_no_trap_window.
End DUTMemoryPrelaunchNoTrap.
