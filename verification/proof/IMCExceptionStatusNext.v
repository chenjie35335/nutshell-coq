From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusPriorityUpdate MstatusOldStateBindings IMPrivilegeHoldControl.
From NutProof Require IMCExceptionStatusEntry.
Module IMCExceptionStatusNext.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionStatusEntry.IMCExceptionStatusEntry.
Import MstatusPriorityUpdate.MstatusPriorityUpdate.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.

Definition dut_other_controls (s:Store.t) :=
 is_zero (Store.acc 42818%num s)=true /\ is_zero (Store.acc 42916%num s)=true /\
 is_zero (Store.acc 43018%num s)=true /\ is_zero (Store.acc 43890%num s)=true /\
 is_zero (Store.acc 43946%num s)=true.
Definition ref_other_controls (s:Store.t) :=
 is_zero (Store.acc 15276%num s)=true /\ is_zero (Store.acc 16207%num s)=true /\
 is_zero (Store.acc 17133%num s)=true /\ is_zero (Store.acc 18066%num s)=true /\
 is_zero (Store.acc 18992%num s)=true /\ is_zero (Store.acc 19917%num s)=true /\
 is_zero (Store.acc 20870%num s)=true /\ is_zero (Store.acc 21070%num s)=true.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation next := (LoCircuit.LoCircuit.next_registers (view_state view)).

(* Each implementation takes its own event, independently of when the
   matching instruction appears on the other side of the pipeline. *)
Theorem dut_status_next :
 (is_zero (Store.acc 41544%num s)=true ->
  Store.acc 41901%num s=reset_word /\
  (is_zero (Store.acc 42680%num s)=false ->
   Store.acc 41960%num s=[::true;true] /\ is_zero (Store.acc 42784%num s)=true) /\
  (is_zero (Store.acc 42680%num s)=true -> dut_other_controls s)) ->
 Store.acc 41901%num next=reset_word.
Proof.
 move=>Step. rewrite (actual_dut_next view).
 change (dut_next s=reset_word). unfold dut_next.
 case Reset:(is_zero (Store.acc 41544%num s));last reflexivity.
 have [Old [On Off]]:=Step Reset.
 unfold dut_data,select64.
 case Trap:(is_zero (Store.acc 42680%num s)).
 - have [MR [SR [UR [MW SW]]]]:=Off Trap.
   rewrite MR SR UR MW SW Old. reflexivity.
 - have [Mode Nondelegated]:=On Trap.
   rewrite (dut_entry view Old Mode Nondelegated). reflexivity.
Qed.

Lemma reference_frontier :
 Store.acc 9687%num s=reset_word ->
 Store.acc 9688%num s=reset_word /\ Store.acc 14665%num s=reset_word.
Proof.
 move=>Old.
 have Typ:=MstatusUpdateTypes.MstatusUpdateTypes.frontier_type view 9688%num (Fuint 64)
   ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;right;left;reflexivity).
 have Copy:=lane_reference_connection view 9688%num 9687%num 64
   ltac:(apply MstatusOldStateBindings.MstatusOldStateBindings.pending;left;reflexivity) Typ.
 have Node:=view_nodes view 14665%num _
   ltac:(apply MstatusOldStateBindings.MstatusOldStateBindings.pending;right;left;reflexivity).
 have [_ Read]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy
   choices phase [::] _ _ _ _ Node Logic.eq_refl.
 change (Store.acc 14665%num s=LoCircuit.LoCircuit.fit (TE.vtyp 9688%num (view_types view))
   (Store.acc 9688%num s)) in Read.
 rewrite Read Typ Copy Old. split;reflexivity.
Qed.

Theorem reference_status_next :
 (is_zero (Store.acc 8902%num s)=true ->
  Store.acc 9687%num s=reset_word /\
  (is_zero (Store.acc 9772%num s)=false ->
   (is_zero (Store.acc 14810%num s)=false ->
    Store.acc 9626%num s=[::true;true] /\ is_zero (Store.acc 14872%num s)=true) /\
   (is_zero (Store.acc 14810%num s)=true -> ref_other_controls s))) ->
 Store.acc 9687%num next=reset_word.
Proof.
 move=>Step. rewrite (actual_reference_next view).
 change (reference_next s=reset_word). unfold reference_next.
 case Reset:(is_zero (Store.acc 8902%num s));last reflexivity.
 have [Old ValidStep]:=Step Reset.
 have [Wire Alias]:=reference_frontier Old.
 unfold reference_data,select64.
 case Valid:(is_zero (Store.acc 9772%num s));first by rewrite Alias.
 have [On Off]:=ValidStep Valid.
 case Event:(is_zero (Store.acc 14810%num s)).
 - have [C1 [C2 [C3 [C4 [C5 [C6 [MR SR]]]]]]]:=Off Event.
   rewrite C1 C2 C3 C4 C5 C6 MR SR Alias. reflexivity.
 - have [Mode Nondelegated]:=On Event.
   rewrite (reference_entry view Wire Mode Nondelegated). reflexivity.
Qed.
End Actual.
Print Assumptions dut_status_next.
Print Assumptions reference_status_next.
End IMCExceptionStatusNext.

Module IMCExceptionDUTMode.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionStatusNext.
Import IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.
Import IMPrivilegeHoldControl.IMPrivilegeHoldControl.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation next := (LoCircuit.LoCircuit.next_registers (view_state view)).

Lemma trap_mode :
 is_zero (Store.acc 41544%num s)=true -> is_zero (Store.acc 42680%num s)=false ->
 is_zero (Store.acc 42784%num s)=true ->
 Store.acc 41960%num next=[::true;true].
Proof.
 move=>Reset Trap Machine.
 have [_ V]:=node_legacy choices phase [::] _ _ _ _
   (view_nodes view 42690%num _ ltac:(apply pending;unfold statements;do 10 right;left;reflexivity))
   Logic.eq_refl.
 rewrite value_mux value_ref !value_literal Machine in V.
 have [_ T]:=node_legacy choices phase [::] _ _ _ _
   (view_nodes view 41959%num _ ltac:(apply pending;unfold statements;do 11 right;left;reflexivity))
   Logic.eq_refl.
 rewrite value_mux !value_ref Trap V in T. cbn [LoFirrtl.type_of_fexpr] in T.
 rewrite (field_type view 42690%num (Fuint 2) ltac:(unfold fields;do 11 right;left;reflexivity))
         (field_type view 42689%num (Fuint 2) ltac:(unfold fields;do 10 right;left;reflexivity)) in T.
 rewrite (next_priority view) Reset T. reflexivity.
Qed.

Theorem next_policy :
 (is_zero (Store.acc 41544%num s)=true ->
  (is_zero (Store.acc 42680%num s)=false -> is_zero (Store.acc 42784%num s)=true) /\
  (is_zero (Store.acc 42680%num s)=true ->
   Store.acc 41960%num s=[::true;true] /\ dut_other_controls s)) ->
 Store.acc 41960%num next=[::true;true].
Proof.
 move=>Step.
 case Reset:(is_zero (Store.acc 41544%num s));last exact(actual_reset view Reset).
 have [On Off]:=Step Reset.
 case Trap:(is_zero (Store.acc 42680%num s));last exact(trap_mode Reset Trap (On Trap)).
 have [Old [MR [SR [UR _]]]]:=Off Trap.
 rewrite (actual_hold view Reset Trap MR SR UR) Old. reflexivity.
Qed.
End Actual.
Print Assumptions next_policy.
End IMCExceptionDUTMode.
