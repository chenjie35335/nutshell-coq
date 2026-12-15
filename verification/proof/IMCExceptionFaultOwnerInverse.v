From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRInstructionValidBindings CSRInstructionValidPortGate EffectiveWriteIntent.
From NutProof Require IMCExceptionEventDelay.
Module IMCExceptionFaultOwnerInverse.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Import IMCExceptionEventDelay.IMCExceptionEventDelay.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.

Section Live.
Import CSRInstructionValidBindings.CSRInstructionValidBindings.
Import CSRInstructionValidPortGate.CSRInstructionValidPortGate.
Ltac member := apply CSRInstructionValidBindings.CSRInstructionValidBindings.pending;
 cbn [CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto.
Ltac field := apply CSRInstructionValidBindings.CSRInstructionValidBindings.field_type;
 cbn [CSRInstructionValidBindings.CSRInstructionValidBindings.fields List.In];tauto.
Context {choices phase previous inputs states} (view:edge_view choices phase previous inputs states).
Local Notation d := (lane_store view).
Theorem live_ports :
 is_zero (Store.acc 41496%num d)=false ->
 Store.acc 8009%num d=[::true] /\ Store.acc 7951%num d=[::false] /\
 Store.acc 41543%num d=[::Store.acc 7967%num d == from_nat 3 3] /\
 Store.acc 41573%num d=[::Store.acc 7967%num d == from_nat 3 1].
Proof.
 move=>Active.
 have [valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(member)ltac:(field).
 have [flush Flush]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num ltac:(member)ltac:(field).
 have Unit:=lane_reference_connection view 7967%num 7596%num 3 ltac:(member)ltac:(field).
 have Width:size(Store.acc 7967%num d)=3 by rewrite Unit fit_uint_low size_low.
 have [a [b [c Encoding]]]:=three_bits _ Width.
 have EValid:=values view valid flush a b c Encoding Valid Flush 41496%num[::valid&& ~~flush]ltac:(cbn[targets List.In];tauto).
 have ECSR:=values view valid flush a b c Encoding Valid Flush 41543%num[::([::a;b;c]==from_nat 3 3)&&valid&& ~~flush]ltac:(cbn[targets List.In];tauto).
 have ELSU:=values view valid flush a b c Encoding Valid Flush 41573%num[::([::a;b;c]==from_nat 3 1)&&valid&& ~~flush]ltac:(cbn[targets List.In];tauto).
 rewrite EValid in Active. destruct valid,flush;try discriminate Active.
 split;first exact Valid. split;first exact Flush.
 rewrite ECSR ELSU Encoding. split.
 - by case:([::a;b;c]==from_nat 3 3).
 - by case:([::a;b;c]==from_nat 3 1).
Qed.
End Live.

Section Fault.
Context {choices p0 p1 older i0 s0 i1 s1}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1).
Local Notation d := (lane_store ex).
Local Notation w := (lane_store wb).

(* No commit, reference event, or EX payload is assumed. A captured
   synchronous event itself locates a live owner on the preceding edge. *)
Theorem captured_sync :
 is_zero (Store.acc 42657%num d)=true ->
 ~~is_zero (Store.acc 41924%num w)=true ->
 is_zero (Store.acc 1297%num d)=true /\
 Store.acc 42680%num d=[::true] /\ Store.acc 42038%num d=[::true] /\
 Store.acc 8009%num d=[::true] /\ Store.acc 7951%num d=[::false] /\
 Store.acc 41543%num d=[::Store.acc 7967%num d == from_nat 3 3] /\
 Store.acc 41573%num d=[::Store.acc 7967%num d == from_nat 3 1].
Proof.
 move=>IRQ WB.
 have [_ [_ [Trap _]]]:=control ex.
 have [_ [word [_ X]]]:=view_nodes ex 42038%num
   (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T 43251%num))
   (IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.statement 41 Logic.eq_refl).
 change (Store.acc 42038%num d = LoCircuit.LoCircuit.fit (Fuint 1) word) in X.
 have Xb:=bit_value ex 42038%num ltac:(by rewrite X fit_uint_low size_low).
 rewrite (wb_capture ex wb) Trap IRQ in WB.
 case R:(is_zero (Store.acc 1297%num d));case S:(is_zero (Store.acc 42038%num d));
 case V:(is_zero (Store.acc 41496%num d));rewrite R S V in WB;try discriminate WB.
 split;first reflexivity. split;first by rewrite Trap S IRQ V.
 split;last exact (live_ports ex V).
 by rewrite S in Xb.
Qed.
End Fault.
End IMCExceptionFaultOwnerInverse.
