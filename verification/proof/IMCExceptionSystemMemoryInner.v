From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTLSUInputLive DUTLSUFunctionWidth DUTLSUIdleInputsBindings
 DUTLSURequestOwnerTypes DUTLSUNonAtomicInput
 DUTLSUMisalignmentBindings ImmediatePayloadNodeSemantics MscratchWriteOwnerSignal.
From NutProof Require IMCExceptionFaultOwnerValid.
Module IMCExceptionSystemMemoryInner.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Local Opaque Store.acc TE.vtyp.
Ltac member := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;
 cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto.
Ltac wire := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;
 cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto.
Ltac node := apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;
 cbn [DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto.
Ltac iw := apply DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wire_type;
 cbn [DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires List.In];tauto.
Ltac im := apply DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.member_pending;
 cbn [DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.statements List.In];tauto.
Ltac mis := apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;
 cbn [DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto.

Section Actual.
Context {choices phase previous inputs states} (ex:edge_view choices phase previous inputs states).
Local Notation d := (lane_store ex).
Local Notation te := (view_types ex).

(* Inner valid precedes alignment checking. This direction does not use
   an issued request, the absence of a trap or an empty request queue. *)
Lemma inner_live :
 Store.acc 44938%num d=zeros 3 -> Store.acc 41573%num d=[::true] ->
 Store.acc 45171%num d=[::false] -> Store.acc 44959%num d=[::true].
Proof.
 move=> Idle Active Atomic.
 have TV:TE.vtyp 41573%num te=Fuint 1 by wire.
 have TI:TE.vtyp 44938%num te=Fuint 3 by wire.
 have [T45 V45]:=binary ex true 45145%num 41573%num 45171%num true false
    ltac:(member) TV ltac:(node) Active Atomic.
 have [T51 V51]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45151%num (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Eref VarOrder.T 45145%num) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V51.
 cbn [LoFirrtl.type_of_fexpr] in V51,T51. rewrite T45 V45 in V51. rewrite ?T45 in T51.
 change (TE.vtyp 45151%num te=Fuint 1) in T51.
 change (Store.acc 45151%num d=[::true]) in V51.
 have [T29 V29]:=binary ex true 45029%num 41573%num 45151%num true true
   ltac:(member) TV T51 Active V51.
 have [_ V11]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 44911%num (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Econst VarOrder.T (Fuint 3) [::false;false;false]) (@Eref VarOrder.T 44938%num)) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V11. cbn [LoFirrtl.type_of_fexpr] in V11.
 rewrite TI Idle in V11. change (Store.acc 44911%num d=[::true]) in V11.
 have T28:TE.vtyp 45028%num te=Fuint 1 by node.
 have [_ V58]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 44958%num (@Emux VarOrder.T (@Eref VarOrder.T 44911%num)
      (@Eref VarOrder.T 45029%num) (@Eref VarOrder.T 45028%num)) ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref in V58. cbn [LoFirrtl.type_of_fexpr] in V58.
 rewrite T29 T28 V11 V29 in V58.
 by rewrite (lane_reference_connection ex 44959%num 44958%num 1 ltac:(member) ltac:(wire)) V58.
Qed.

Lemma non_atomic a b c e f g :
 Store.acc 41569%num d=[::a;b;c;e;f;false;g] ->
 Store.acc 45171%num d=[::false] /\ Store.acc 44941%num d=[::false].
Proof.
 move=> Function.
 split.
 { have [_ Bit]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
      choices phase [::] te d 45171%num 41569%num 5 5
      (view_nodes ex 45171%num (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T 41569%num)) ltac:(member)).
   by rewrite Bit Function. }
 have [Off _]:=DUTLSUNonAtomicInput.DUTLSUNonAtomicInput.non_atomic_requests
   choices phase previous inputs states ex a b c e f g Function.
 have Z:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero
   ex 44940%num 44968%num ltac:(im) ltac:(by rewrite Off).
 have Zero:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero
   ex 44941%num 44940%num ltac:(im) Z.
 have Bit:=bit_value ex 44941%num ltac:(by rewrite
   (lane_reference_connection ex 44941%num 44940%num 1 ltac:(im) ltac:(iw)) fit_uint_low size_low).
 by rewrite Zero in Bit.
Qed.

(* The EX function word may be any non-atomic seven-bit code.
   Instruction decoding is needed only in the caller. *)
Theorem inner_controls word :
 size word=7 -> extract 5 5 word=[::false] ->
 Store.acc 44938%num d=zeros 3 ->
 Store.acc 8009%num d=[::true] -> Store.acc 7951%num d=[::false] ->
 Store.acc 7967%num d=from_nat 3 1 -> Store.acc 7966%num d=word ->
 Store.acc 45519%num d=extract 3 3 word /\ Store.acc 45319%num d=extract 1 0 word /\
 Store.acc 44959%num d=[::true] /\ Store.acc 44941%num d=[::false].
Proof.
 move=> Width Code Idle Live Flush FU Fn.
 have Active:=DUTLSUInputLive.DUTLSUInputLive.live_lsu_ex_is_input
   choices phase previous inputs states ex FU Live Flush.
 have Func:=lane_reference_connection ex 41569%num 7966%num 7 ltac:(im) ltac:(iw).
 have Inner:=DUTLSUFunctionWidth.DUTLSUFunctionWidth.idle_function_is_ex_function ex Idle.
 rewrite Fn (fit_at_width 7 word Width) in Func,Inner.
 have [NA Off]:Store.acc 45171%num d=[::false] /\ Store.acc 44941%num d=[::false].
 { destruct word as [|a [|b [|c [|e [|f [|h [|g [|last rest]]]]]]]];try discriminate Width.
   destruct h;first discriminate Code.
   exact(non_atomic a b c e f g Func). }
 have [_ W]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te d 45519%num 44954%num 3 3
   (view_nodes ex 45519%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T 44954%num)) ltac:(mis)).
 have [_ S]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te d 45319%num 44954%num 1 0
   (view_nodes ex 45319%num (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T 44954%num)) ltac:(mis)).
 rewrite Inner in W,S.
 split;first exact W.
 split;first exact S.
 exact (conj (inner_live Idle Active NA) Off).
Qed.
End Actual.
Print Assumptions inner_live.
Print Assumptions inner_controls.
End IMCExceptionSystemMemoryInner.
