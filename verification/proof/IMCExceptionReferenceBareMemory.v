From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require IMCCompressedMemoryVMZero IMReferenceMemoryVMZero.
From NutProof Require IMCExceptionReferenceOriginRows IMCExceptionReferenceOriginIllegal IMCExceptionReferenceByte.

Module IMCExceptionReferenceBareMemory.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Local Opaque Store.acc.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation root := (Store.acc 14638%num s=zeros 64).
Local Notation machine := (Store.acc 9626%num s=[::true;true]).

(* No alignment restriction is used. Even when a compressed address is odd,
   these eight reference handlers can report only a failed translation. *)
Lemma compressed :
 root -> compressed_memory view=false.
Proof.
 move=>Root.
 have All:=IMCCompressedMemoryVMZero.IMCCompressedMemoryVMZero.actual_all_vm_off view Root.
 have Off: forall id, List.In id IMCCompressedMemoryVMZero.IMCCompressedMemoryVMZero.gates ->
  is_zero(Store.acc id s)=true.
 { move=>id Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All Member). }
 unfold compressed_memory,enabled.
 rewrite (Off 27280%num) ?(Off 24318%num) ?(Off 27901%num) ?(Off 24890%num)
   ?(Off 26919%num) ?(Off 23980%num) ?(Off 27601%num) ?(Off 24589%num);
   try solve [cbn[IMCCompressedMemoryVMZero.IMCCompressedMemoryVMZero.gates List.In];tauto].
 by rewrite !andbF.
Qed.

(* Ordinary non-byte accesses retain their explicit address-alignment rows.
   Only the auxiliary fault bits and byte checks disappear here. *)
Lemma ordinary :
 root -> other_before view=false /\ other_after view=false.
Proof.
 move=>Root.
 have All:=IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.actual_all_vm_off view Root.
 have Off: forall id, List.In id IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates ->
  is_zero(Store.acc id s)=true.
 { move=>id Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All Member). }
 have [B0[B1 B2]]:=IMCExceptionReferenceByte.IMCExceptionReferenceByte.flags view.
 unfold other_before,other_after,enabled.
 rewrite B0 B1 B2 (Off 30831%num) ?(Off 30607%num) ?(Off 30358%num) ?(Off 28158%num)
   ?(Off 32547%num) ?(Off 32204%num) ?(Off 31845%num) ?(Off 28508%num)
   ?(Off 31485%num) ?(Off 31181%num) ?(Off 28864%num);
   try solve [cbn[IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates List.In];tauto].
 cbn[negb andb orb]. rewrite !andbF. by split.
Qed.

Definition remainder :=
 jump_or_branch view || return_event view || csr_event view || default_event view.
Theorem residual_exact :
 machine -> root -> residual view=remainder.
Proof.
 move=>Machine Root.
 have [B A]:=ordinary Root.
 have Fetch:=IMCExceptionReferenceOriginIllegal.IMCExceptionReferenceOriginIllegal.no_fetch_page_fault view Machine.
 unfold residual,remainder,initial_event.
 rewrite B A (compressed Root).
 unfold enabled. rewrite Fetch. by rewrite !orbF.
Qed.
Theorem event_exact :
 machine -> root ->
 (is_zero(Store.acc 14810%num s)=false <->
 is_zero(Store.acc 9772%num s)=false /\
 ((exists i, is_zero(Store.acc (key i) s)=false /\ event_condition i s) \/ remainder=true)).
Proof.
 move=>Machine Root. rewrite -(residual_exact Machine Root). exact(event_iff view Machine).
Qed.
End Actual.
Print Assumptions compressed.
Print Assumptions ordinary.
Print Assumptions residual_exact.
Print Assumptions event_exact.
End IMCExceptionReferenceBareMemory.
