From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCacheTypes CSRPortIFUCacheStateBits CSRPortIFUCacheFlushBits CSRPortIFUCacheResponseCone.
Module CSRPortIFUCacheResponseState.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.
Module K := CSRPortIFUCacheResponseCone.CSRPortIFUCacheResponseCone.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma selected_state flush a b c : K.result flush a b c = true ->
 a = true /\ b = false /\ c = true /\ flush = false.
Proof. destruct flush,a,b,c; vm_compute; intros H; try discriminate; repeat split; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem actual choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 5596%num (lane_store view) = [::true] ->
 Store.acc 5591%num (lane_store view) = [::true;false;true] /\
 Store.acc 5587%num (lane_store view) = [::false].
Proof.
 move=> Init Trace Live.
 have [a [b [c State]]] := CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.current
 choices init start xs phase previous sample states view Init Trace.
 have [flush Flush] := CSRPortIFUCacheFlushBits.CSRPortIFUCacheFlushBits.current
 choices init start xs phase previous sample states view Init Trace.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Front : V.frontier_facts (view_types view) (lane_store view) (K.frontier flush a b c).
 { unfold V.frontier_facts,K.frontier. constructor.
   - split; [exact (T.typed Snap 5591%num (Fuint 3) ltac:(unfold T.targets; by left))|exact State].
   - constructor; last constructor. split.
     + exact (T.typed Snap 5587%num (Fuint 1) ltac:(unfold T.targets; do 2 right; left; reflexivity)).
     + exact Flush. }
 have [_ Word] := K.control_value view flush a b c 5596%num (Fuint 1)
 [::K.result flush a b c] Front ltac:(unfold K.targets; by left).
 have Eq := Logic.eq_trans (Logic.eq_sym Word) Live. injection Eq as Result.
 have [A [B [C F]]] := selected_state flush a b c Result.
 rewrite A B C in State. rewrite F in Flush. exact (conj State Flush).
Qed.
Print Assumptions actual.
End CSRPortIFUCacheResponseState.
