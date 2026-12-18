From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot LSUIdleTypes LSUIdleCone LSUIdleRegister.
Module LSUIdleStep.
Export SharedCircuitAliases.ExportCircuit.
Module T := LSUIdleTypes.LSUIdleTypes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Import ActualFlatEdgeView ActualRegisterLane.
Definition no_atomic store := Store.acc 80183%num store = [::false] /\
 Store.acc 80204%num store = [::false] /\ Store.acc 80211%num store = [::false].
Lemma flush_member : List.In (@Snode VarOrder.T 80225%num
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T 80228%num) (@Eref VarOrder.T 76021%num))) T.nodes.
Proof. vm_compute; repeat (first [left;reflexivity|right]). Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem frontier {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80153%num (lane_store view) = zeros 3 -> no_atomic (lane_store view) ->
 exists flush sc_word other_word, V.frontier_facts (view_types view) (lane_store view)
 (LSUIdleCone.LSUIdleCone.frontier flush sc_word other_word).
Proof.
 move=> Idle [AMO [LR SC]]. have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have [flush Flush] := ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 80225%num
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T 80228%num) (@Eref VarOrder.T 76021%num))
 ltac:(apply snode_is_pending;exact (T.member _ flush_member))
 (T.typed Snap 80225%num (Fuint 1) ltac:(unfold T.targets;repeat (first [left;reflexivity|right]))).
 exists flush,(Store.acc 80362%num (lane_store view)),(Store.acc 80232%num (lane_store view)).
 unfold V.frontier_facts,LSUIdleCone.LSUIdleCone.frontier.
 constructor.
 - split; [exact (T.typed Snap 80153%num (Fuint 3) ltac:(unfold T.targets;repeat (first [left;reflexivity|right])))|exact Idle].
 - constructor.
   + split; [exact (T.typed Snap 80183%num (Fuint 1) ltac:(unfold T.targets;repeat (first [left;reflexivity|right])))|exact AMO].
   + constructor.
     * split; [exact (T.typed Snap 80204%num (Fuint 1) ltac:(unfold T.targets;repeat (first [left;reflexivity|right])))|exact LR].
     * constructor.
       -- split; [exact (T.typed Snap 80211%num (Fuint 1) ltac:(unfold T.targets;repeat (first [left;reflexivity|right])))|exact SC].
       -- constructor.
          ++ split; [exact (T.typed Snap 80362%num (Fuint 3) ltac:(unfold T.targets;repeat (first [left;reflexivity|right])))|reflexivity].
          ++ constructor.
             ** split; [exact (T.typed Snap 80232%num (Fuint 3) ltac:(unfold T.targets;repeat (first [left;reflexivity|right])))|reflexivity].
             ** constructor; last constructor.
                split; [exact (T.typed Snap 80225%num (Fuint 1) ltac:(unfold T.targets;repeat (first [left;reflexivity|right])))|exact Flush].
Qed.
Theorem transition {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80153%num (lane_store view) = zeros 3 -> no_atomic (lane_store view) ->
 Store.acc 80153%num (C.next_registers (view_state view)) = zeros 3 /\
 Store.acc 80126%num (lane_store view) = [::true].
Proof.
 move=> Idle NoA. have [flush [sc_word [other_word Front]]] := frontier view Idle NoA.
 have [Typ Word] := LSUIdleCone.LSUIdleCone.control_value view flush sc_word other_word
 80152%num (Fuint 3) (zeros 3) Front ltac:(right;by left).
 have [_ Active] := LSUIdleCone.LSUIdleCone.control_value view flush sc_word other_word
 80126%num (Fuint 1) [::true] Front ltac:(by left).
 split; [exact (LSUIdleRegister.LSUIdleRegister.next_zero view Typ Word)|exact Active].
Qed.
Print Assumptions transition.
End LSUIdleStep.
