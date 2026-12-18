From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUValidCell.
From NutFixed Require Import CSRPortIFURenew CSRPortIFUClean CSRPortIFUFlow CSRPortPCFIFO.
Module CSRPortIFURelayNext.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUValidCell.CSRPortIFUValidCell
 CSRPortIFURenew.CSRPortIFURenew CSRPortPCFIFO.CSRPortPCFIFO CSRPortIFUFlow.CSRPortIFUFlow.
Definition occupied x:=lsb (Store.acc 5709%num x).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUReadyTypes.CSRPortIFUReadyTypes.widths snap).
Theorem advance:
 lsb (Store.acc 5709%num (C.next_registers (view_state v))) =
 if ~~is_zero (Store.acc 205%num x) || clear x then false
 else ((load x && vm x) || (occupied x && ~~released x)).
Proof.
 have B5860:=IBF91Cone.band_value _ _ _ _ 5860%num 204%num 5858%num
    (wt 204%num 1 ltac:(vm_compute;reflexivity))
    (wt 5858%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5860)).
 have B5864:=IBF91Cone.band_value _ _ _ _ 5864%num 204%num 5858%num
    (wt 204%num 1 ltac:(vm_compute;reflexivity))
    (wt 5858%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5864)).
 have B5863:=IBF91Cone.band_value _ _ _ _ 5863%num 5864%num 5845%num
    (wt 5864%num 1 ltac:(vm_compute;reflexivity))
    (wt 5845%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5863)).
 have [_ V5862]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5862)) Logic.eq_refl.
 rewrite (const_mux _ _ _ _ _ (wt 5709%num 1 ltac:(vm_compute;reflexivity))) in V5862.
 cbn [L.type_of_fexpr] in V5862. rewrite (wt 5709%num 1 ltac:(vm_compute;reflexivity)) maxnn IBF91Cone.fit_one in V5862.
 have [_ V5861]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5861)) Logic.eq_refl.
 rewrite (const_mux _ _ _ _ _ (wt 5862%num 1 ltac:(vm_compute;reflexivity))) in V5861.
 cbn [L.type_of_fexpr] in V5861. rewrite (wt 5862%num 1 ltac:(vm_compute;reflexivity)) maxnn IBF91Cone.fit_one in V5861.
 have [_ V5708]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5708)) Logic.eq_refl.
 rewrite (const_mux _ _ _ _ _ (wt 5861%num 1 ltac:(vm_compute;reflexivity))) in V5708.
 cbn [L.type_of_fexpr] in V5708. rewrite (wt 5861%num 1 ltac:(vm_compute;reflexivity)) maxnn IBF91Cone.fit_one in V5708.
 rewrite (proj2 B5864) in B5863.
 have Save:=next v Live. cbn [reg] in Save.
 have Clean:=proj1 (CSRPortIFUClean.CSRPortIFUClean.pulses v). unfold lane_store in Clean.
 rewrite /load /vm /occupied /released (mode v) Save /body /width
   (const_mux _ _ _ _ _ (wt 5708%num 1 ltac:(vm_compute;reflexivity)))
   /lane_store V5708 V5861 V5862 (proj2 B5863) (proj2 B5860) Clean.
 case:(is_zero (Store.acc 205%num _));last reflexivity.
 case:(clear _);first reflexivity.
 case:(lsb (Store.acc 204%num _) && lsb (Store.acc 5858%num _));
 case:(lsb (Store.acc 5845%num _));case:(is_zero (Store.acc 5865%num _));
 by case:(lsb (Store.acc 5709%num _)).
Qed.
End Edge.
Print Assumptions advance.
End CSRPortIFURelayNext.
