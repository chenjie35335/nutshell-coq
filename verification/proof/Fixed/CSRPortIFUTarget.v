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
From NutFixed Require Import CSRPortIFUTargetTypes RFPortJointBits CSRPortIFUPacket.
Module CSRPortIFUTarget.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m81008:check_node dictionary lo_module_0_stmt_17532.
Proof. vm_compute;reflexivity. Qed.
Lemma m81007:check_node dictionary lo_module_0_stmt_17533.
Proof. vm_compute;reflexivity. Qed.
Lemma m81005:check_node dictionary lo_module_0_stmt_17534.
Proof. vm_compute;reflexivity. Qed.
Lemma m80789:check_node dictionary lo_module_0_stmt_17535.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUTargetTypes.CSRPortIFUTargetTypes.widths snap).
Theorem target:
 Store.acc 80789%num x=
 if ~~is_zero (Store.acc 80819%num x) then
   low 39 (LoFirrtl.addB_ext (Store.acc 76112%num x) (Store.acc 76074%num x))
 else low 39 (Store.acc 81006%num x).
Proof.
 have [_ [Top _]]:=RFJointBits.raw snap 80789%num 81005%num 38 0 m80789.
 have [_ V81008]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81008)) Logic.eq_refl.
 have [_ V81007]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81007)) Logic.eq_refl.
 have [_ V81005]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81005)) Logic.eq_refl.
 rewrite value_binary !value_ref in V81008. cbn [L.type_of_fexpr] in V81008.
 rewrite (wt 76112%num 39 ltac:(vm_compute;reflexivity)) (wt 76074%num 64 ltac:(vm_compute;reflexivity)) in V81008.
 change (Store.acc 81008%num x=C.fit (Fuint 65)
   (LoFirrtl.addB_ext (Store.acc 76112%num x) (Store.acc 76074%num x))) in V81008.
 change (Store.acc 81007%num x=C.fit
  (L.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T 81008%num)) (view_types v))
  (L.eunop_op (Utail 1) (TE.vtyp 81008%num (view_types v)) (Store.acc 81008%num x))) in V81007.
 cbn [L.type_of_fexpr] in V81007. rewrite (wt 81008%num 65 ltac:(vm_compute;reflexivity)) in V81007.
 change (Store.acc 81007%num x=C.fit (Fuint 64)
   (low (size (Store.acc 81008%num x)-1) (Store.acc 81008%num x))) in V81007.
 rewrite value_mux !value_ref in V81005. cbn [L.type_of_fexpr] in V81005.
 rewrite (wt 81007%num 64 ltac:(vm_compute;reflexivity)) (wt 81006%num 65 ltac:(vm_compute;reflexivity)) in V81005.
 change (Store.acc 81005%num x=C.fit (Fuint 65)
   (if ~~is_zero (Store.acc 80819%num x) then zext 1 (Store.acc 81007%num x)
   else zext 0 (Store.acc 81006%num x))) in V81005.
 change (Store.acc 80789%num x=extract 38 0 (Store.acc 81005%num x)) in Top.
 rewrite Top -(@low_as_extract 39 _ (erefl true)) V81005 fit_uint_low
  (low_low _ (Logic.eq_refl true:39<=65)).
 case:(~~is_zero _);rewrite CSRPortIFUPacket.CSRPortIFUPacket.low_zext_any;last reflexivity.
 rewrite V81007 V81008 !fit_uint_low size_low.
 by rewrite !(low_low _ (Logic.eq_refl true:39<=64)) (low_low _ (Logic.eq_refl true:39<=65)).
Qed.
End Edge.
Print Assumptions target.
End CSRPortIFUTarget.
