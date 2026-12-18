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
Module CSRPortIFUTagResponse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.
Lemma p81807:chain S.table S.base regs 1 81807%num 5801%num [::15828;102311;96728].
Proof. vm_compute;reflexivity. Qed.
Lemma p186:chain S.table S.base regs 1 186%num 5596%num [::102783;97002].
Proof. vm_compute;reflexivity. Qed.
Lemma m5801:check_node dictionary lo_module_0_stmt_96680.
Proof. vm_compute;reflexivity. Qed.
Lemma m5596:check_node dictionary lo_module_0_stmt_96941.
Proof. vm_compute;reflexivity. Qed.
Lemma m87057:check_node dictionary lo_module_0_stmt_9539.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUTagTypes.CSRPortIFUTagTypes.widths snap).
Theorem normal:
 valid x=true ->is_zero (Store.acc 5843%num x)=true ->Store.acc 5596%num x=[::true].
Proof.
 have B:=IBF91Cone.band_value _ _ _ _ 87057%num 81807%num 87063%num
    (wt 81807%num 1 ltac:(vm_compute;reflexivity))
    (wt 87063%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m87057)).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5801)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (wt 186%num 1 ltac:(vm_compute;reflexivity)) in V.
 move=> Live Normal.
 change (is_zero (Store.acc 5843%num (C.current_values (view_state v)))=true) in Normal.
 rewrite Normal in V.
 change (Store.acc 5801%num (C.current_values (view_state v))=C.fit (Fuint 1)
   (zext 0 (Store.acc 186%num (C.current_values (view_state v))))) in V.
 rewrite zext0 (path_value snap _ _ _ _ p186) fitted_twice in V.
 have [Ty [word [_ Save]]]:=S.nodes snap _ _ (find_member _ m5596).
 have T:=CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.typed snap 5596%num (Fuint 1)
   ltac:(unfold CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.targets;do 5 right;left;reflexivity).
 rewrite -Ty T in Save.
 have [b Bit]:=ActualEdgeSnapshot.fit_bit word. rewrite Bit in Save.
 rewrite /valid /lane_store (path_value snap _ _ _ _ p81613) (proj2 B) (path_value snap _ _ _ _ p81807)
   V fitted_twice Save in Live.
 rewrite /lane_store Save. by destruct b.
Qed.
End Edge.
Print Assumptions normal.
End CSRPortIFUTagResponse.
