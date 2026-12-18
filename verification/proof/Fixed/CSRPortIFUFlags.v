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
From NutFixed Require Import CSRPortIFUFlagTypes.
Module CSRPortIFUFlags.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m79235:check_node dictionary lo_module_0_stmt_19985.
Proof. vm_compute;reflexivity. Qed.
Lemma m79019:check_node dictionary lo_module_0_stmt_19983.
Proof. vm_compute;reflexivity. Qed.
Lemma m78529:check_node dictionary lo_module_0_stmt_19968.
Proof. vm_compute;reflexivity. Qed.
Lemma m79255:check_node dictionary lo_module_0_stmt_19966.
Proof. vm_compute;reflexivity. Qed.
Lemma m79257:check_node dictionary lo_module_0_stmt_19963.
Proof. vm_compute;reflexivity. Qed.
Lemma m78351:check_node dictionary lo_module_0_stmt_20336.
Proof. vm_compute;reflexivity. Qed.
Lemma m78033:check_node dictionary lo_module_0_stmt_20857.
Proof. vm_compute;reflexivity. Qed.
Lemma m78131:check_node dictionary lo_module_0_stmt_20859.
Proof. vm_compute;reflexivity. Qed.
Lemma m78233:check_node dictionary lo_module_0_stmt_20861.
Proof. vm_compute;reflexivity. Qed.
Lemma m78332:check_node dictionary lo_module_0_stmt_20385.
Proof. vm_compute;reflexivity. Qed.
Lemma m78334:check_node dictionary lo_module_0_stmt_20380.
Proof. vm_compute;reflexivity. Qed.
Lemma m78335:check_node dictionary lo_module_0_stmt_20375.
Proof. vm_compute;reflexivity. Qed.
Lemma m78895:check_node dictionary lo_module_0_stmt_20383.
Proof. vm_compute;reflexivity. Qed.
Lemma m78900:check_node dictionary lo_module_0_stmt_20378.
Proof. vm_compute;reflexivity. Qed.
Lemma m78904:check_node dictionary lo_module_0_stmt_20373.
Proof. vm_compute;reflexivity. Qed.
Lemma m78459:check_node dictionary lo_module_0_stmt_20843.
Proof. vm_compute;reflexivity. Qed.
Lemma m77999:check_node dictionary lo_module_0_stmt_20853.
Proof. vm_compute;reflexivity. Qed.
Lemma m5845:check_node dictionary lo_module_0_stmt_96643.
Proof. vm_compute;reflexivity. Qed.
Lemma m78460:check_node dictionary lo_module_0_stmt_20842.
Proof. vm_compute;reflexivity. Qed.
Lemma m78896:check_node dictionary lo_module_0_stmt_20382.
Proof. vm_compute;reflexivity. Qed.
Lemma m78901:check_node dictionary lo_module_0_stmt_20377.
Proof. vm_compute;reflexivity. Qed.
Lemma m78905:check_node dictionary lo_module_0_stmt_20372.
Proof. vm_compute;reflexivity. Qed.
Lemma m78938:check_node dictionary lo_module_0_stmt_20335.
Proof. vm_compute;reflexivity. Qed.
Lemma m79240:check_node dictionary lo_module_0_stmt_19984.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Definition hit x n:=lsb (Store.acc n x).
Lemma used z:lsb z=true -> is_zero z=false.
Proof. by case:z=>[|[] bs]. Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths snap).
Lemma g79235:Store.acc 79235%num x=[::hit x 79019%num && hit x 79240%num].
Proof.
 have B79235:=IBF91Cone.band_value _ _ _ _ 79235%num 79019%num 79240%num
    (wt 79019%num 1 ltac:(vm_compute;reflexivity))
    (wt 79240%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m79235)).
 exact (proj2 B79235).
Qed.
Lemma g79019:Store.acc 79019%num x=[::hit x 78529%num && hit x 79241%num].
Proof.
 have B79019:=IBF91Cone.band_value _ _ _ _ 79019%num 78529%num 79241%num
    (wt 78529%num 1 ltac:(vm_compute;reflexivity))
    (wt 79241%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m79019)).
 exact (proj2 B79019).
Qed.
Lemma g78529:Store.acc 78529%num x=[::hit x 79255%num && hit x 79254%num].
Proof.
 have B78529:=IBF91Cone.band_value _ _ _ _ 78529%num 79255%num 79254%num
    (wt 79255%num 1 ltac:(vm_compute;reflexivity))
    (wt 79254%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78529)).
 exact (proj2 B78529).
Qed.
Lemma g79255:Store.acc 79255%num x=[::hit x 79257%num && hit x 79256%num].
Proof.
 have B79255:=IBF91Cone.band_value _ _ _ _ 79255%num 79257%num 79256%num
    (wt 79257%num 1 ltac:(vm_compute;reflexivity))
    (wt 79256%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m79255)).
 exact (proj2 B79255).
Qed.
Lemma g79257:Store.acc 79257%num x=[::hit x 76041%num && hit x 79260%num].
Proof.
 have B79257:=IBF91Cone.band_value _ _ _ _ 79257%num 76041%num 79260%num
    (wt 76041%num 1 ltac:(vm_compute;reflexivity))
    (wt 79260%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m79257)).
 exact (proj2 B79257).
Qed.
Lemma g78351:Store.acc 78351%num x=[::hit x 78938%num && hit x 78529%num].
Proof.
 have B78351:=IBF91Cone.band_value _ _ _ _ 78351%num 78938%num 78529%num
    (wt 78938%num 1 ltac:(vm_compute;reflexivity))
    (wt 78529%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78351)).
 exact (proj2 B78351).
Qed.
Lemma g78033:Store.acc 78033%num x=[::hit x 76041%num && hit x 78332%num].
Proof.
 have B78033:=IBF91Cone.band_value _ _ _ _ 78033%num 76041%num 78332%num
    (wt 76041%num 1 ltac:(vm_compute;reflexivity))
    (wt 78332%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78033)).
 exact (proj2 B78033).
Qed.
Lemma g78131:Store.acc 78131%num x=[::hit x 76041%num && hit x 78334%num].
Proof.
 have B78131:=IBF91Cone.band_value _ _ _ _ 78131%num 76041%num 78334%num
    (wt 76041%num 1 ltac:(vm_compute;reflexivity))
    (wt 78334%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78131)).
 exact (proj2 B78131).
Qed.
Lemma g78233:Store.acc 78233%num x=[::hit x 76041%num && hit x 78335%num].
Proof.
 have B78233:=IBF91Cone.band_value _ _ _ _ 78233%num 76041%num 78335%num
    (wt 76041%num 1 ltac:(vm_compute;reflexivity))
    (wt 78335%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78233)).
 exact (proj2 B78233).
Qed.
Lemma g78332:Store.acc 78332%num x=[::hit x 78895%num && hit x 78894%num].
Proof.
 have B78332:=IBF91Cone.band_value _ _ _ _ 78332%num 78895%num 78894%num
    (wt 78895%num 1 ltac:(vm_compute;reflexivity))
    (wt 78894%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78332)).
 exact (proj2 B78332).
Qed.
Lemma g78334:Store.acc 78334%num x=[::hit x 78900%num && hit x 78899%num].
Proof.
 have B78334:=IBF91Cone.band_value _ _ _ _ 78334%num 78900%num 78899%num
    (wt 78900%num 1 ltac:(vm_compute;reflexivity))
    (wt 78899%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78334)).
 exact (proj2 B78334).
Qed.
Lemma g78335:Store.acc 78335%num x=[::hit x 78904%num && hit x 78903%num].
Proof.
 have B78335:=IBF91Cone.band_value _ _ _ _ 78335%num 78904%num 78903%num
    (wt 78904%num 1 ltac:(vm_compute;reflexivity))
    (wt 78903%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78335)).
 exact (proj2 B78335).
Qed.
Lemma g78895:Store.acc 78895%num x=[::hit x 78897%num && hit x 78896%num].
Proof.
 have B78895:=IBF91Cone.band_value _ _ _ _ 78895%num 78897%num 78896%num
    (wt 78897%num 1 ltac:(vm_compute;reflexivity))
    (wt 78896%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78895)).
 exact (proj2 B78895).
Qed.
Lemma g78900:Store.acc 78900%num x=[::hit x 78902%num && hit x 78901%num].
Proof.
 have B78900:=IBF91Cone.band_value _ _ _ _ 78900%num 78902%num 78901%num
    (wt 78902%num 1 ltac:(vm_compute;reflexivity))
    (wt 78901%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78900)).
 exact (proj2 B78900).
Qed.
Lemma g78904:Store.acc 78904%num x=[::hit x 78906%num && hit x 78905%num].
Proof.
 have B78904:=IBF91Cone.band_value _ _ _ _ 78904%num 78906%num 78905%num
    (wt 78906%num 1 ltac:(vm_compute;reflexivity))
    (wt 78905%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78904)).
 exact (proj2 B78904).
Qed.
Lemma g78459:Store.acc 78459%num x=[::hit x 76041%num && hit x 78460%num].
Proof.
 have B78459:=IBF91Cone.band_value _ _ _ _ 78459%num 76041%num 78460%num
    (wt 76041%num 1 ltac:(vm_compute;reflexivity))
    (wt 78460%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78459)).
 exact (proj2 B78459).
Qed.
Lemma g77999:Store.acc 77999%num x=[::hit x 78453%num && hit x 78452%num].
Proof.
 have B77999:=IBF91Cone.band_value _ _ _ _ 77999%num 78453%num 78452%num
    (wt 78453%num 1 ltac:(vm_compute;reflexivity))
    (wt 78452%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m77999)).
 exact (proj2 B77999).
Qed.
Lemma g5845:Store.acc 5845%num x=[::hit x 5867%num && hit x 5866%num].
Proof.
 have B5845:=IBF91Cone.band_value _ _ _ _ 5845%num 5867%num 5866%num
    (wt 5867%num 1 ltac:(vm_compute;reflexivity))
    (wt 5866%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5845)).
 exact (proj2 B5845).
Qed.
Lemma e79240:Store.acc 79240%num x=Store.acc 78938%num x.
Proof.
 have [_ V79240]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m79240)) Logic.eq_refl.
 have [_ V78938]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78938)) Logic.eq_refl.
 exact (Logic.eq_trans V79240 (Logic.eq_sym V78938)).
Qed.
Lemma e78896:Store.acc 78896%num x=Store.acc 78460%num x.
Proof.
 have [_ V78896]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78896)) Logic.eq_refl.
 have [_ V78460]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78460)) Logic.eq_refl.
 exact (Logic.eq_trans V78896 (Logic.eq_sym V78460)).
Qed.
Lemma e78901:Store.acc 78901%num x=Store.acc 78460%num x.
Proof.
 have [_ V78901]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78901)) Logic.eq_refl.
 have [_ V78460]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78460)) Logic.eq_refl.
 exact (Logic.eq_trans V78901 (Logic.eq_sym V78460)).
Qed.
Lemma e78905:Store.acc 78905%num x=Store.acc 78460%num x.
Proof.
 have [_ V78905]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78905)) Logic.eq_refl.
 have [_ V78460]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78460)) Logic.eq_refl.
 exact (Logic.eq_trans V78905 (Logic.eq_sym V78460)).
Qed.
End Edge.
Print Assumptions e79240.
End CSRPortIFUFlags.
