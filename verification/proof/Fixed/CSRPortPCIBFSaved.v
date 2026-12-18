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
From NutFixed Require Import CSRPortPCChoice CSRPortPCIBFPorts CSRPortPCFIFO.
Module CSRPortPCIBFSaved.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCChoice.CSRPortPCChoice CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Lemma m86890:check_node dictionary lo_module_0_stmt_9863.
Proof. vm_compute;reflexivity. Qed.
Lemma m86819:check_node dictionary lo_module_0_stmt_9869.
Proof. vm_compute;reflexivity. Qed.
Lemma m86862:check_node dictionary lo_module_0_stmt_9894.
Proof. vm_compute;reflexivity. Qed.
Lemma m86834:check_node dictionary lo_module_0_stmt_9900.
Proof. vm_compute;reflexivity. Qed.
Lemma m86818:check_node dictionary lo_module_0_stmt_9925.
Proof. vm_compute;reflexivity. Qed.
Lemma m86805:check_node dictionary lo_module_0_stmt_9934.
Proof. vm_compute;reflexivity. Qed.
Lemma m86755:check_node dictionary lo_module_0_stmt_9943.
Proof. vm_compute;reflexivity. Qed.
Lemma m86812:check_node dictionary lo_module_0_stmt_9870.
Proof. vm_compute;reflexivity. Qed.
Lemma m86830:check_node dictionary lo_module_0_stmt_9901.
Proof. vm_compute;reflexivity. Qed.
Lemma m86811:check_node dictionary lo_module_0_stmt_9928.
Proof. vm_compute;reflexivity. Qed.
Lemma m86801:check_node dictionary lo_module_0_stmt_9937.
Proof. vm_compute;reflexivity. Qed.
Lemma m86753:check_node dictionary lo_module_0_stmt_9946.
Proof. vm_compute;reflexivity. Qed.
Definition rhs86755 s := (pick s 86802%num (pick s 86813%num (pick s 86887%num (Store.acc 86767%num s) (pick s 86892%num (Store.acc 86767%num s) (Store.acc 86756%num s))) (pick s 86831%num (pick s 86859%num (Store.acc 86767%num s) (pick s 86865%num (Store.acc 86767%num s) (Store.acc 86756%num s))) (Store.acc 86756%num s))) (Store.acc 86756%num s)).
Definition rhs86753 s := (pick s 86802%num (pick s 86813%num (pick s 86887%num (Store.acc 81779%num s) (Store.acc 86754%num s)) (pick s 86831%num (pick s 86859%num (Store.acc 81779%num s) (Store.acc 86754%num s)) (Store.acc 86754%num s))) (Store.acc 86754%num s)).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem observed: CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 C.fit (Fuint 39) (Store.acc 86755%num s)=C.fit (Fuint 39) (rhs86755 s) /\
 C.fit (Fuint 39) (Store.acc 86753%num s)=C.fit (Fuint 39) (rhs86753 s).
Proof.
 move=> Clean.
 have V86756:=input te s 86756%num 39 (wire snap _ _ t86756).
 have V86754:=input te s 86754%num 39 (wire snap _ _ t86754).
 have V81779:=input te s 81779%num 39 (wire snap _ _ t81779).
 have V86767:=input te s 86767%num 39 (proj1 (current snap Clean)).
 have V86890:=decide snap 86890%num 86892%num _ _ 39 _ _ m86890 V86767 V86756.
 have V86819:=decide snap 86819%num 86887%num _ _ 39 _ _ m86819 V86767 V86890.
 have V86862:=decide snap 86862%num 86865%num _ _ 39 _ _ m86862 V86767 V86756.
 have V86834:=decide snap 86834%num 86859%num _ _ 39 _ _ m86834 V86767 V86862.
 have V86818:=decide snap 86818%num 86831%num _ _ 39 _ _ m86818 V86834 V86756.
 have V86805:=decide snap 86805%num 86813%num _ _ 39 _ _ m86805 V86819 V86818.
 have V86755:=decide snap 86755%num 86802%num _ _ 39 _ _ m86755 V86805 V86756.
 have V86812:=decide snap 86812%num 86887%num _ _ 39 _ _ m86812 V81779 V86754.
 have V86830:=decide snap 86830%num 86859%num _ _ 39 _ _ m86830 V81779 V86754.
 have V86811:=decide snap 86811%num 86831%num _ _ 39 _ _ m86811 V86830 V86754.
 have V86801:=decide snap 86801%num 86813%num _ _ 39 _ _ m86801 V86812 V86811.
 have V86753:=decide snap 86753%num 86802%num _ _ 39 _ _ m86753 V86801 V86754.
 split.
 exact (CSRPortPCChoice.CSRPortPCChoice.extract _ _ _ _ _ V86755).
 exact (CSRPortPCChoice.CSRPortPCChoice.extract _ _ _ _ _ V86753).
Qed.
End Edge.
Print Assumptions observed.
End CSRPortPCIBFSaved.
