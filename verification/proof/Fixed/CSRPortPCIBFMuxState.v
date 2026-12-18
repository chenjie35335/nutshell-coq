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
Module CSRPortPCIBFMuxState.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCChoice.CSRPortPCChoice CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Lemma m86905:check_node dictionary lo_module_0_stmt_9840.
Proof. vm_compute;reflexivity. Qed.
Lemma m86902:check_node dictionary lo_module_0_stmt_9846.
Proof. vm_compute;reflexivity. Qed.
Lemma m86891:check_node dictionary lo_module_0_stmt_9850.
Proof. vm_compute;reflexivity. Qed.
Lemma m86823:check_node dictionary lo_module_0_stmt_9868.
Proof. vm_compute;reflexivity. Qed.
Lemma m86871:check_node dictionary lo_module_0_stmt_9883.
Proof. vm_compute;reflexivity. Qed.
Lemma m86867:check_node dictionary lo_module_0_stmt_9889.
Proof. vm_compute;reflexivity. Qed.
Lemma m86863:check_node dictionary lo_module_0_stmt_9893.
Proof. vm_compute;reflexivity. Qed.
Lemma m86838:check_node dictionary lo_module_0_stmt_9899.
Proof. vm_compute;reflexivity. Qed.
Lemma m86848:check_node dictionary lo_module_0_stmt_9907.
Proof. vm_compute;reflexivity. Qed.
Lemma m86853:check_node dictionary lo_module_0_stmt_9910.
Proof. vm_compute;reflexivity. Qed.
Lemma m86847:check_node dictionary lo_module_0_stmt_9914.
Proof. vm_compute;reflexivity. Qed.
Lemma m86837:check_node dictionary lo_module_0_stmt_9918.
Proof. vm_compute;reflexivity. Qed.
Lemma m86822:check_node dictionary lo_module_0_stmt_9923.
Proof. vm_compute;reflexivity. Qed.
Lemma m86807:check_node dictionary lo_module_0_stmt_9932.
Proof. vm_compute;reflexivity. Qed.
Lemma m86761:check_node dictionary lo_module_0_stmt_9941.
Proof. vm_compute;reflexivity. Qed.
Definition rhs86761 s := (pick s 86802%num (pick s 86813%num (pick s 86887%num [:: true; true] (pick s 86892%num [:: false; true] (pick s 86904%num [:: true; false] (pick s 86909%num [:: false; false] (Store.acc 86762%num s))))) (pick s 86831%num (pick s 86859%num [:: true; true] (pick s 86865%num [:: false; true] (pick s 86870%num [:: true; false] (pick s 86877%num [:: false; false] (Store.acc 86762%num s))))) (pick s 86846%num (pick s 86856%num [:: true; false] (Store.acc 86762%num s)) (pick s 86854%num (pick s 86855%num [:: false; false] (Store.acc 86762%num s)) (Store.acc 86762%num s))))) [:: false; false]).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem observed: CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 C.fit (Fuint 2) (Store.acc 86761%num s)=C.fit (Fuint 2) (rhs86761 s).
Proof.
 move=> Clean.
 have V86762:=input te s 86762%num 2 (wire snap _ _ t86762).
 have V86905:=decide snap 86905%num 86909%num _ _ 2 _ _ m86905 (literal te s 2 [:: false; false] Logic.eq_refl) V86762.
 have V86902:=decide snap 86902%num 86904%num _ _ 2 _ _ m86902 (literal te s 2 [:: true; false] Logic.eq_refl) V86905.
 have V86891:=decide snap 86891%num 86892%num _ _ 2 _ _ m86891 (literal te s 2 [:: false; true] Logic.eq_refl) V86902.
 have V86823:=decide snap 86823%num 86887%num _ _ 2 _ _ m86823 (literal te s 2 [:: true; true] Logic.eq_refl) V86891.
 have V86871:=decide snap 86871%num 86877%num _ _ 2 _ _ m86871 (literal te s 2 [:: false; false] Logic.eq_refl) V86762.
 have V86867:=decide snap 86867%num 86870%num _ _ 2 _ _ m86867 (literal te s 2 [:: true; false] Logic.eq_refl) V86871.
 have V86863:=decide snap 86863%num 86865%num _ _ 2 _ _ m86863 (literal te s 2 [:: false; true] Logic.eq_refl) V86867.
 have V86838:=decide snap 86838%num 86859%num _ _ 2 _ _ m86838 (literal te s 2 [:: true; true] Logic.eq_refl) V86863.
 have V86848:=decide snap 86848%num 86856%num _ _ 2 _ _ m86848 (literal te s 2 [:: true; false] Logic.eq_refl) V86762.
 have V86853:=decide snap 86853%num 86855%num _ _ 2 _ _ m86853 (literal te s 2 [:: false; false] Logic.eq_refl) V86762.
 have V86847:=decide snap 86847%num 86854%num _ _ 2 _ _ m86847 V86853 V86762.
 have V86837:=decide snap 86837%num 86846%num _ _ 2 _ _ m86837 V86848 V86847.
 have V86822:=decide snap 86822%num 86831%num _ _ 2 _ _ m86822 V86838 V86837.
 have V86807:=decide snap 86807%num 86813%num _ _ 2 _ _ m86807 V86823 V86822.
 have V86761:=decide snap 86761%num 86802%num _ _ 2 _ _ m86761 V86807 (literal te s 2 [:: false; false] Logic.eq_refl).
 exact (CSRPortPCChoice.CSRPortPCChoice.extract _ _ _ _ _ V86761).
Qed.
End Edge.
Print Assumptions observed.
End CSRPortPCIBFMuxState.
