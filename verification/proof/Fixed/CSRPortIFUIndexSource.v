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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortPCIBFPorts CSRPortPCIBFForecast CSRPortIFUBranchAdvance CSRPortPCFIFO.
Module CSRPortIFUIndexSource.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m86995:check_node dictionary lo_module_0_stmt_9734.
Proof. vm_compute;reflexivity. Qed.
Lemma m86792:check_node dictionary lo_module_0_stmt_9735.
Proof. vm_compute;reflexivity. Qed.
Lemma m86795:check_node dictionary lo_module_0_stmt_9953.
Proof. vm_compute;reflexivity. Qed.
Lemma m86794:check_node dictionary lo_module_0_stmt_9954.
Proof. vm_compute;reflexivity. Qed.
Lemma m86800:check_node dictionary lo_module_0_stmt_9947.
Proof. vm_compute;reflexivity. Qed.
Lemma m86798:check_node dictionary lo_module_0_stmt_9948.
Proof. vm_compute;reflexivity. Qed.
Lemma m86797:check_node dictionary lo_module_0_stmt_9950.
Proof. vm_compute;reflexivity. Qed.
Lemma m86793:check_node dictionary lo_module_0_stmt_9955.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFForecast.CSRPortPCIBFForecast.
Definition short (s:Store.t):=extract 1 0 (Store.acc 86768%num s)!=[::true;true].
Definition hit (s:Store.t) n:=Store.acc 86766%num s==put (inc (Store.acc 86767%num s) n).
Definition expect (s:Store.t):=~~(if short s then hit s 2 else hit s 4).
Lemma equal39 (a b:bits) :size a= 39 -> size b= 39 ->
 C.fit (Fuint 1) (L.ebinop_op (Bcomp Beq) (Fuint 39) (Fuint 39) a b)=[::a == b].
Proof.
 move=> X Y.
 change (C.fit (Fuint 1) [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b]=[::a == b]).
 rewrite X Y maxnn subnn !zext0. by case:(a==b).
Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem fields : CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 (TE.vtyp 86792%num te=Fuint 1 /\ Store.acc 86792%num s=[::short s]) /\
 (TE.vtyp 86797%num te=Fuint 1 /\ Store.acc 86797%num s=[::hit s 4]) /\
 (TE.vtyp 86793%num te=Fuint 1 /\ Store.acc 86793%num s=[::hit s 2]).
Proof.
 move=> Clean.
 have [_ [E W]]:=RFJointBits.raw snap 86995%num 86768%num 1 0 m86995.
 have T:TE.vtyp 86995%num te=Fuint 2:=proj1 (RFJointBits.raw snap 86995%num 86768%num 1 0 m86995).
 have [K H]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86792)) Logic.eq_refl.
 split.
 { split;first exact K.
   rewrite value_binary value_ref value_literal in H. cbn [L.type_of_fexpr] in H.
   by rewrite /short H T E (CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.different _ W). }
 have PC:=proj1 (current snap Clean).
 have [Q R]:=predicted snap Clean.
 have Size:size (Store.acc 86766%num s)= 39 by rewrite R /put fit_uint_low size_low.
 split.
 - have [P V]:=add4 snap 86800%num 86767%num 86798%num m86800 m86798 PC.
   have [A B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86797)) Logic.eq_refl.
   split;first exact A.
   rewrite value_binary !value_ref in B. cbn [L.type_of_fexpr] in B.
   rewrite /hit B Q P V. apply equal39;first exact Size. by rewrite /put fit_uint_low size_low.
 - have [P V]:=add2 snap 86795%num 86767%num 86794%num m86795 m86794 PC.
   have [A B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86793)) Logic.eq_refl.
   split;first exact A.
   rewrite value_binary !value_ref in B. cbn [L.type_of_fexpr] in B.
   rewrite /hit B Q P V. apply equal39;first exact Size. by rewrite /put fit_uint_low size_low.
Qed.
End Run.
Print Assumptions fields.
End CSRPortIFUIndexSource.
