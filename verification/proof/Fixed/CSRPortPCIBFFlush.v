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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCIBFMuxState CSRPortPCIBFRegister.
Module CSRPortPCIBFFlush.
Import ActualFlatEdgeView ActualRegisterLane CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFMuxState.CSRPortPCIBFMuxState.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCChoice.CSRPortPCChoice CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma disabled_pc:clear s=true -> Store.acc 86802%num s=[::false].
Proof.
 have [_ [E _]]:=RFJointBits.raw snap 81702%num 81814%num 1 1 m81702.
 have [_ R0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointFlushLine.m87053)) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal in R0. cbn [LoFirrtl.type_of_fexpr] in R0.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86802)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in A.
 cbn [L.type_of_fexpr] in A. rewrite (wire snap _ _ t81703) in A.
 rewrite A (path_value snap _ _ _ _ p81703) E (path_value snap _ _ _ _ p81814) R0 /clear
   (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
   -(path_value snap _ _ _ _ RFJointFlushLine.p81799).
 by case:(is_zero (Store.acc 81799%num s)).
Qed.
Theorem unconditional: clear s=true ->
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
Lemma cancel:clear s=true -> C.fit (Fuint 2) (Store.acc 86761%num s)=zeros 2.
Proof.
 move=> Flush. rewrite (unconditional Flush) /rhs86761 /pick (disabled_pc Flush).
 reflexivity.
Qed.
End Edge.
Theorem idle {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1):
 Store.acc 2%num (lane_store v)=[::cold (lane_store v)] ->
 cold (lane_store v)=true \/ clear (lane_store v)=true ->
 Store.acc 86762%num (lane_store w)=zeros 2.
Proof.
 move=> Reset.
 rewrite (proj1 (CSRPortPCIBFRegister.CSRPortPCIBFRegister.observed v w Reset)).
 case=> A;first by rewrite A.
 case:(cold _);first reflexivity. exact (cancel (ActualEdgeSnapshot.snap v) A).
Qed.
Print Assumptions idle.
End CSRPortPCIBFFlush.
