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
Module CSRPortPCIBFOffset.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCChoice.CSRPortPCChoice CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Lemma m87016:check_node dictionary lo_module_0_stmt_9713.
Proof. vm_compute;reflexivity. Qed.
Lemma m87017:check_node dictionary lo_module_0_stmt_9712.
Proof. vm_compute;reflexivity. Qed.
Lemma m86874:check_node dictionary lo_module_0_stmt_9715.
Proof. vm_compute;reflexivity. Qed.
Lemma m86906:check_node dictionary lo_module_0_stmt_9844.
Proof. vm_compute;reflexivity. Qed.
Lemma m86907:check_node dictionary lo_module_0_stmt_9843.
Proof. vm_compute;reflexivity. Qed.
Lemma m86903:check_node dictionary lo_module_0_stmt_9845.
Proof. vm_compute;reflexivity. Qed.
Lemma m86872:check_node dictionary lo_module_0_stmt_9887.
Proof. vm_compute;reflexivity. Qed.
Lemma m86873:check_node dictionary lo_module_0_stmt_9886.
Proof. vm_compute;reflexivity. Qed.
Lemma m86869:check_node dictionary lo_module_0_stmt_9888.
Proof. vm_compute;reflexivity. Qed.
Lemma m86845:check_node dictionary lo_module_0_stmt_9908.
Proof. vm_compute;reflexivity. Qed.
Lemma m86821:check_node dictionary lo_module_0_stmt_9847.
Proof. vm_compute;reflexivity. Qed.
Lemma m86836:check_node dictionary lo_module_0_stmt_9890.
Proof. vm_compute;reflexivity. Qed.
Lemma m86835:check_node dictionary lo_module_0_stmt_9919.
Proof. vm_compute;reflexivity. Qed.
Lemma m86820:check_node dictionary lo_module_0_stmt_9924.
Proof. vm_compute;reflexivity. Qed.
Lemma m86806:check_node dictionary lo_module_0_stmt_9933.
Proof. vm_compute;reflexivity. Qed.
Lemma m86759:check_node dictionary lo_module_0_stmt_9942.
Proof. vm_compute;reflexivity. Qed.

Lemma t86760:check_wire S.table S.base 86760%num 3.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Definition offset s:=pick s 87017%num (NBitsDef.extract 2 0 (Store.acc 81781%num s)) (Store.acc 86760%num s).
Definition advance s:=L.addB_ext (C.fit (Fuint 3) (offset s))
 (pick s 86792%num [::false;true;false] [::false;false;true]).
Definition updated s:=let r:=Store.acc 86760%num s in
 pick s 86802%num (pick s 86813%num (pick s 86904%num (advance s) r)
 (pick s 86831%num (pick s 86870%num (advance s) r)
 (pick s 86846%num (pick s 86856%num [::false;true;false] r) r))) r.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma effective:TE.vtyp 86874%num te=Fuint 3 /\
 Store.acc 86874%num s=C.fit (Fuint 3) (offset s).
Proof.
 have [H [E _]]:=RFJointBits.raw snap 87016%num 81781%num 2 0 m87016.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86874)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V,T.
 change (TE.vtyp 87016%num te=Fuint 3) in H.
 rewrite H (wire snap _ _ t86760) in V T. split;first exact T.
 change (Store.acc 86874%num s=C.fit (Fuint 3) (if ~~is_zero (Store.acc 87017%num s)
 then zext 0 (Store.acc 87016%num s) else zext 0 (Store.acc 86760%num s))) in V.
 rewrite V E /offset /pick !zext0. by case:(is_zero (Store.acc 87017%num s)).
Qed.
Lemma sum x y z:
 hit y (gate (ref 86792%num) (num 2 [::false;true]) (num 3 [::false;false;true])) ->
 hit x (bin Badd (ref 86874%num) (ref y)) ->
 hit z (@Eprim_unop VarOrder.T (Utail 1) (ref x)) ->
 data te s 3 (ref z) (advance s).
Proof.
 move=> Y X Z. have [B V]:=read snap _ _ Y Logic.eq_refl.
 unfold gate,ref,num in B,V. rewrite value_mux value_ref !value_literal in V.
 cbn [L.type_of_fexpr] in B,V. change (TE.vtyp y te=Fuint 3) in B.
 have Delta:Store.acc y s=pick s 86792%num [::false;true;false] [::false;false;true]
   by rewrite V /pick;case:(is_zero (Store.acc 86792%num s)).
 have [T0 W0]:=effective.
 have [TA Add]:=read snap _ _ X Logic.eq_refl.
 unfold bin,ref in Add,TA. rewrite LoExpressionFacts.value_binary !value_ref in Add.
 cbn [L.type_of_fexpr] in TA,Add. rewrite T0 B in TA Add.
 have [TT Tail]:=read snap _ _ Z Logic.eq_refl. unfold ref in TT,Tail.
 cbn [L.type_of_fexpr] in TT,Tail. rewrite TA in TT Tail.
 have Width:size (Store.acc x s)=4 by rewrite Add fit_uint_low size_low.
 change (Store.acc z s=C.fit (Fuint 3) (low (size (Store.acc x s)-1) (Store.acc x s))) in Tail.
 split;first exact TT. split;first reflexivity.
 unfold ref. rewrite value_ref Tail fitted_twice Width Add W0 Delta /advance !fit_uint_low !(low_low _ (leqnn 3)) (low_low _ (erefl true:3<=4)).
 reflexivity.
Qed.
Lemma resumed:data te s 3 (ref 86845%num) (pick s 86856%num [::false;true;false] (Store.acc 86760%num s)).
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86845)) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V. cbn [L.type_of_fexpr] in V,T.
 rewrite (wire snap _ _ t86760) in T V. split;first exact T. split;first reflexivity.
 unfold ref. rewrite value_ref V /pick.
 change (C.fit (Fuint 3) (C.fit (Fuint 3) (if ~~is_zero (Store.acc 86856%num s)
  then [::false;true;false] else zext 0 (Store.acc 86760%num s)))=C.fit (Fuint 3) (if is_zero (Store.acc 86856%num s) then Store.acc 86760%num s else [::false;true;false])).
 by rewrite fitted_twice zext0;case:(is_zero _).
Qed.
Theorem observed:C.fit (Fuint 3) (Store.acc 86759%num s)=C.fit (Fuint 3) (updated s).
Proof.
 have R0:=input te s 86760%num 3 (wire snap _ _ t86760).
 have X:=sum 86906%num 86907%num 86903%num m86907 m86906 m86903.
 have Y:=sum 86872%num 86873%num 86869%num m86873 m86872 m86869.
 have A:=decide snap 86821%num 86904%num _ _ 3 _ _ m86821 X R0.
 have B:=decide snap 86836%num 86870%num _ _ 3 _ _ m86836 Y R0.
 have D:=decide snap 86835%num 86846%num _ _ 3 _ _ m86835 resumed R0.
 have P:=decide snap 86820%num 86831%num _ _ 3 _ _ m86820 B D.
 have Q:=decide snap 86806%num 86813%num _ _ 3 _ _ m86806 A P.
 have W:=decide snap 86759%num 86802%num _ _ 3 _ _ m86759 Q R0.
 exact (CSRPortPCChoice.CSRPortPCChoice.extract _ _ _ _ _ W).
Qed.
End Edge.
Print Assumptions observed.
End CSRPortPCIBFOffset.
