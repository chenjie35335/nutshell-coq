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
From NutFixed Require Import CSRPortPCQueuePorts CSRPortPCFIFO.
Module CSRPortPCIBFPorts.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCQueuePorts.CSRPortPCQueuePorts.
Lemma m81702:check_node dictionary lo_module_0_stmt_14944.
Proof. vm_compute;reflexivity. Qed.
Lemma m86802:check_node dictionary lo_module_0_stmt_9828.
Proof. vm_compute;reflexivity. Qed.
Lemma m86813:check_node dictionary lo_module_0_stmt_9829.
Proof. vm_compute;reflexivity. Qed.
Lemma m86831:check_node dictionary lo_module_0_stmt_9851.
Proof. vm_compute;reflexivity. Qed.
Lemma m86846:check_node dictionary lo_module_0_stmt_9855.
Proof. vm_compute;reflexivity. Qed.
Lemma m86854:check_node dictionary lo_module_0_stmt_9856.
Proof. vm_compute;reflexivity. Qed.
Lemma m86901:check_node dictionary lo_module_0_stmt_9852.
Proof. vm_compute;reflexivity. Qed.
Lemma m86900:check_node dictionary lo_module_0_stmt_9853.
Proof. vm_compute;reflexivity. Qed.
Lemma m86898:check_node dictionary lo_module_0_stmt_9854.
Proof. vm_compute;reflexivity. Qed.
Lemma m86899:check_node dictionary lo_module_0_stmt_9857.
Proof. vm_compute;reflexivity. Qed.
Lemma m86897:check_node dictionary lo_module_0_stmt_9858.
Proof. vm_compute;reflexivity. Qed.
Lemma m86896:check_node dictionary lo_module_0_stmt_9859.
Proof. vm_compute;reflexivity. Qed.
Lemma m86895:check_node dictionary lo_module_0_stmt_9860.
Proof. vm_compute;reflexivity. Qed.
Lemma m86894:check_node dictionary lo_module_0_stmt_9861.
Proof. vm_compute;reflexivity. Qed.
Lemma m86767:check_node dictionary lo_module_0_stmt_9862.
Proof. vm_compute;reflexivity. Qed.
Lemma m86915:check_node dictionary lo_module_0_stmt_9832.
Proof. vm_compute;reflexivity. Qed.
Lemma m86913:check_node dictionary lo_module_0_stmt_9833.
Proof. vm_compute;reflexivity. Qed.
Lemma m86914:check_node dictionary lo_module_0_stmt_9834.
Proof. vm_compute;reflexivity. Qed.
Lemma m86912:check_node dictionary lo_module_0_stmt_9835.
Proof. vm_compute;reflexivity. Qed.
Lemma m86911:check_node dictionary lo_module_0_stmt_9836.
Proof. vm_compute;reflexivity. Qed.
Lemma m86825:check_node dictionary lo_module_0_stmt_9837.
Proof. vm_compute;reflexivity. Qed.
Lemma m86884:check_node dictionary lo_module_0_stmt_9875.
Proof. vm_compute;reflexivity. Qed.
Lemma m86882:check_node dictionary lo_module_0_stmt_9876.
Proof. vm_compute;reflexivity. Qed.
Lemma m86883:check_node dictionary lo_module_0_stmt_9877.
Proof. vm_compute;reflexivity. Qed.
Lemma m86881:check_node dictionary lo_module_0_stmt_9878.
Proof. vm_compute;reflexivity. Qed.
Lemma m86880:check_node dictionary lo_module_0_stmt_9879.
Proof. vm_compute;reflexivity. Qed.
Lemma m86840:check_node dictionary lo_module_0_stmt_9880.
Proof. vm_compute;reflexivity. Qed.
Lemma m86857:check_node dictionary lo_module_0_stmt_9904.
Proof. vm_compute;reflexivity. Qed.
Lemma m86852:check_node dictionary lo_module_0_stmt_9905.
Proof. vm_compute;reflexivity. Qed.
Lemma m86851:check_node dictionary lo_module_0_stmt_9911.
Proof. vm_compute;reflexivity. Qed.
Lemma m86839:check_node dictionary lo_module_0_stmt_9915.
Proof. vm_compute;reflexivity. Qed.
Lemma m86824:check_node dictionary lo_module_0_stmt_9922.
Proof. vm_compute;reflexivity. Qed.
Lemma m86808:check_node dictionary lo_module_0_stmt_9931.
Proof. vm_compute;reflexivity. Qed.
Lemma m86799:check_node dictionary lo_module_0_stmt_9940.
Proof. vm_compute;reflexivity. Qed.
Lemma m86766:check_node dictionary lo_module_0_stmt_9949.
Proof. vm_compute;reflexivity. Qed.
Lemma t81703:check_wire S.table S.base 81703%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t86762:check_wire S.table S.base 86762%num 2.
Proof. vm_compute;reflexivity. Qed.
Lemma t81781:check_wire S.table S.base 81781%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma t81779:check_wire S.table S.base 81779%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma t86756:check_wire S.table S.base 86756%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma t86754:check_wire S.table S.base 86754%num 39.
Proof. vm_compute;reflexivity. Qed.

Lemma p81703:chain S.table S.base regs 1 81703%num 81702%num [::15890].
Proof. vm_compute;reflexivity. Qed.
Lemma p81814:chain S.table S.base regs 4 81814%num 87053%num [::9593].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base.
Lemma trim n x:size x=n -> low n x=x.
Proof. move=> <-. exact (low_size x). Qed.
Definition put x:=C.fit (Fuint 39) x.
Definition field te s n b:=TE.vtyp n te=Fuint 39 /\ Store.acc n s=put b.
Definition opt s i (yes no:bits) := if is_zero (Store.acc i s) then no else yes.
Definition extra s := (extract 2 0 (Store.acc 86760%num s) ++ extract 38 3 (Store.acc 81781%num s)).
Definition location s:=opt s 86813%num (Store.acc 81781%num s)
 (opt s 86831%num (extra s) (opt s 86846%num (Store.acc 86756%num s)
 (opt s 86854%num (Store.acc 86756%num s) (zeros 39)))).
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma enabled_pc:clear s=false -> Store.acc 86802%num s=[::true].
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
Lemma valid x y z a:clear s=false ->
 hit x (@Evalidif VarOrder.T (ref 86802%num) (ref y)) -> hit z (ref x) ->
 field te s y a -> field te s z a.
Proof.
 move=> Clean X Z [Ty V].
 have [TX [u [E Val]]]:=S.nodes snap x (@Evalidif VarOrder.T (ref 86802%num) (ref y)) (find_member _ X).
 unfold ref in E,Val,TX. cbn [F.formal_value F.formal_value_at] in E. rewrite (enabled_pc Clean) in E.
 inversion E;subst u. cbn [L.type_of_fexpr] in Val,TX.
 have [TZ W]:=read snap _ _ Z Logic.eq_refl. unfold ref in W,TZ. rewrite value_ref in W.
 cbn [L.type_of_fexpr] in TZ,W. rewrite TX Ty in TZ,W. split;first exact TZ.
 by rewrite W Val Ty V /put !fitted_twice.
Qed.
Lemma select x c y z a b:
 hit x (gate (ref c) (ref y) (ref z)) ->
 field te s y a ->field te s z b ->field te s x (opt s c a b).
Proof.
 move=> X [Y A] [Z B].
 have [T V]:=read snap _ _ X Logic.eq_refl. unfold gate,ref in T,V.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in T,V.
 rewrite Y Z in T V. split;first exact T.
 change (Store.acc x s=put (if ~~is_zero (Store.acc c s) then zext 0 (Store.acc y s) else zext 0 (Store.acc z s))) in V. rewrite !zext0 in V.
 rewrite V A B /put /opt. by case:(is_zero (Store.acc c s));rewrite ?fitted_twice.
Qed.
Lemma select_wire x c y z b:
 hit x (gate (ref c) (ref y) (ref z)) ->
 TE.vtyp y te=Fuint 39 ->field te s z b ->field te s x (opt s c (Store.acc y s) b).
Proof.
 move=> X Y [Z B].
 have [T V]:=read snap _ _ X Logic.eq_refl. unfold gate,ref in T,V.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in T,V.
 rewrite Y Z in T V. split;first exact T.
 change (Store.acc x s=put (if ~~is_zero (Store.acc c s) then zext 0 (Store.acc y s) else zext 0 (Store.acc z s))) in V. rewrite !zext0 in V.
 rewrite V B /put /opt. by case:(is_zero (Store.acc c s));rewrite ?fitted_twice.
Qed.
Lemma zero_arm x y:
 hit x (gate (ref 86854%num) (ref y) (num 39 (zeros 39))) ->
 TE.vtyp y te=Fuint 39 ->field te s x (opt s 86854%num (Store.acc y s) (zeros 39)).
Proof.
 move=> X Y. have [T V]:=read snap _ _ X Logic.eq_refl. unfold gate,ref,num in T,V.
 rewrite value_mux value_ref value_literal in V. cbn [L.type_of_fexpr] in T,V.
 rewrite Y in T V. split;first exact T.
 change (Store.acc x s=put (if ~~is_zero (Store.acc 86854%num s) then zext 0 (Store.acc y s) else zext 0 (zeros 39))) in V. rewrite !zext0 in V.
 rewrite V /put /opt. by case:(is_zero (Store.acc 86854%num s)).
Qed.
Theorem current:clear s=false -> field te s 86767%num (location s).
Proof.
 move=> Clear.
 have H:=RFJointBits.raw snap 86901%num 81781%num 38 3 m86901.
 have L0:=RFJointBits.raw snap 86900%num 86760%num 2 0 m86900.
 have [T [V W]]:=RFJointBits.cat2 snap 86898%num 86901%num 86900%num _ _ _ _ m86898 H L0.
 have Extra:field te s 86898%num (extra s).
 { split;first exact T. rewrite V /put /extra fit_uint_low. symmetry;apply trim;exact W. }
 have Reg:=wire snap _ _ t86756.
 have A:=zero_arm 86899%num 86756%num m86899 Reg.
 have B:=select_wire 86897%num 86846%num 86756%num 86899%num _ m86897 Reg A.
 have D:=select 86896%num 86831%num 86898%num 86897%num _ _ m86896 Extra B.
 have Z:=select_wire 86895%num 86813%num 81781%num 86896%num _ m86895 (wire snap _ _ t81781) D.
 exact (valid 86894%num 86895%num 86767%num _ Clear m86894 m86767 Z).
Qed.
End Edge.
Print Assumptions current.
End CSRPortPCIBFPorts.
