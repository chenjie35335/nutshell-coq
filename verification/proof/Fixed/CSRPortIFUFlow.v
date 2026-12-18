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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFURouteTypes CSRPortIFURequest CSRPortIFUValidBeat CSRPortIFUControl CSRPortPCIBFCommands CSRPortIFUDirect.
Module CSRPortIFUFlow.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m5757:check_node dictionary lo_module_0_stmt_96676.
Proof. vm_compute;reflexivity. Qed.
Lemma m5849:check_node dictionary lo_module_0_stmt_96675.
Proof. vm_compute;reflexivity. Qed.
Lemma m5848:check_node dictionary lo_module_0_stmt_96665.
Proof. vm_compute;reflexivity. Qed.
Lemma m5797:check_node dictionary lo_module_0_stmt_96677.
Proof. vm_compute;reflexivity. Qed.
Lemma m5846:check_node dictionary lo_module_0_stmt_96666.
Proof. vm_compute;reflexivity. Qed.
Lemma m6636:check_node dictionary lo_module_0_stmt_95966.
Proof. vm_compute;reflexivity. Qed.
Lemma m6635:check_node dictionary lo_module_0_stmt_95967.
Proof. vm_compute;reflexivity. Qed.
Lemma m6018:check_node dictionary lo_module_0_stmt_95968.
Proof. vm_compute;reflexivity. Qed.
Lemma m5630:check_node dictionary lo_module_0_stmt_96956.
Proof. vm_compute;reflexivity. Qed.
Lemma m5860:check_node dictionary lo_module_0_stmt_96650.
Proof. vm_compute;reflexivity. Qed.
Lemma p5758:chain S.table S.base regs 1 5758%num 5757%num [::96772].
Proof. vm_compute;reflexivity. Qed.
Lemma p5865:chain S.table S.base regs 1 5865%num 6018%num [::96478].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUValidBeat.CSRPortIFUValidBeat CSRPortIFUControl.CSRPortIFUControl.
Definition hazard z:=~~is_zero (Store.acc 5847%num z).
Definition vm z:=is_zero (Store.acc 5851%num z).
Definition take z:=~~is_zero (Store.acc 5630%num z).
Definition released z:=~~is_zero (Store.acc 5865%num z).
Definition ready z:=lsb (Store.acc 187%num z).
Definition proposal z:=lsb (Store.acc 5859%num z).
Definition launch z:=lsb (Store.acc 204%num z).
Definition load z:=~~is_zero (Store.acc 5860%num z).
Lemma word z:C.fit (Fuint 1) z=[::lsb z].
Proof. exact (IBF91Cone.fit_one z). Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFURouteTypes.CSRPortIFURouteTypes.widths snap).
Lemma bound:Store.acc 162%num x=[::false].
Proof.
 have [z [Eval Value]]:=S.connections snap _ _ (connection_pending _ _
   CSRPortIFUDirect.CSRPortIFUDirect.p161 CSRPortIFUDirect.CSRPortIFUDirect.clear161).
 change (Some [::false]=Some z) in Eval. inversion Eval;subst z.
 by rewrite /lane_store (path_value snap _ _ _ _ CSRPortIFUDirect.CSRPortIFUDirect.p162) Value
   (CSRPortIFUReadyTypes.CSRPortIFUReadyTypes.widths snap 161%num 1 ltac:(vm_compute;reflexivity)).
Qed.
Lemma relay_ready: Store.acc 5758%num x=[:: ~~hazard x && (if vm x then ready x else true)].
Proof.
 have B5849:=IBF91Cone.band_value _ _ _ _ 5849%num 162%num 190%num
    (wt 162%num 1 ltac:(vm_compute;reflexivity))
    (wt 190%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5849)).
 have [_ V5757]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5757)) Logic.eq_refl.
 have L5757:=wt 5849%num 1 ltac:(vm_compute;reflexivity).
 have R5757:=wt 5848%num 1 ltac:(vm_compute;reflexivity).
 rewrite (CSRPortIFURequest.CSRPortIFURequest.switch _ _ _ _ _ L5757 R5757) in V5757.
 cbn [L.type_of_fexpr] in V5757. rewrite L5757 R5757 maxnn word in V5757.
 have [_ V5848]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5848)) Logic.eq_refl.
 rewrite (const_mux _ _ _ _ _ (wt 188%num 1 ltac:(vm_compute;reflexivity))) in V5848.
 cbn [L.type_of_fexpr] in V5848. rewrite (wt 188%num 1 ltac:(vm_compute;reflexivity)) maxnn IBF91Cone.fit_one in V5848.
 have Low:=bound. unfold lane_store in Low.
 rewrite /hazard /vm /ready /lane_store (path_value snap _ _ _ _ p5758) V5757 (proj2 B5849) Low V5848
   (path_value snap _ _ _ _ CSRPortIFUControl.CSRPortIFUControl.p188) !word.
 by case:(is_zero (Store.acc 5847%num _));case:(is_zero (Store.acc 5851%num _)).
Qed.
Lemma accepted:take x = (ready x && (~~hazard x && (if vm x then proposal x else launch x))).
Proof.
 have B5630:=IBF91Cone.band_value _ _ _ _ 5630%num 187%num 156%num
    (wt 187%num 1 ltac:(vm_compute;reflexivity))
    (wt 156%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5630)).
 have [_ V5846]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5846)) Logic.eq_refl.
 have L5846:=wt 204%num 1 ltac:(vm_compute;reflexivity).
 have R5846:=wt 5859%num 1 ltac:(vm_compute;reflexivity).
 rewrite (CSRPortIFURequest.CSRPortIFURequest.switch _ _ _ _ _ L5846 R5846) in V5846.
 cbn [L.type_of_fexpr] in V5846. rewrite L5846 R5846 maxnn word in V5846.
 have [_ V5797]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5797)) Logic.eq_refl.
 rewrite (const_mux _ _ _ _ _ (wt 5846%num 1 ltac:(vm_compute;reflexivity))) in V5797.
 cbn [L.type_of_fexpr] in V5797. rewrite (wt 5846%num 1 ltac:(vm_compute;reflexivity)) maxnn IBF91Cone.fit_one in V5797.
 rewrite /take /ready /hazard /vm /proposal /launch /lane_store
  (proj2 B5630) (path_value snap _ _ _ _ CSRPortIFURequest.CSRPortIFURequest.p156) V5797 V5846 word.
 case:(is_zero (Store.acc 5847%num _));case:(is_zero (Store.acc 5851%num _));
 case:(lsb (Store.acc 187%num _));try reflexivity;
 try by case:(lsb (Store.acc 204%num _)).
 by case:(lsb (Store.acc 5859%num _)).
Qed.
Lemma loading: load x=(launch x && lsb (Store.acc 5858%num x)).
Proof.
 have B5860:=IBF91Cone.band_value _ _ _ _ 5860%num 204%num 5858%num
    (wt 204%num 1 ltac:(vm_compute;reflexivity))
    (wt 5858%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5860)).
 rewrite /load /launch /lane_store (proj2 B5860). by case:(_ && _).
Qed.
Lemma returns:
 Store.acc 5783%num x=[::false] ->Store.acc 5782%num x=[::false] ->
 released x=(~~hazard x && (if vm x then ready x else true) && proposal x).
Proof.
 move=> A B. unfold lane_store in A,B.
 have B6636:=IBF91Cone.band_value _ _ _ _ 6636%num 5758%num 5859%num
    (wt 5758%num 1 ltac:(vm_compute;reflexivity))
    (wt 5859%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m6636)).
 have [T0 Q0]:=CSRPortPCIBFCommands.CSRPortPCIBFCommands.either snap 6635%num 5783%num 5782%num _ _ m6635
    (wt 5783%num 1 ltac:(vm_compute;reflexivity)) (wt 5782%num 1 ltac:(vm_compute;reflexivity)) A B.
 have [_ Q]:=CSRPortPCIBFCommands.CSRPortPCIBFCommands.either snap 6018%num 6636%num 6635%num _ _ m6018
   (proj1 B6636) T0 (proj2 B6636) Q0.
 have H:=relay_ready. unfold lane_store in H.
 rewrite /released /proposal /lane_store (path_value snap _ _ _ _ p5865) Q H word.
 cbn [lsb head]. rewrite orbF. by case:(_ && _ && _).
Qed.
End Edge.
Print Assumptions accepted.
Print Assumptions returns.
End CSRPortIFUFlow.
