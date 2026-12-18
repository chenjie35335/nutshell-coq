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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUCacheMarkTypes CSRPortIFURouteTypes CSRPortIFUClean CSRPortIFUDirect CSRPortIFUTagResponse CSRPortPCIBFCommands.
Module CSRPortIFUCacheExit.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m87058:check_node dictionary lo_module_0_stmt_9513.
Proof. vm_compute;reflexivity. Qed.
Lemma m87081:check_node dictionary lo_module_0_stmt_9512.
Proof. vm_compute;reflexivity. Qed.
Lemma m87064:check_node dictionary lo_module_0_stmt_9537.
Proof. vm_compute;reflexivity. Qed.
Lemma m87063:check_node dictionary lo_module_0_stmt_9538.
Proof. vm_compute;reflexivity. Qed.
Import CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.
Lemma p185:chain S.table S.base regs 1 185%num 5596%num [::97002].
Proof. vm_compute;reflexivity. Qed.
Lemma p142:chain S.table S.base regs 1 142%num 87058%num [::102807;96739;102781;15708;9552].
Proof. vm_compute;reflexivity. Qed.
Lemma p81803:chain S.table S.base regs 1 81803%num 81802%num [::15832].
Proof. vm_compute;reflexivity. Qed.
Import CSRPortIFUTagResponse.CSRPortIFUTagResponse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUCacheMarkTypes.CSRPortIFUCacheMarkTypes.widths snap).
Lemma marker:Store.acc 87081%num x=[::clear x] /\ Store.acc 87063%num x=[::~~clear x].
Proof.
 have [_ [A _]]:=RFJointBits.raw snap 87081%num 81814%num 0 0 m87081.
 have [T [B _]]:=RFJointBits.raw snap 87064%num 81814%num 0 0 m87064.
 have [_ R0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointFlushLine.m87053)) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal in R0. cbn [LoFirrtl.type_of_fexpr] in R0.
 have [_ V87063]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87063)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V87063. cbn [L.type_of_fexpr] in V87063.
 rewrite /lane_store A V87063 T B (path_value snap _ _ _ _ p81814) R0 /clear
 (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
 -(path_value snap _ _ _ _ RFJointFlushLine.p81799).
 by case:(is_zero _);split.
Qed.
Lemma returns:Store.acc 142%num x=[::lsb (Store.acc 81802%num x) || clear x].
Proof.
 have M:=proj1 marker. unfold lane_store in M.
 have H:=path_value snap _ _ _ _ p81803. rewrite IBF91Cone.fit_one in H.
 have [_ Q]:=CSRPortPCIBFCommands.CSRPortPCIBFCommands.either snap 87058%num 81803%num 87081%num _ _ m87058
   (wt 81803%num 1 ltac:(vm_compute;reflexivity)) (wt 87081%num 1 ltac:(vm_compute;reflexivity)) H M.
 by rewrite /lane_store (path_value snap _ _ _ _ p142) Q IBF91Cone.fit_one.
Qed.
Lemma driven: valid x=(lsb (Store.acc 5596%num x) && ~~clear x).
Proof.
 have H:=CSRPortIFUTagTypes.CSRPortIFUTagTypes.widths snap.
 have B:=IBF91Cone.band_value _ _ _ _ 87057%num 81807%num 87063%num
    (H 81807%num 1 ltac:(vm_compute;reflexivity))
    (H 87063%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m87057)).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5801)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (H 186%num 1 ltac:(vm_compute;reflexivity)) in V.
 have Normal:=CSRPortIFUDirect.CSRPortIFUDirect.quiet v. unfold lane_store in Normal.
 rewrite Normal in V.
 change (Store.acc 5801%num (C.current_values (view_state v))=C.fit (Fuint 1)
   (zext 0 (Store.acc 186%num (C.current_values (view_state v))))) in V.
 rewrite zext0 (path_value snap _ _ _ _ p186) fitted_twice in V.
 have M:=proj2 marker. unfold lane_store in M.
 by rewrite /valid /lane_store (path_value snap _ _ _ _ p81613) (proj2 B) (path_value snap _ _ _ _ p81807)
   V M !IBF91Cone.fit_one.
Qed.
Lemma sent: enq x=(lsb (Store.acc 81802%num x) && (lsb (Store.acc 5596%num x) && ~~clear x)).
Proof.
 have [Tx X]:=IBF91Cone.band_value _ _ _ _ _ _ _ (wire snap _ _ t81802) (wire snap _ _ t81613)
   (S.nodes snap _ _ (find_member _ m83728)).
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m83564)) Logic.eq_refl.
 rewrite value_ref in E. cbn [L.type_of_fexpr] in E.
 by rewrite -driven /enq /valid /lane_store E Tx X IBF91Cone.fit_one.
Qed.
End Edge.
Print Assumptions sent.
End CSRPortIFUCacheExit.
