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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTags CSRPortIFUTagTypes CSRPortIFUCacheAccepted.
Module CSRPortIFUTagStep.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUTags.CSRPortIFUTags.
Definition incoming b:=match b with Cache=>144%num|Relay=>192%num end.
Definition gate b:=match b with Cache=>5630%num|Relay=>5860%num end.
Definition select_stmt b:=match b with Cache=>lo_module_0_stmt_96958|Relay=>lo_module_0_stmt_96662 end.
Lemma mux_node b:check_node dictionary (select_stmt b).
Proof. destruct b; vm_compute;reflexivity. Qed.
Lemma mux_eq b:select_stmt b=@Snode VarOrder.T (mux b)
 (@Emux VarOrder.T (@Eref VarOrder.T (gate b)) (@Eref VarOrder.T (incoming b)) (@Eref VarOrder.T (reg b))).
Proof. by destruct b. Qed.
Lemma m5630:check_node dictionary lo_module_0_stmt_96956.
Proof. vm_compute;reflexivity. Qed.
Lemma m5637:check_node dictionary lo_module_0_stmt_96935.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base R.eval_module.
Lemma choice te s c l r: TE.vtyp l te=Fuint 87 ->TE.vtyp r te=Fuint 87 ->
 C.value (@Emux VarOrder.T c (@Eref VarOrder.T l) (@Eref VarOrder.T r)) s te=
 if is_zero (C.value c s te) then Store.acc r s else Store.acc l s.
Proof.
 move=> L0 R0. rewrite value_mux !value_ref. cbn [L.type_of_fexpr].
 rewrite L0 R0. change ((if ~~is_zero (C.value c s te) then zext 0 (Store.acc l s) else zext 0 (Store.acc r s))=
 if is_zero (C.value c s te) then Store.acc r s else Store.acc l s).
 rewrite !zext0. by case:(is_zero _).
Qed.

Section Read.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUTagTypes.CSRPortIFUTagTypes.widths snap).
Theorem step b:
 Store.acc (reg b) (C.next_registers (view_state v))=
 C.fit (Fuint 87) (if is_zero (Store.acc (gate b) x) then Store.acc (reg b) x else Store.acc (incoming b) x).
Proof.
 have In:=find_member _ (mux_node b). rewrite mux_eq in In.
 have [_ M]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ In) Logic.eq_refl.
 have L0:=wt (incoming b) 87 ltac:(destruct b;vm_compute;reflexivity).
 have R0:=wt (reg b) 87 ltac:(destruct b;vm_compute;reflexivity).
 rewrite (choice _ _ _ _ _ L0 R0) value_ref in M.
 cbn [L.type_of_fexpr] in M. rewrite L0 R0 maxnn in M.
 rewrite (next v b) /body value_ref /width /lane_store M fitted_twice. reflexivity.
Qed.
Lemma fire:Store.acc 5669%num x=[::true] ->is_zero (Store.acc (gate Cache) x)=false.
Proof.
 move=> Accepted. have [_ [_ Ready]]:=CSRPortIFUCacheAccepted.CSRPortIFUCacheAccepted.handshake v Accepted.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5630)) Logic.eq_refl.
 have [_ B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5637)) Logic.eq_refl.
 have Eq:=Logic.eq_trans A (Logic.eq_sym B).
 change (is_zero (Store.acc 5630%num (C.current_values (view_state v)))=false).
 rewrite Eq. exact Ready.
Qed.
End Read.
Print Assumptions step.
Print Assumptions fire.
End CSRPortIFUTagStep.
