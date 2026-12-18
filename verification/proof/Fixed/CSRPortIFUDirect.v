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
Module CSRPortIFUDirect.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma clear161:~~KeyTrie.seen 161%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma p161:List.In lo_module_0_stmt_97024 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_97024 (CheckerWiring.select [::97024]).
 { have Row:CheckerWiring.select [::97024]=[::lo_module_0_stmt_97024] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::97024]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Lemma p162:chain S.table S.base regs 1 162%num 161%num [::102795].
Proof. vm_compute;reflexivity. Qed.
Lemma m5843:check_node dictionary lo_module_0_stmt_96679.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUReadyTypes.CSRPortIFUReadyTypes.widths snap).
Theorem quiet:is_zero (Store.acc 5843%num x)=true.
Proof.
 have B:=IBF91Cone.band_value _ _ _ _ 5843%num 5844%num 162%num
    (wt 5844%num 1 ltac:(vm_compute;reflexivity))
    (wt 162%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5843)).
 have [word [Eval Value]]:=S.connections snap _ _ (connection_pending _ _ p161 clear161).
 change (Some [::false]=Some word) in Eval. inversion Eval;subst word.
 rewrite /lane_store (proj2 B) (path_value snap _ _ _ _ p162) Value
   (wt 161%num 1 ltac:(vm_compute;reflexivity)). by case:(lsb _).
Qed.
End Edge.
Print Assumptions quiet.
End CSRPortIFUDirect.
