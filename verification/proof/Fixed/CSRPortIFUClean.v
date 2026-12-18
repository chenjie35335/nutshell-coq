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
From NutFixed Require Import CSRPortIFUFlushTypes CSRPortPCFIFO CSRPortIFUCacheAccepted.
Module CSRPortIFUClean.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m1865:check_node dictionary lo_module_0_stmt_101580.
Proof. vm_compute;reflexivity. Qed.
Lemma m1866:check_node dictionary lo_module_0_stmt_101578.
Proof. vm_compute;reflexivity. Qed.
Lemma m169:check_node dictionary lo_module_0_stmt_101579.
Proof. vm_compute;reflexivity. Qed.
Lemma m1863:check_node dictionary lo_module_0_stmt_101581.
Proof. vm_compute;reflexivity. Qed.
Lemma m1862:check_node dictionary lo_module_0_stmt_101582.
Proof. vm_compute;reflexivity. Qed.
Lemma m5673:check_node dictionary lo_module_0_stmt_96893.
Proof. vm_compute;reflexivity. Qed.
Lemma m5671:check_node dictionary lo_module_0_stmt_96894.
Proof. vm_compute;reflexivity. Qed.
Import CSRPortPCFIFO.CSRPortPCFIFO.
Lemma p1861:chain S.table S.base regs 4 1861%num 87053%num [::15821;9593].
Proof. vm_compute;reflexivity. Qed.
Lemma p1864:chain S.table S.base regs 1 1864%num 81813%num [::15822].
Proof. vm_compute;reflexivity. Qed.
Lemma p140:chain S.table S.base regs 2 140%num 139%num [::102808].
Proof. vm_compute;reflexivity. Qed.
Lemma p170:chain S.table S.base regs 1 170%num 169%num [::102791].
Proof. vm_compute;reflexivity. Qed.
Lemma clear81813:~~KeyTrie.seen 81813%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma p81813:List.In lo_module_0_stmt_9594 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_9594 (CheckerWiring.select [::9594]).
 { have Row:CheckerWiring.select [::9594]=[::lo_module_0_stmt_9594] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::9594]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Lemma clear139:~~KeyTrie.seen 139%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma p139:List.In lo_module_0_stmt_101583 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_101583 (CheckerWiring.select [::101583]).
 { have Row:CheckerWiring.select [::101583]=[::lo_module_0_stmt_101583] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::101583]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUFlushTypes.CSRPortIFUFlushTypes.widths snap).
Lemma lines:Store.acc 1861%num x=nseq 4 (clear x) /\ Store.acc 1864%num x=[::false].
Proof.
 have [_ R0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointFlushLine.m87053)) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal in R0. cbn [L.type_of_fexpr] in R0.
 have [word [Ev W]]:=S.connections snap _ _ (connection_pending _ _ p81813 clear81813).
 change (Some [::false]=Some word) in Ev. inversion Ev;subst word.
 rewrite /clear /lane_store (path_value snap _ _ _ _ p1861) R0
   (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
   -(path_value snap _ _ _ _ RFJointFlushLine.p81799)
   (path_value snap _ _ _ _ p1864) W (wt 81813%num 1 ltac:(vm_compute;reflexivity)).
 by case:(is_zero _).
Qed.
Lemma pulses:Store.acc 170%num x=[::clear x] /\ Store.acc 1862%num x=[::clear x].
Proof.
 have [A B]:=lines. unfold lane_store in A,B.
 have [_ [E1865 _]]:=RFJointBits.raw snap 1865%num 1861%num 0 0 m1865.
 have [_ [E1866 _]]:=RFJointBits.raw snap 1866%num 1861%num 0 0 m1866.
 have [_ [E1862 _]]:=RFJointBits.raw snap 1862%num 1863%num 0 0 m1862.
 have [_ V169]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m169)) Logic.eq_refl.
 rewrite value_binary !value_ref in V169. cbn [L.type_of_fexpr] in V169.
 rewrite (wt 1866%num 1 ltac:(vm_compute;reflexivity)) (wt 1864%num 1 ltac:(vm_compute;reflexivity)) E1866 A B in V169.
 have [_ V1863]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m1863)) Logic.eq_refl.
 rewrite value_binary !value_ref in V1863. cbn [L.type_of_fexpr] in V1863.
 rewrite (wt 1865%num 1 ltac:(vm_compute;reflexivity)) (wt 1864%num 1 ltac:(vm_compute;reflexivity)) E1865 A B in V1863.
 rewrite /lane_store (path_value snap _ _ _ _ p170) V169 E1862 V1863.
 by case:(clear _).
Qed.
Lemma guard:Store.acc 5671%num x=[:: ~~clear x].
Proof.
 have D:=proj2 pulses. unfold lane_store in D.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ p139) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal D in W.
 have [_ [Bits _]]:=RFJointBits.raw snap 5673%num 140%num 0 0 m5673.
 have [_ V5671]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5671)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V5671. cbn [L.type_of_fexpr] in V5671.
 rewrite (wt 5673%num 1 ltac:(vm_compute;reflexivity)) Bits (path_value snap _ _ _ _ p140) W in V5671.
 rewrite /lane_store V5671. by case:(clear _).
Qed.
Lemma accepted:Store.acc 5669%num x=[::true] ->clear x=false.
Proof.
 move=> Live. have Nonzero:is_zero (Store.acc 5669%num x)=false by rewrite Live.
 have [_ Clean]:=CSRPortIFUCacheAccepted.CSRPortIFUCacheAccepted.inputs v CSRPortIFUCacheAccepted.CSRPortIFUCacheAccepted.Accept Nonzero.
 change (is_zero (Store.acc 5671%num x)=false) in Clean. rewrite guard in Clean.
 move:Clean. by case:(clear _).
Qed.
End Edge.
Print Assumptions pulses.
Print Assumptions accepted.
End CSRPortIFUClean.
