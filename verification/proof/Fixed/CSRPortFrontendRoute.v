From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import PCPortQueue CSRPortQueuePush.
Module CSRPortFrontendRoute.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows.
Definition positions := [::13482;99832;99833;99834;99835;99836].
Definition ss := [::lo_module_0_stmt_13482;lo_module_0_stmt_99832;lo_module_0_stmt_99833;
 lo_module_0_stmt_99834;lo_module_0_stmt_99835;lo_module_0_stmt_99836].
Lemma checked :
  chain S.table S.base regs 1 3334%num 81529%num [::99832;15709;13323;11714;13437;15893] &&
  chain S.table S.base regs 1 3392%num 83814%num [::99833;15765;13379;13261] &&
  chain S.table S.base regs 64 83858%num 81527%num [::13438;15894] &&
  (~~ KeyTrie.seen 83814%num regs) && check_wire S.table S.base 83814%num 1 &&
  check_wire S.table S.base 2223%num 1 && check_wire S.table S.base 2221%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : CheckerWiring.select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma route :
 Store.acc 83858%num s = C.fit (Fuint 64) (Store.acc 81527%num s).
Proof.
 have /andP[/andP[/andP[/andP[/andP[_ Route] _] _] _] _]:=checked.
 exact (path_value snap _ _ _ _ Route).
Qed.
Lemma issue_control b :
 Store.acc 81529%num s = [::b] ->
 Store.acc 3334%num s = [::b] /\ Store.acc 3002%num s = [::b] /\ Store.acc 2450%num s = [::false].
Proof.
 move=> Live. have /andP[/andP[/andP[/andP[/andP[/andP[A B] _] Outside] Wire] T1] T2]:=checked.
 have [z [Val Save]]:=S.connections snap _ _ (connection_pending _ _
     (member lo_module_0_stmt_13482 ltac:(by left)) Outside).
 change (Some [::false]=Some z) in Val.
 have Disabled:Store.acc 83814%num s = [::false] by rewrite Save -(Some_inj Val) (wire snap _ _ Wire).
 have First:Store.acc 3334%num s = [::b] by rewrite (path_value snap _ _ _ _ A) Live;destruct b.
 have Second:Store.acc 3392%num s = [::false] by rewrite (path_value snap _ _ _ _ B) Disabled.
 have [U _]:=S.nodes snap _ _ (member lo_module_0_stmt_99832 ltac:(right;by left)).
 have [V _]:=S.nodes snap _ _ (member lo_module_0_stmt_99833 ltac:(do 2 right;by left)).
 have [T X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_99834 ltac:(do 3 right;by left))) Logic.eq_refl.
 have [_ Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_99835 ltac:(do 4 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_99836 ltac:(do 5 right;by left))) Logic.eq_refl.
 cbn [L.type_of_fexpr] in U,V.
 rewrite (wire snap _ _ T1) in U. rewrite (wire snap _ _ T2) in V.
 rewrite value_binary !value_ref First Second in X.
 rewrite value_binary value_ref value_literal in Y.
 rewrite value_binary value_ref value_literal in Z.
 cbn [L.type_of_fexpr] in T,X,Y,Z. rewrite U V in T,X.
 rewrite T X in Y. rewrite T X in Z.
 split;first exact First. destruct b;split;[exact Y|exact Z|exact Y|exact Z].
Qed.
Theorem selected f b p :
 Store.acc 81529%num s = [::b] ->
 CSRPortQueuePush.CSRPortQueuePush.select_source f s te = Some p ->
 b=true /\ p=true.
Proof.
 move=> Live. have [A [B D]]:=issue_control b Live.
 unfold CSRPortQueuePush.CSRPortQueuePush.select_source. rewrite A B D.
 case:(is_zero (Store.acc 2225%num s));first discriminate.
 destruct b;last discriminate.
 case:(is_zero (C.value (PCPortQueue.PCPortQueue.cond f 3223%num) s te));first discriminate.
 move=> [= <-]. by split.
Qed.
End Runtime.
Print Assumptions selected.
End CSRPortFrontendRoute.
