From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes RFPortJointNoAGates.
Module RFJointHazardALU.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes RFJointNoAGates.
Lemma member : List.In lo_module_0_stmt_23470 lo_module_0_stmts.
Proof.
 have I : select [::23470]=[::lo_module_0_stmt_23470] by vm_compute;reflexivity.
 have H : List.In lo_module_0_stmt_23470 (select [::23470]) by rewrite I;left.
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::23470]);last exact H.
 move=> i [<-|Bad];last contradiction. vm_compute;reflexivity.
Qed.
Lemma gone : ~~KeyTrie.seen 76114%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma t76114:check_wire S.table S.base 76114%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76442:chain S.table S.base regs 1 76442%num 76118%num [::17801;23466].
Proof. vm_compute;reflexivity. Qed.
Lemma t76442:check_wire S.table S.base 76442%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m76445:check_node dictionary lo_module_0_stmt_23082.
Proof. vm_compute;reflexivity. Qed.
Definition cone:=[::lo_module_0_stmt_23001;lo_module_0_stmt_23002;lo_module_0_stmt_23003;lo_module_0_stmt_23004;lo_module_0_stmt_23125].
Lemma checked:all (check_node dictionary) cone.
Proof. vm_compute;reflexivity. Qed.
Definition result u:=
 V.check_value_target 76118%num [::u==from_nat 3 0]
  (V.run_value_flow (controls u [::true] [::false]) cone).
Lemma tests:all result (words 3).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Theorem flag {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in Store.acc 8409%num s=[::true] -> Store.acc 8351%num s=[::false] ->
 Store.acc 76445%num s=[::Store.acc 8367%num s==from_nat 3 0].
Proof.
 move=> s Live Clear.
 have [v [Eval Save]]:=S.connections snap _ _ (connection_pending _ _ member gone).
 change (Some [::true]=Some v) in Eval.
 have One:Store.acc 76114%num s=[::true] by rewrite Save -(Some_inj Eval) (wire snap _ _ t76114).
 have Facts:V.frontier_facts te s (controls (Store.acc 8367%num s) [::true] [::false]).
 { constructor;first exact (conj (wire snap _ _ t8367) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t8409) Live).
   constructor;first exact (conj (wire snap _ _ t8351) Clear). constructor. }
 have Test:=allP tests _ (listed _ _ (w8367 snap)).
 have Sel:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Test.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76445)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A. cbn [LoFirrtl.type_of_fexpr] in A.
 rewrite (wire snap _ _ t76114) (wire snap _ _ t76442) in A.
 rewrite A One (path_value snap _ _ _ _ p76442) Sel. by case:(Store.acc 8367%num s==from_nat 3 0).
Qed.
Print Assumptions flag.
End RFJointHazardALU.
