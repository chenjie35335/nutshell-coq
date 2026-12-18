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
From NutFixed Require Import CSRPortHistoryExtras CSRPortFrontendRoute.
Module CSRPortCommandRoute.
Import CSRPortFrontendRoute.CSRPortFrontendRoute.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows.
Lemma ready : chain S.table S.base regs 1 83859%num 81529%num [::13437;15893].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma stored f packet p past:RFCSRPush.written f past=Some (packet,p) -> RFCSRPush.select f packet=Some p.
Proof.
 elim:past=>[|s ss IH];first discriminate.
 cbn [RFCSRPush.written]. case:(is_zero _);last discriminate.
 case Port:(RFCSRPush.select f s)=>[q|];last exact IH.
 move=> [= <- <-]. exact Port.
Qed.
Lemma issued f packet p past:RFCSRPush.issued f past=Some (packet,p) -> RFCSRPush.select f packet=Some p.
Proof.
 elim:past=>[|s ss IH];first discriminate.
 cbn [RFCSRPush.issued]. case:(is_zero _);first exact IH. exact (stored _ _ _ _).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma issue_control b :
 C.fit (Fuint 1) (Store.acc 81529%num s) = [::b] ->
 Store.acc 3334%num s = [::b] /\ Store.acc 3002%num s = [::b] /\ Store.acc 2450%num s = [::false].
Proof.
 move=> Live. have /andP[/andP[/andP[/andP[/andP[/andP[A B] _] Outside] Wire] T1] T2]:=CSRPortFrontendRoute.CSRPortFrontendRoute.checked.
 have [z [Val Save]]:=S.connections snap _ _ (connection_pending _ _
     (CSRPortFrontendRoute.CSRPortFrontendRoute.member lo_module_0_stmt_13482 ltac:(by left)) Outside).
 change (Some [::false]=Some z) in Val.
 have Disabled:Store.acc 83814%num s = [::false] by rewrite Save -(Some_inj Val) (wire snap _ _ Wire).
 have First:Store.acc 3334%num s = [::b] by rewrite (path_value snap _ _ _ _ A) Live.
 have Second:Store.acc 3392%num s = [::false] by rewrite (path_value snap _ _ _ _ B) Disabled.
 have [U _]:=S.nodes snap _ _ (CSRPortFrontendRoute.CSRPortFrontendRoute.member lo_module_0_stmt_99832 ltac:(right;by left)).
 have [V _]:=S.nodes snap _ _ (CSRPortFrontendRoute.CSRPortFrontendRoute.member lo_module_0_stmt_99833 ltac:(do 2 right;by left)).
 have [T X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFrontendRoute.CSRPortFrontendRoute.member lo_module_0_stmt_99834 ltac:(do 3 right;by left))) Logic.eq_refl.
 have [_ Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFrontendRoute.CSRPortFrontendRoute.member lo_module_0_stmt_99835 ltac:(do 4 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFrontendRoute.CSRPortFrontendRoute.member lo_module_0_stmt_99836 ltac:(do 5 right;by left))) Logic.eq_refl.
 cbn [L.type_of_fexpr] in U,V.
 rewrite (wire snap _ _ T1) in U. rewrite (wire snap _ _ T2) in V.
 rewrite value_binary !value_ref First Second in X.
 rewrite value_binary value_ref value_literal in Y.
 rewrite value_binary value_ref value_literal in Z.
 cbn [L.type_of_fexpr] in T,X,Y,Z. rewrite U V in T,X.
 rewrite T X in Y. rewrite T X in Z.
 split;first exact First. destruct b;split;[exact Y|exact Z|exact Y|exact Z].
Qed.
Theorem selected f p past :
 RFCSRPush.issued f past=Some (s,p) ->
 p=true /\ Store.acc 83859%num s=[::true].
Proof.
 move=> Q. have Hit:=issued _ _ _ _ Q.
 have One:size (C.fit (Fuint 1) (Store.acc 81529%num s))= 1 by rewrite fit_uint_low size_low.
 case Live:(C.fit (Fuint 1) (Store.acc 81529%num s))=>[|b bs] in One;first discriminate.
 destruct bs as [|a xs];last discriminate.
 have [A [B D]]:=issue_control b Live.
 unfold RFCSRPush.select in Hit. rewrite A B D in Hit.
 case:(is_zero (Store.acc 2225%num s)) in Hit;first discriminate.
 destruct b;last discriminate.
 case:(RFCSRPush.misses f (Store.acc 3223%num s)) in Hit;first discriminate.
 split;first exact (Logic.eq_sym (Some_inj Hit)).
 exact (Logic.eq_trans (path_value snap _ _ _ _ ready) Live).
Qed.
End Runtime.
Print Assumptions selected.
End CSRPortCommandRoute.
