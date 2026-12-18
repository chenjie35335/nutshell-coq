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
Module CSRPortPCIntake.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCQueuePorts.CSRPortPCQueuePorts.
Definition take_in s:=~~is_zero (Store.acc 82683%num s).
Lemma p1332:chain S.table S.base regs 1 1332%num 1331%num [::102315].
Proof. vm_compute;reflexivity. Qed.
Lemma p1330:chain S.table S.base regs 1 1330%num 1329%num [::102316].
Proof. vm_compute;reflexivity. Qed.
Lemma p81619:chain S.table S.base regs 1 81619%num 1332%num [::15973].
Proof. vm_compute;reflexivity. Qed.
Lemma p81926:chain S.table S.base regs 1 81926%num 81529%num [::13323;11714;13437;15893].
Proof. vm_compute;reflexivity. Qed.
Lemma p83859:chain S.table S.base regs 1 83859%num 81529%num [::13437;15893].
Proof. vm_compute;reflexivity. Qed.
Lemma p83973:chain S.table S.base regs 1 83973%num 81529%num [::11714;13437;15893].
Proof. vm_compute;reflexivity. Qed.
Lemma p83819:chain S.table S.base regs 1 83819%num 1332%num [::13477;15973].
Proof. vm_compute;reflexivity. Qed.
Lemma p81441:chain S.table S.base regs 1 81441%num 86769%num [::9979].
Proof. vm_compute;reflexivity. Qed.
Lemma p81704:chain S.table S.base regs 1 81704%num 85394%num [::13321;11713].
Proof. vm_compute;reflexivity. Qed.
Lemma p81814:chain S.table S.base regs 4 81814%num 87053%num [::9593].
Proof. vm_compute;reflexivity. Qed.
Lemma p1343:chain S.table S.base regs 1 1343%num 2%num [::102309].
Proof. vm_compute;reflexivity. Qed.
Lemma m3391:check_node dictionary lo_module_0_stmt_99837.
Proof. vm_compute;reflexivity. Qed.
Lemma m3390:check_node dictionary lo_module_0_stmt_99838.
Proof. vm_compute;reflexivity. Qed.
Lemma m2225:check_node dictionary lo_module_0_stmt_99839.
Proof. vm_compute;reflexivity. Qed.
Lemma m82725:check_node dictionary lo_module_0_stmt_14858.
Proof. vm_compute;reflexivity. Qed.
Lemma m85444:check_node dictionary lo_module_0_stmt_11645.
Proof. vm_compute;reflexivity. Qed.
Lemma m85445:check_node dictionary lo_module_0_stmt_11647.
Proof. vm_compute;reflexivity. Qed.
Lemma m85446:check_node dictionary lo_module_0_stmt_11646.
Proof. vm_compute;reflexivity. Qed.
Lemma m85443:check_node dictionary lo_module_0_stmt_11648.
Proof. vm_compute;reflexivity. Qed.
Lemma m85394:check_node dictionary lo_module_0_stmt_11649.
Proof. vm_compute;reflexivity. Qed.
Lemma m82683:check_node dictionary lo_module_0_stmt_14865.
Proof. vm_compute;reflexivity. Qed.
Lemma m82722:check_node dictionary lo_module_0_stmt_14859.
Proof. vm_compute;reflexivity. Qed.
Lemma t1332:check_wire S.table S.base 1332%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t1330:check_wire S.table S.base 1330%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81619:check_wire S.table S.base 81619%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81926:check_wire S.table S.base 81926%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t83859:check_wire S.table S.base 83859%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t83973:check_wire S.table S.base 83973%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t83819:check_wire S.table S.base 83819%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81441:check_wire S.table S.base 81441%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81704:check_wire S.table S.base 81704%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t2221:check_wire S.table S.base 2221%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t2223:check_wire S.table S.base 2223%num 1.
Proof. vm_compute;reflexivity. Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base.
Lemma bit b: ~~is_zero [::b]=b.
Proof. by case:b. Qed.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma cleared:Store.acc 82722%num s=[::clear s].
Proof.
 have [_ [E _]]:=RFJointBits.raw snap 82722%num 81814%num 1 1 m82722.
 have [_ R0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointFlushLine.m87053)) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal in R0. cbn [LoFirrtl.type_of_fexpr] in R0.
 rewrite E (path_value snap _ _ _ _ p81814) R0 /clear
   (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
   -(path_value snap _ _ _ _ RFJointFlushLine.p81799).
 by case:(is_zero _).
Qed.

Lemma permit: Store.acc 1332%num s=[:: ~~is_zero (Store.acc 1332%num s)].
Proof. rewrite (path_value snap _ _ _ _ p1332). apply one. Qed.
Lemma consumed v:Store.acc 81529%num s=[::v] ->
 Store.acc 82725%num s=[::push s] /\ push s=(~~is_zero (Store.acc 1332%num s) && v).
Proof.
 move=> Old.
 have [T3391 V3391]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3391)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V3391. cbn [L.type_of_fexpr] in T3391,V3391.
 rewrite (wire snap _ _ t1332) (wire snap _ _ t2223) in V3391 T3391.
 change (TE.vtyp 3391%num te=Fuint 1) in T3391.
 have [T3390 V3390]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3390)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V3390. cbn [L.type_of_fexpr] in T3390,V3390.
 rewrite (wire snap _ _ t1330) (wire snap _ _ t2221) in V3390 T3390.
 change (TE.vtyp 3390%num te=Fuint 1) in T3390.
 have [T2225 V2225]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m2225)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V2225. cbn [L.type_of_fexpr] in T2225,V2225.
 rewrite T3391 T3390 in V2225 T2225.
 change (TE.vtyp 2225%num te=Fuint 1) in T2225.
 have [T82725 V82725]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m82725)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V82725. cbn [L.type_of_fexpr] in T82725,V82725.
 rewrite (wire snap _ _ t81619) (wire snap _ _ t81926) in V82725 T82725.
 change (TE.vtyp 82725%num te=Fuint 1) in T82725.
 have [_ [Tie _]]:=inputs snap.
 rewrite /push V2225 V3391 V3390 V82725 (path_value snap _ _ _ _ first)
 (path_value snap _ _ _ _ p81619) (path_value snap _ _ _ _ p81926) Old Tie (path_value snap _ _ _ _ p1330).
 have O:=one (Store.acc 1329%num s).
 rewrite O permit. clear Old. by case:v;case:(is_zero (Store.acc 1332%num s));case:(is_zero (C.fit (Fuint 1) (Store.acc 1329%num s))).
Qed.
Lemma ready_if:Store.acc 81529%num s=[::true] -> take_in s=true -> push s=true.
Proof.
 move=> Old. rewrite (proj2 (consumed _ Old)) /take_in.
 have [T85444 V85444]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85444)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref value_literal in V85444. cbn [L.type_of_fexpr] in T85444,V85444.
 rewrite (wire snap _ _ t83859) in V85444.
 change (TE.vtyp 85444%num te=Fuint 1) in T85444.
 have [T85445 V85445]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85445)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref value_literal in V85445. cbn [L.type_of_fexpr] in T85445,V85445.
 change (TE.vtyp 85445%num te=Fuint 1) in T85445.
 have [T85446 V85446]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85446)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V85446. cbn [L.type_of_fexpr] in T85446,V85446.
 rewrite (wire snap _ _ t83819) (wire snap _ _ t83973) in V85446 T85446.
 change (TE.vtyp 85446%num te=Fuint 1) in T85446.
 have [T85443 V85443]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85443)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V85443. cbn [L.type_of_fexpr] in T85443,V85443.
 rewrite T85446 T85445 in V85443 T85443.
 change (TE.vtyp 85443%num te=Fuint 1) in T85443.
 have [T85394 V85394]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85394)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V85394. cbn [L.type_of_fexpr] in T85394,V85394.
 rewrite T85444 T85443 in V85394 T85394.
 change (TE.vtyp 85394%num te=Fuint 1) in T85394.
 have [T82683 V82683]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m82683)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V82683. cbn [L.type_of_fexpr] in T82683,V82683.
 rewrite (wire snap _ _ t81441) (wire snap _ _ t81704) in V82683 T82683.
 change (TE.vtyp 82683%num te=Fuint 1) in T82683.
 have Aux: Store.acc 85445%num s=[:: ~~is_zero (Store.acc 85445%num s)] by rewrite V85445;apply one.
 rewrite V82683 (path_value snap _ _ _ _ p81704) V85394 V85444 V85443 V85446
 (path_value snap _ _ _ _ p83819) (path_value snap _ _ _ _ p83859) (path_value snap _ _ _ _ p83973)
 (path_value snap _ _ _ _ p81441) Old Aux permit (one (Store.acc 86769%num s)).
 case:(is_zero (Store.acc 1332%num s));case:(is_zero (Store.acc 85445%num s));case:(is_zero (C.fit (Fuint 1) (Store.acc 86769%num s)));move=> Contr;try reflexivity;discriminate Contr.
Qed.
End Edge.
Print Assumptions consumed.
Print Assumptions ready_if.
End CSRPortPCIntake.
