From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutFixed Require Import CSRPortDecode.
From NutFixed Require Import CSRPortIdleTypes.
Module CSRPortIdleWiring.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortIdleTypes.CSRPortIdleTypes.
Lemma w8351:chain S.table S.base regs 1 8351%num 8350%num [::94106].
Proof. vm_compute;reflexivity. Qed.
Lemma w8409:chain S.table S.base regs 1 8409%num 7680%num [::94049].
Proof. vm_compute;reflexivity. Qed.
Lemma w75994:chain S.table S.base regs 1 75994%num 75993%num [::23583].
Proof. vm_compute;reflexivity. Qed.
Lemma w76022:chain S.table S.base regs 1 76022%num 80462%num [::23556;18540;18226].
Proof. vm_compute;reflexivity. Qed.
Lemma w76025:chain S.table S.base regs 1 76025%num 80463%num [::23554;18539;18225].
Proof. vm_compute;reflexivity. Qed.
Lemma w76041:chain S.table S.base regs 1 76041%num 76040%num [::23539].
Proof. vm_compute;reflexivity. Qed.
Lemma w76071:chain S.table S.base regs 1 76071%num 76070%num [::23513].
Proof. vm_compute;reflexivity. Qed.
Lemma w80174:chain S.table S.base regs 1 80174%num 80173%num [::18552].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma singleton x:size x = 1 -> x=[::~~is_zero x].
Proof. by destruct x as [|[|][|u us]]. Qed.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma b8351:(Store.acc 8351%num s)=[::active s 8351%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w8351) fit_uint_low size_low.
Qed.
Lemma b8409:(Store.acc 8409%num s)=[::active s 8409%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w8409) fit_uint_low size_low.
Qed.
Lemma b75993:(Store.acc 75993%num s)=[::active s 75993%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23031 ltac:(do 1 right;by left))) Logic.eq_refl.
 by rewrite V -T (t75993 snap) fit_uint_low size_low.
Qed.
Lemma b75994:(Store.acc 75994%num s)=[::active s 75994%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w75994) fit_uint_low size_low.
Qed.
Lemma b76022:(Store.acc 76022%num s)=[::active s 76022%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w76022) fit_uint_low size_low.
Qed.
Lemma b76025:(Store.acc 76025%num s)=[::active s 76025%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w76025) fit_uint_low size_low.
Qed.
Lemma b76040:(Store.acc 76040%num s)=[::active s 76040%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23042 ltac:(do 6 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76040 snap) fit_uint_low size_low.
Qed.
Lemma b76041:(Store.acc 76041%num s)=[::active s 76041%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w76041) fit_uint_low size_low.
Qed.
Lemma b76070:(Store.acc 76070%num s)=[::active s 76070%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23038 ltac:(do 11 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76070 snap) fit_uint_low size_low.
Qed.
Lemma b76071:(Store.acc 76071%num s)=[::active s 76071%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w76071) fit_uint_low size_low.
Qed.
Lemma b76486:(Store.acc 76486%num s)=[::active s 76486%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23016 ltac:(do 5 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76486 snap) fit_uint_low size_low.
Qed.
Lemma b76490:(Store.acc 76490%num s)=[::active s 76490%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23008 ltac:(do 10 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76490 snap) fit_uint_low size_low.
Qed.
Lemma b76497:(Store.acc 76497%num s)=[::active s 76497%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23030 ltac:(do 0 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76497 snap) fit_uint_low size_low.
Qed.
Lemma b76510:(Store.acc 76510%num s)=[::active s 76510%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23015 ltac:(do 4 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76510 snap) fit_uint_low size_low.
Qed.
Lemma b76511:(Store.acc 76511%num s)=[::active s 76511%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23014 ltac:(do 3 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76511 snap) fit_uint_low size_low.
Qed.
Lemma b76512:(Store.acc 76512%num s)=[::active s 76512%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23013 ltac:(do 2 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76512 snap) fit_uint_low size_low.
Qed.
Lemma b76516:(Store.acc 76516%num s)=[::active s 76516%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23007 ltac:(do 9 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76516 snap) fit_uint_low size_low.
Qed.
Lemma b76517:(Store.acc 76517%num s)=[::active s 76517%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23006 ltac:(do 8 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76517 snap) fit_uint_low size_low.
Qed.
Lemma b76518:(Store.acc 76518%num s)=[::active s 76518%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23005 ltac:(do 7 right;by left))) Logic.eq_refl.
 by rewrite V -T (t76518 snap) fit_uint_low size_low.
Qed.
Lemma b80126:(Store.acc 80126%num s)=[::active s 80126%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18332 ltac:(do 50 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80126 snap) fit_uint_low size_low.
Qed.
Lemma b80173:(Store.acc 80173%num s)=[::active s 80173%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18482 ltac:(do 22 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80173 snap) fit_uint_low size_low.
Qed.
Lemma b80174:(Store.acc 80174%num s)=[::active s 80174%num].
Proof.
 apply singleton.
 by rewrite (path_value snap _ _ _ _ w80174) fit_uint_low size_low.
Qed.
Lemma b80243:(Store.acc 80243%num s)=[::active s 80243%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18472 ltac:(do 21 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80243 snap) fit_uint_low size_low.
Qed.
Lemma b80244:(Store.acc 80244%num s)=[::active s 80244%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18337 ltac:(do 15 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80244 snap) fit_uint_low size_low.
Qed.
Lemma b80366:(Store.acc 80366%num s)=[::active s 80366%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18336 ltac:(do 14 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80366 snap) fit_uint_low size_low.
Qed.
Lemma b80462:(Store.acc 80462%num s)=[::active s 80462%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18176 ltac:(do 49 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80462 snap) fit_uint_low size_low.
Qed.
Lemma b80463:(Store.acc 80463%num s)=[::active s 80463%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18172 ltac:(do 45 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80463 snap) fit_uint_low size_low.
Qed.
Lemma b80505:(Store.acc 80505%num s)=[::active s 80505%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18175 ltac:(do 48 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80505 snap) fit_uint_low size_low.
Qed.
Lemma b80506:(Store.acc 80506%num s)=[::active s 80506%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18174 ltac:(do 47 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80506 snap) fit_uint_low size_low.
Qed.
Lemma b80508:(Store.acc 80508%num s)=[::active s 80508%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18173 ltac:(do 46 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80508 snap) fit_uint_low size_low.
Qed.
Lemma b80511:(Store.acc 80511%num s)=[::active s 80511%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18171 ltac:(do 44 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80511 snap) fit_uint_low size_low.
Qed.
Lemma b80512:(Store.acc 80512%num s)=[::active s 80512%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18169 ltac:(do 29 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80512 snap) fit_uint_low size_low.
Qed.
Lemma b80514:(Store.acc 80514%num s)=[::active s 80514%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18168 ltac:(do 28 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80514 snap) fit_uint_low size_low.
Qed.
Lemma b80515:(Store.acc 80515%num s)=[::active s 80515%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18166 ltac:(do 26 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80515 snap) fit_uint_low size_low.
Qed.
Lemma b80516:(Store.acc 80516%num s)=[::active s 80516%num].
Proof.
 apply singleton.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18165 ltac:(do 25 right;by left))) Logic.eq_refl.
 by rewrite V -T (t80516 snap) fit_uint_low size_low.
Qed.
Lemma n75993:active s 75993%num = (active s 8409%num && active s 76497%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23031 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t8409 snap) (t76497 snap) in V.
 rewrite /active V b8409 b76497. by case:(active s 8409%num);case:(active s 76497%num).
Qed.
Lemma n76497:active s 76497%num = ~~active s 8351%num.
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23030 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t8351 snap) in V.
 rewrite /active V b8351. by case:(active s 8351%num).
Qed.
Lemma n76040:active s 76040%num = active s 76486%num.
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23042 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76486 snap) in V.
 rewrite /active V b76486. by case:(active s 76486%num).
Qed.
Lemma n76486:active s 76486%num = (active s 76511%num && active s 76510%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23016 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76511 snap) (t76510 snap) in V.
 rewrite /active V b76511 b76510. by case:(active s 76511%num);case:(active s 76510%num).
Qed.
Lemma n76511:active s 76511%num = (active s 76512%num && active s 8409%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23014 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76512 snap) (t8409 snap) in V.
 rewrite /active V b76512 b8409. by case:(active s 76512%num);case:(active s 8409%num).
Qed.
Lemma n76510:active s 76510%num = ~~active s 8351%num.
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23015 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t8351 snap) in V.
 rewrite /active V b8351. by case:(active s 8351%num).
Qed.
Lemma n76070:active s 76070%num = active s 76490%num.
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23038 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76490 snap) in V.
 rewrite /active V b76490. by case:(active s 76490%num).
Qed.
Lemma n76490:active s 76490%num = (active s 76517%num && active s 76516%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23008 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76517 snap) (t76516 snap) in V.
 rewrite /active V b76517 b76516. by case:(active s 76517%num);case:(active s 76516%num).
Qed.
Lemma n76517:active s 76517%num = (active s 76518%num && active s 8409%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23006 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76518 snap) (t8409 snap) in V.
 rewrite /active V b76518 b8409. by case:(active s 76518%num);case:(active s 8409%num).
Qed.
Lemma n76516:active s 76516%num = ~~active s 8351%num.
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23007 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t8351 snap) in V.
 rewrite /active V b8351. by case:(active s 8351%num).
Qed.
Lemma n80173:active s 80173%num = (if active s 80126%num then active s 80244%num else active s 80243%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18482 ltac:(do 22 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t80244 snap) (t80243 snap) in V.
 rewrite /active V b80126 b80244 b80243. by case:(active s 80126%num);case:(active s 80244%num);case:(active s 80243%num).
Qed.
Lemma n80244:active s 80244%num = (active s 76071%num && active s 80366%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18337 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76071 snap) (t80366 snap) in V.
 rewrite /active V b76071 b80366. by case:(active s 76071%num);case:(active s 80366%num).
Qed.
Lemma n80463:active s 80463%num = (active s 80512%num && active s 80511%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18172 ltac:(do 45 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t80512 snap) (t80511 snap) in V.
 rewrite /active V b80512 b80511. by case:(active s 80512%num);case:(active s 80511%num).
Qed.
Lemma n80462:active s 80462%num = (active s 80506%num && active s 80505%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18176 ltac:(do 49 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t80506 snap) (t80505 snap) in V.
 rewrite /active V b80506 b80505. by case:(active s 80506%num);case:(active s 80505%num).
Qed.
Lemma n80512:active s 80512%num = (active s 80515%num && active s 80514%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18169 ltac:(do 29 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t80515 snap) (t80514 snap) in V.
 rewrite /active V b80515 b80514. by case:(active s 80515%num);case:(active s 80514%num).
Qed.
Lemma n80515:active s 80515%num = (active s 80174%num && active s 80516%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18166 ltac:(do 26 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t80174 snap) (t80516 snap) in V.
 rewrite /active V b80174 b80516. by case:(active s 80174%num);case:(active s 80516%num).
Qed.
Lemma n80506:active s 80506%num = (active s 80174%num && active s 80508%num).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_18174 ltac:(do 47 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t80174 snap) (t80508 snap) in V.
 rewrite /active V b80174 b80508. by case:(active s 80174%num);case:(active s 80508%num).
Qed.
Lemma n75994:active s 75994%num = active s 75993%num.
Proof.
 rewrite /active (path_value snap _ _ _ _ w75994) b75993. by case:(active s 75993%num).
Qed.
Lemma n76041:active s 76041%num = active s 76040%num.
Proof.
 rewrite /active (path_value snap _ _ _ _ w76041) b76040. by case:(active s 76040%num).
Qed.
Lemma n76025:active s 76025%num = active s 80463%num.
Proof.
 rewrite /active (path_value snap _ _ _ _ w76025) b80463. by case:(active s 80463%num).
Qed.
Lemma n76022:active s 76022%num = active s 80462%num.
Proof.
 rewrite /active (path_value snap _ _ _ _ w76022) b80462. by case:(active s 80462%num).
Qed.
Lemma n76071:active s 76071%num = active s 76070%num.
Proof.
 rewrite /active (path_value snap _ _ _ _ w76071) b76070. by case:(active s 76070%num).
Qed.
Lemma n80174:active s 80174%num = active s 80173%num.
Proof.
 rewrite /active (path_value snap _ _ _ _ w80174) b80173. by case:(active s 80173%num).
Qed.
End Run.
Print Assumptions n76041.
End CSRPortIdleWiring.
