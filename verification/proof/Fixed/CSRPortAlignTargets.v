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
From NutFixed Require Import CSRPortData CSRPortAlignTypes.
Module CSRPortAlignTargets.
Module M:=CSRPortAlignTypes.CSRPortAlignTypes.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s := (C.current_values st).
Lemma a65265 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 65266%num s)=[::false] ->
 active s 65265%num=true.
Proof.
 move=> Cbit Least.
 have A70310:=S.nodes snap _ _ (M.member lo_module_0_stmt_32639 ltac:(do 0 right;by left)).
 have V70310:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70310. rewrite Cbit in V70310.
 have A70306:=S.nodes snap _ _ (M.member lo_module_0_stmt_32650 ltac:(do 9 right;by left)).
 have V70306:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70306. rewrite Least in V70306.
 have A70305:=S.nodes snap _ _ (M.member lo_module_0_stmt_32640 ltac:(do 1 right;by left)).
 have [_ V70305]:=node_legacy _ _ _ _ _ _ _ A70305 Logic.eq_refl.
 rewrite value_mux !value_ref V70310 in V70305.
 have N70305:Store.acc 70305%num s=[::false;false;false;false;true;false] := V70305.
 have A70297:=S.nodes snap _ _ (M.member lo_module_0_stmt_32641 ltac:(do 2 right;by left)).
 have [_ V70297]:=node_legacy _ _ _ _ _ _ _ A70297 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70297. cbn [LoFirrtl.type_of_fexpr] in V70297.
 rewrite (M.t70305 snap) N70305 in V70297.
 have N70297:Store.acc 70297%num s=[::false] := V70297.
 have A70300:=S.nodes snap _ _ (M.member lo_module_0_stmt_32646 ltac:(do 5 right;by left)).
 have [_ V70300]:=node_legacy _ _ _ _ _ _ _ A70300 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70300. cbn [LoFirrtl.type_of_fexpr] in V70300.
 rewrite (M.t70305 snap) N70305 in V70300.
 have N70300:Store.acc 70300%num s=[::false] := V70300.
 have A70303:=S.nodes snap _ _ (M.member lo_module_0_stmt_32649 ltac:(do 8 right;by left)).
 have [_ V70303]:=node_legacy _ _ _ _ _ _ _ A70303 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70303. cbn [LoFirrtl.type_of_fexpr] in V70303.
 rewrite (M.t70305 snap) N70305 in V70303.
 have N70303:Store.acc 70303%num s=[::true] := V70303.
 have A70302:=S.nodes snap _ _ (M.member lo_module_0_stmt_32651 ltac:(do 10 right;by left)).
 have [_ V70302]:=node_legacy _ _ _ _ _ _ _ A70302 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70302. cbn [LoFirrtl.type_of_fexpr] in V70302.
 rewrite (M.t70306 snap) V70306 in V70302.
 have N70302:Store.acc 70302%num s=[::true] := V70302.
 have A70298:=S.nodes snap _ _ (M.member lo_module_0_stmt_32654 ltac:(do 13 right;by left)).
 have [_ V70298]:=node_legacy _ _ _ _ _ _ _ A70298 Logic.eq_refl.
 rewrite value_mux !value_ref in V70298. cbn [LoFirrtl.type_of_fexpr] in V70298.
 rewrite (M.t70302 snap) (M.t70301 snap) N70303 N70302 in V70298.
 have N70298:Store.acc 70298%num s=[::true] := V70298.
 have A70295:=S.nodes snap _ _ (M.member lo_module_0_stmt_32655 ltac:(do 14 right;by left)).
 have [_ V70295]:=node_legacy _ _ _ _ _ _ _ A70295 Logic.eq_refl.
 rewrite value_mux !value_ref in V70295. cbn [LoFirrtl.type_of_fexpr] in V70295.
 rewrite (M.t70299 snap) (M.t70298 snap) N70300 N70298 in V70295.
 have N70295:Store.acc 70295%num s=[::true] := V70295.
 have A65265:=S.nodes snap _ _ (M.member lo_module_0_stmt_32656 ltac:(do 15 right;by left)).
 have [_ V65265]:=node_legacy _ _ _ _ _ _ _ A65265 Logic.eq_refl.
 rewrite value_mux !value_ref in V65265. cbn [LoFirrtl.type_of_fexpr] in V65265.
 rewrite (M.t70296 snap) (M.t70295 snap) N70297 N70295 in V65265.
 have N65265:Store.acc 65265%num s=[::true] := V65265.
 by rewrite /active N65265.
Qed.
Lemma a65116 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 65117%num s)=[::false] ->
 active s 65116%num=true.
Proof.
 move=> Cbit Least.
 have A70329:=S.nodes snap _ _ (M.member lo_module_0_stmt_32618 ltac:(do 16 right;by left)).
 have V70329:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70329. rewrite Cbit in V70329.
 have A70322:=S.nodes snap _ _ (M.member lo_module_0_stmt_32632 ltac:(do 25 right;by left)).
 have V70322:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70322. rewrite Least in V70322.
 have A70321:=S.nodes snap _ _ (M.member lo_module_0_stmt_32619 ltac:(do 17 right;by left)).
 have [_ V70321]:=node_legacy _ _ _ _ _ _ _ A70321 Logic.eq_refl.
 rewrite value_mux !value_ref V70329 in V70321.
 have N70321:Store.acc 70321%num s=[::false;false;false;false;true;false] := V70321.
 have A70313:=S.nodes snap _ _ (M.member lo_module_0_stmt_32620 ltac:(do 18 right;by left)).
 have [_ V70313]:=node_legacy _ _ _ _ _ _ _ A70313 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70313. cbn [LoFirrtl.type_of_fexpr] in V70313.
 rewrite (M.t70321 snap) N70321 in V70313.
 have N70313:Store.acc 70313%num s=[::false] := V70313.
 have A70316:=S.nodes snap _ _ (M.member lo_module_0_stmt_32628 ltac:(do 21 right;by left)).
 have [_ V70316]:=node_legacy _ _ _ _ _ _ _ A70316 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70316. cbn [LoFirrtl.type_of_fexpr] in V70316.
 rewrite (M.t70321 snap) N70321 in V70316.
 have N70316:Store.acc 70316%num s=[::false] := V70316.
 have A70319:=S.nodes snap _ _ (M.member lo_module_0_stmt_32631 ltac:(do 24 right;by left)).
 have [_ V70319]:=node_legacy _ _ _ _ _ _ _ A70319 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70319. cbn [LoFirrtl.type_of_fexpr] in V70319.
 rewrite (M.t70321 snap) N70321 in V70319.
 have N70319:Store.acc 70319%num s=[::true] := V70319.
 have A70318:=S.nodes snap _ _ (M.member lo_module_0_stmt_32633 ltac:(do 26 right;by left)).
 have [_ V70318]:=node_legacy _ _ _ _ _ _ _ A70318 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70318. cbn [LoFirrtl.type_of_fexpr] in V70318.
 rewrite (M.t70322 snap) V70322 in V70318.
 have N70318:Store.acc 70318%num s=[::true] := V70318.
 have A70314:=S.nodes snap _ _ (M.member lo_module_0_stmt_32636 ltac:(do 29 right;by left)).
 have [_ V70314]:=node_legacy _ _ _ _ _ _ _ A70314 Logic.eq_refl.
 rewrite value_mux !value_ref in V70314. cbn [LoFirrtl.type_of_fexpr] in V70314.
 rewrite (M.t70318 snap) (M.t70317 snap) N70319 N70318 in V70314.
 have N70314:Store.acc 70314%num s=[::true] := V70314.
 have A70311:=S.nodes snap _ _ (M.member lo_module_0_stmt_32637 ltac:(do 30 right;by left)).
 have [_ V70311]:=node_legacy _ _ _ _ _ _ _ A70311 Logic.eq_refl.
 rewrite value_mux !value_ref in V70311. cbn [LoFirrtl.type_of_fexpr] in V70311.
 rewrite (M.t70315 snap) (M.t70314 snap) N70316 N70314 in V70311.
 have N70311:Store.acc 70311%num s=[::true] := V70311.
 have A65116:=S.nodes snap _ _ (M.member lo_module_0_stmt_32638 ltac:(do 31 right;by left)).
 have [_ V65116]:=node_legacy _ _ _ _ _ _ _ A65116 Logic.eq_refl.
 rewrite value_mux !value_ref in V65116. cbn [LoFirrtl.type_of_fexpr] in V65116.
 rewrite (M.t70312 snap) (M.t70311 snap) N70313 N70311 in V65116.
 have N65116:Store.acc 65116%num s=[::true] := V65116.
 by rewrite /active N65116.
Qed.
Lemma a65032 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 65033%num s)=[::false] ->
 active s 65032%num=true.
Proof.
 move=> Cbit Least.
 have A70345:=S.nodes snap _ _ (M.member lo_module_0_stmt_32600 ltac:(do 32 right;by left)).
 have V70345:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70345. rewrite Cbit in V70345.
 have A70341:=S.nodes snap _ _ (M.member lo_module_0_stmt_32611 ltac:(do 41 right;by left)).
 have V70341:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70341. rewrite Least in V70341.
 have A70340:=S.nodes snap _ _ (M.member lo_module_0_stmt_32601 ltac:(do 33 right;by left)).
 have [_ V70340]:=node_legacy _ _ _ _ _ _ _ A70340 Logic.eq_refl.
 rewrite value_mux !value_ref V70345 in V70340.
 have N70340:Store.acc 70340%num s=[::false;false;false;false;true;false] := V70340.
 have A70332:=S.nodes snap _ _ (M.member lo_module_0_stmt_32602 ltac:(do 34 right;by left)).
 have [_ V70332]:=node_legacy _ _ _ _ _ _ _ A70332 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70332. cbn [LoFirrtl.type_of_fexpr] in V70332.
 rewrite (M.t70340 snap) N70340 in V70332.
 have N70332:Store.acc 70332%num s=[::false] := V70332.
 have A70335:=S.nodes snap _ _ (M.member lo_module_0_stmt_32607 ltac:(do 37 right;by left)).
 have [_ V70335]:=node_legacy _ _ _ _ _ _ _ A70335 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70335. cbn [LoFirrtl.type_of_fexpr] in V70335.
 rewrite (M.t70340 snap) N70340 in V70335.
 have N70335:Store.acc 70335%num s=[::false] := V70335.
 have A70338:=S.nodes snap _ _ (M.member lo_module_0_stmt_32610 ltac:(do 40 right;by left)).
 have [_ V70338]:=node_legacy _ _ _ _ _ _ _ A70338 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70338. cbn [LoFirrtl.type_of_fexpr] in V70338.
 rewrite (M.t70340 snap) N70340 in V70338.
 have N70338:Store.acc 70338%num s=[::true] := V70338.
 have A70337:=S.nodes snap _ _ (M.member lo_module_0_stmt_32612 ltac:(do 42 right;by left)).
 have [_ V70337]:=node_legacy _ _ _ _ _ _ _ A70337 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70337. cbn [LoFirrtl.type_of_fexpr] in V70337.
 rewrite (M.t70341 snap) V70341 in V70337.
 have N70337:Store.acc 70337%num s=[::true] := V70337.
 have A70333:=S.nodes snap _ _ (M.member lo_module_0_stmt_32615 ltac:(do 45 right;by left)).
 have [_ V70333]:=node_legacy _ _ _ _ _ _ _ A70333 Logic.eq_refl.
 rewrite value_mux !value_ref in V70333. cbn [LoFirrtl.type_of_fexpr] in V70333.
 rewrite (M.t70337 snap) (M.t70336 snap) N70338 N70337 in V70333.
 have N70333:Store.acc 70333%num s=[::true] := V70333.
 have A70330:=S.nodes snap _ _ (M.member lo_module_0_stmt_32616 ltac:(do 46 right;by left)).
 have [_ V70330]:=node_legacy _ _ _ _ _ _ _ A70330 Logic.eq_refl.
 rewrite value_mux !value_ref in V70330. cbn [LoFirrtl.type_of_fexpr] in V70330.
 rewrite (M.t70334 snap) (M.t70333 snap) N70335 N70333 in V70330.
 have N70330:Store.acc 70330%num s=[::true] := V70330.
 have A65032:=S.nodes snap _ _ (M.member lo_module_0_stmt_32617 ltac:(do 47 right;by left)).
 have [_ V65032]:=node_legacy _ _ _ _ _ _ _ A65032 Logic.eq_refl.
 rewrite value_mux !value_ref in V65032. cbn [LoFirrtl.type_of_fexpr] in V65032.
 rewrite (M.t70331 snap) (M.t70330 snap) N70332 N70330 in V65032.
 have N65032:Store.acc 65032%num s=[::true] := V65032.
 by rewrite /active N65032.
Qed.
Lemma a65008 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 65009%num s)=[::false] ->
 active s 65008%num=true.
Proof.
 move=> Cbit Least.
 have A70363:=S.nodes snap _ _ (M.member lo_module_0_stmt_32579 ltac:(do 48 right;by left)).
 have V70363:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70363. rewrite Cbit in V70363.
 have A70359:=S.nodes snap _ _ (M.member lo_module_0_stmt_32590 ltac:(do 57 right;by left)).
 have V70359:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70359. rewrite Least in V70359.
 have A70358:=S.nodes snap _ _ (M.member lo_module_0_stmt_32580 ltac:(do 49 right;by left)).
 have [_ V70358]:=node_legacy _ _ _ _ _ _ _ A70358 Logic.eq_refl.
 rewrite value_mux !value_ref V70363 in V70358.
 have N70358:Store.acc 70358%num s=[::false;false;false;false;true;false] := V70358.
 have A70350:=S.nodes snap _ _ (M.member lo_module_0_stmt_32581 ltac:(do 50 right;by left)).
 have [_ V70350]:=node_legacy _ _ _ _ _ _ _ A70350 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70350. cbn [LoFirrtl.type_of_fexpr] in V70350.
 rewrite (M.t70358 snap) N70358 in V70350.
 have N70350:Store.acc 70350%num s=[::false] := V70350.
 have A70353:=S.nodes snap _ _ (M.member lo_module_0_stmt_32586 ltac:(do 53 right;by left)).
 have [_ V70353]:=node_legacy _ _ _ _ _ _ _ A70353 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70353. cbn [LoFirrtl.type_of_fexpr] in V70353.
 rewrite (M.t70358 snap) N70358 in V70353.
 have N70353:Store.acc 70353%num s=[::false] := V70353.
 have A70356:=S.nodes snap _ _ (M.member lo_module_0_stmt_32589 ltac:(do 56 right;by left)).
 have [_ V70356]:=node_legacy _ _ _ _ _ _ _ A70356 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70356. cbn [LoFirrtl.type_of_fexpr] in V70356.
 rewrite (M.t70358 snap) N70358 in V70356.
 have N70356:Store.acc 70356%num s=[::true] := V70356.
 have A70355:=S.nodes snap _ _ (M.member lo_module_0_stmt_32591 ltac:(do 58 right;by left)).
 have [_ V70355]:=node_legacy _ _ _ _ _ _ _ A70355 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70355. cbn [LoFirrtl.type_of_fexpr] in V70355.
 rewrite (M.t70359 snap) V70359 in V70355.
 have N70355:Store.acc 70355%num s=[::true] := V70355.
 have A70351:=S.nodes snap _ _ (M.member lo_module_0_stmt_32594 ltac:(do 61 right;by left)).
 have [_ V70351]:=node_legacy _ _ _ _ _ _ _ A70351 Logic.eq_refl.
 rewrite value_mux !value_ref in V70351. cbn [LoFirrtl.type_of_fexpr] in V70351.
 rewrite (M.t70355 snap) (M.t70354 snap) N70356 N70355 in V70351.
 have N70351:Store.acc 70351%num s=[::true] := V70351.
 have A70348:=S.nodes snap _ _ (M.member lo_module_0_stmt_32595 ltac:(do 62 right;by left)).
 have [_ V70348]:=node_legacy _ _ _ _ _ _ _ A70348 Logic.eq_refl.
 rewrite value_mux !value_ref in V70348. cbn [LoFirrtl.type_of_fexpr] in V70348.
 rewrite (M.t70352 snap) (M.t70351 snap) N70353 N70351 in V70348.
 have N70348:Store.acc 70348%num s=[::true] := V70348.
 have A65008:=S.nodes snap _ _ (M.member lo_module_0_stmt_32596 ltac:(do 63 right;by left)).
 have [_ V65008]:=node_legacy _ _ _ _ _ _ _ A65008 Logic.eq_refl.
 rewrite value_mux !value_ref in V65008. cbn [LoFirrtl.type_of_fexpr] in V65008.
 rewrite (M.t70349 snap) (M.t70348 snap) N70350 N70348 in V65008.
 have N65008:Store.acc 65008%num s=[::true] := V65008.
 by rewrite /active N65008.
Qed.
Lemma a64982 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 64983%num s)=[::false] ->
 active s 64982%num=true.
Proof.
 move=> Cbit Least.
 have A70381:=S.nodes snap _ _ (M.member lo_module_0_stmt_32558 ltac:(do 64 right;by left)).
 have V70381:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70381. rewrite Cbit in V70381.
 have A70377:=S.nodes snap _ _ (M.member lo_module_0_stmt_32569 ltac:(do 73 right;by left)).
 have V70377:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70377. rewrite Least in V70377.
 have A70376:=S.nodes snap _ _ (M.member lo_module_0_stmt_32559 ltac:(do 65 right;by left)).
 have [_ V70376]:=node_legacy _ _ _ _ _ _ _ A70376 Logic.eq_refl.
 rewrite value_mux !value_ref V70381 in V70376.
 have N70376:Store.acc 70376%num s=[::false;false;false;false;true;false] := V70376.
 have A70368:=S.nodes snap _ _ (M.member lo_module_0_stmt_32560 ltac:(do 66 right;by left)).
 have [_ V70368]:=node_legacy _ _ _ _ _ _ _ A70368 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70368. cbn [LoFirrtl.type_of_fexpr] in V70368.
 rewrite (M.t70376 snap) N70376 in V70368.
 have N70368:Store.acc 70368%num s=[::false] := V70368.
 have A70371:=S.nodes snap _ _ (M.member lo_module_0_stmt_32565 ltac:(do 69 right;by left)).
 have [_ V70371]:=node_legacy _ _ _ _ _ _ _ A70371 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70371. cbn [LoFirrtl.type_of_fexpr] in V70371.
 rewrite (M.t70376 snap) N70376 in V70371.
 have N70371:Store.acc 70371%num s=[::false] := V70371.
 have A70374:=S.nodes snap _ _ (M.member lo_module_0_stmt_32568 ltac:(do 72 right;by left)).
 have [_ V70374]:=node_legacy _ _ _ _ _ _ _ A70374 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70374. cbn [LoFirrtl.type_of_fexpr] in V70374.
 rewrite (M.t70376 snap) N70376 in V70374.
 have N70374:Store.acc 70374%num s=[::true] := V70374.
 have A70373:=S.nodes snap _ _ (M.member lo_module_0_stmt_32570 ltac:(do 74 right;by left)).
 have [_ V70373]:=node_legacy _ _ _ _ _ _ _ A70373 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70373. cbn [LoFirrtl.type_of_fexpr] in V70373.
 rewrite (M.t70377 snap) V70377 in V70373.
 have N70373:Store.acc 70373%num s=[::true] := V70373.
 have A70369:=S.nodes snap _ _ (M.member lo_module_0_stmt_32573 ltac:(do 77 right;by left)).
 have [_ V70369]:=node_legacy _ _ _ _ _ _ _ A70369 Logic.eq_refl.
 rewrite value_mux !value_ref in V70369. cbn [LoFirrtl.type_of_fexpr] in V70369.
 rewrite (M.t70373 snap) (M.t70372 snap) N70374 N70373 in V70369.
 have N70369:Store.acc 70369%num s=[::true] := V70369.
 have A70366:=S.nodes snap _ _ (M.member lo_module_0_stmt_32574 ltac:(do 78 right;by left)).
 have [_ V70366]:=node_legacy _ _ _ _ _ _ _ A70366 Logic.eq_refl.
 rewrite value_mux !value_ref in V70366. cbn [LoFirrtl.type_of_fexpr] in V70366.
 rewrite (M.t70370 snap) (M.t70369 snap) N70371 N70369 in V70366.
 have N70366:Store.acc 70366%num s=[::true] := V70366.
 have A64982:=S.nodes snap _ _ (M.member lo_module_0_stmt_32575 ltac:(do 79 right;by left)).
 have [_ V64982]:=node_legacy _ _ _ _ _ _ _ A64982 Logic.eq_refl.
 rewrite value_mux !value_ref in V64982. cbn [LoFirrtl.type_of_fexpr] in V64982.
 rewrite (M.t70367 snap) (M.t70366 snap) N70368 N70366 in V64982.
 have N64982:Store.acc 64982%num s=[::true] := V64982.
 by rewrite /active N64982.
Qed.
Lemma a64956 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 64957%num s)=[::false] ->
 active s 64956%num=true.
Proof.
 move=> Cbit Least.
 have A70401:=S.nodes snap _ _ (M.member lo_module_0_stmt_32535 ltac:(do 80 right;by left)).
 have V70401:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70401. rewrite Cbit in V70401.
 have A70397:=S.nodes snap _ _ (M.member lo_module_0_stmt_32546 ltac:(do 89 right;by left)).
 have V70397:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70397. rewrite Least in V70397.
 have A70396:=S.nodes snap _ _ (M.member lo_module_0_stmt_32536 ltac:(do 81 right;by left)).
 have [_ V70396]:=node_legacy _ _ _ _ _ _ _ A70396 Logic.eq_refl.
 rewrite value_mux !value_ref V70401 in V70396.
 have N70396:Store.acc 70396%num s=[::false;false;false;false;true;false] := V70396.
 have A70388:=S.nodes snap _ _ (M.member lo_module_0_stmt_32537 ltac:(do 82 right;by left)).
 have [_ V70388]:=node_legacy _ _ _ _ _ _ _ A70388 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70388. cbn [LoFirrtl.type_of_fexpr] in V70388.
 rewrite (M.t70396 snap) N70396 in V70388.
 have N70388:Store.acc 70388%num s=[::false] := V70388.
 have A70391:=S.nodes snap _ _ (M.member lo_module_0_stmt_32542 ltac:(do 85 right;by left)).
 have [_ V70391]:=node_legacy _ _ _ _ _ _ _ A70391 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70391. cbn [LoFirrtl.type_of_fexpr] in V70391.
 rewrite (M.t70396 snap) N70396 in V70391.
 have N70391:Store.acc 70391%num s=[::false] := V70391.
 have A70394:=S.nodes snap _ _ (M.member lo_module_0_stmt_32545 ltac:(do 88 right;by left)).
 have [_ V70394]:=node_legacy _ _ _ _ _ _ _ A70394 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70394. cbn [LoFirrtl.type_of_fexpr] in V70394.
 rewrite (M.t70396 snap) N70396 in V70394.
 have N70394:Store.acc 70394%num s=[::true] := V70394.
 have A70393:=S.nodes snap _ _ (M.member lo_module_0_stmt_32547 ltac:(do 90 right;by left)).
 have [_ V70393]:=node_legacy _ _ _ _ _ _ _ A70393 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70393. cbn [LoFirrtl.type_of_fexpr] in V70393.
 rewrite (M.t70397 snap) V70397 in V70393.
 have N70393:Store.acc 70393%num s=[::true] := V70393.
 have A70389:=S.nodes snap _ _ (M.member lo_module_0_stmt_32550 ltac:(do 93 right;by left)).
 have [_ V70389]:=node_legacy _ _ _ _ _ _ _ A70389 Logic.eq_refl.
 rewrite value_mux !value_ref in V70389. cbn [LoFirrtl.type_of_fexpr] in V70389.
 rewrite (M.t70393 snap) (M.t70392 snap) N70394 N70393 in V70389.
 have N70389:Store.acc 70389%num s=[::true] := V70389.
 have A70386:=S.nodes snap _ _ (M.member lo_module_0_stmt_32551 ltac:(do 94 right;by left)).
 have [_ V70386]:=node_legacy _ _ _ _ _ _ _ A70386 Logic.eq_refl.
 rewrite value_mux !value_ref in V70386. cbn [LoFirrtl.type_of_fexpr] in V70386.
 rewrite (M.t70390 snap) (M.t70389 snap) N70391 N70389 in V70386.
 have N70386:Store.acc 70386%num s=[::true] := V70386.
 have A64956:=S.nodes snap _ _ (M.member lo_module_0_stmt_32552 ltac:(do 95 right;by left)).
 have [_ V64956]:=node_legacy _ _ _ _ _ _ _ A64956 Logic.eq_refl.
 rewrite value_mux !value_ref in V64956. cbn [LoFirrtl.type_of_fexpr] in V64956.
 rewrite (M.t70387 snap) (M.t70386 snap) N70388 N70386 in V64956.
 have N64956:Store.acc 64956%num s=[::true] := V64956.
 by rewrite /active N64956.
Qed.
Lemma a64930 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 64931%num s)=[::false] ->
 active s 64930%num=true.
Proof.
 move=> Cbit Least.
 have A70421:=S.nodes snap _ _ (M.member lo_module_0_stmt_32512 ltac:(do 96 right;by left)).
 have V70421:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70421. rewrite Cbit in V70421.
 have A70417:=S.nodes snap _ _ (M.member lo_module_0_stmt_32523 ltac:(do 105 right;by left)).
 have V70417:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70417. rewrite Least in V70417.
 have A70416:=S.nodes snap _ _ (M.member lo_module_0_stmt_32513 ltac:(do 97 right;by left)).
 have [_ V70416]:=node_legacy _ _ _ _ _ _ _ A70416 Logic.eq_refl.
 rewrite value_mux !value_ref V70421 in V70416.
 have N70416:Store.acc 70416%num s=[::false;false;false;false;true;false] := V70416.
 have A70408:=S.nodes snap _ _ (M.member lo_module_0_stmt_32514 ltac:(do 98 right;by left)).
 have [_ V70408]:=node_legacy _ _ _ _ _ _ _ A70408 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70408. cbn [LoFirrtl.type_of_fexpr] in V70408.
 rewrite (M.t70416 snap) N70416 in V70408.
 have N70408:Store.acc 70408%num s=[::false] := V70408.
 have A70411:=S.nodes snap _ _ (M.member lo_module_0_stmt_32519 ltac:(do 101 right;by left)).
 have [_ V70411]:=node_legacy _ _ _ _ _ _ _ A70411 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70411. cbn [LoFirrtl.type_of_fexpr] in V70411.
 rewrite (M.t70416 snap) N70416 in V70411.
 have N70411:Store.acc 70411%num s=[::false] := V70411.
 have A70414:=S.nodes snap _ _ (M.member lo_module_0_stmt_32522 ltac:(do 104 right;by left)).
 have [_ V70414]:=node_legacy _ _ _ _ _ _ _ A70414 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70414. cbn [LoFirrtl.type_of_fexpr] in V70414.
 rewrite (M.t70416 snap) N70416 in V70414.
 have N70414:Store.acc 70414%num s=[::true] := V70414.
 have A70413:=S.nodes snap _ _ (M.member lo_module_0_stmt_32524 ltac:(do 106 right;by left)).
 have [_ V70413]:=node_legacy _ _ _ _ _ _ _ A70413 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70413. cbn [LoFirrtl.type_of_fexpr] in V70413.
 rewrite (M.t70417 snap) V70417 in V70413.
 have N70413:Store.acc 70413%num s=[::true] := V70413.
 have A70409:=S.nodes snap _ _ (M.member lo_module_0_stmt_32527 ltac:(do 109 right;by left)).
 have [_ V70409]:=node_legacy _ _ _ _ _ _ _ A70409 Logic.eq_refl.
 rewrite value_mux !value_ref in V70409. cbn [LoFirrtl.type_of_fexpr] in V70409.
 rewrite (M.t70413 snap) (M.t70412 snap) N70414 N70413 in V70409.
 have N70409:Store.acc 70409%num s=[::true] := V70409.
 have A70406:=S.nodes snap _ _ (M.member lo_module_0_stmt_32528 ltac:(do 110 right;by left)).
 have [_ V70406]:=node_legacy _ _ _ _ _ _ _ A70406 Logic.eq_refl.
 rewrite value_mux !value_ref in V70406. cbn [LoFirrtl.type_of_fexpr] in V70406.
 rewrite (M.t70410 snap) (M.t70409 snap) N70411 N70409 in V70406.
 have N70406:Store.acc 70406%num s=[::true] := V70406.
 have A64930:=S.nodes snap _ _ (M.member lo_module_0_stmt_32529 ltac:(do 111 right;by left)).
 have [_ V64930]:=node_legacy _ _ _ _ _ _ _ A64930 Logic.eq_refl.
 rewrite value_mux !value_ref in V64930. cbn [LoFirrtl.type_of_fexpr] in V64930.
 rewrite (M.t70407 snap) (M.t70406 snap) N70408 N70406 in V64930.
 have N64930:Store.acc 64930%num s=[::true] := V64930.
 by rewrite /active N64930.
Qed.
Lemma a64904 :
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 extract 0 0 (Store.acc 64905%num s)=[::false] ->
 active s 64904%num=true.
Proof.
 move=> Cbit Least.
 have A70439:=S.nodes snap _ _ (M.member lo_module_0_stmt_32490 ltac:(do 112 right;by left)).
 have V70439:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70439. rewrite Cbit in V70439.
 have A70435:=S.nodes snap _ _ (M.member lo_module_0_stmt_32502 ltac:(do 121 right;by left)).
 have V70435:=FixedCSRCommon.FixedCSRCommon.slice _ _ _ _ _ _ _ _ A70435. rewrite Least in V70435.
 have A70434:=S.nodes snap _ _ (M.member lo_module_0_stmt_32491 ltac:(do 113 right;by left)).
 have [_ V70434]:=node_legacy _ _ _ _ _ _ _ A70434 Logic.eq_refl.
 rewrite value_mux !value_ref V70439 in V70434.
 have N70434:Store.acc 70434%num s=[::false;false;false;false;true;false] := V70434.
 have A70426:=S.nodes snap _ _ (M.member lo_module_0_stmt_32492 ltac:(do 114 right;by left)).
 have [_ V70426]:=node_legacy _ _ _ _ _ _ _ A70426 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70426. cbn [LoFirrtl.type_of_fexpr] in V70426.
 rewrite (M.t70434 snap) N70434 in V70426.
 have N70426:Store.acc 70426%num s=[::false] := V70426.
 have A70429:=S.nodes snap _ _ (M.member lo_module_0_stmt_32498 ltac:(do 117 right;by left)).
 have [_ V70429]:=node_legacy _ _ _ _ _ _ _ A70429 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70429. cbn [LoFirrtl.type_of_fexpr] in V70429.
 rewrite (M.t70434 snap) N70434 in V70429.
 have N70429:Store.acc 70429%num s=[::false] := V70429.
 have A70432:=S.nodes snap _ _ (M.member lo_module_0_stmt_32501 ltac:(do 120 right;by left)).
 have [_ V70432]:=node_legacy _ _ _ _ _ _ _ A70432 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70432. cbn [LoFirrtl.type_of_fexpr] in V70432.
 rewrite (M.t70434 snap) N70434 in V70432.
 have N70432:Store.acc 70432%num s=[::true] := V70432.
 have A70431:=S.nodes snap _ _ (M.member lo_module_0_stmt_32503 ltac:(do 122 right;by left)).
 have [_ V70431]:=node_legacy _ _ _ _ _ _ _ A70431 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V70431. cbn [LoFirrtl.type_of_fexpr] in V70431.
 rewrite (M.t70435 snap) V70435 in V70431.
 have N70431:Store.acc 70431%num s=[::true] := V70431.
 have A70427:=S.nodes snap _ _ (M.member lo_module_0_stmt_32506 ltac:(do 125 right;by left)).
 have [_ V70427]:=node_legacy _ _ _ _ _ _ _ A70427 Logic.eq_refl.
 rewrite value_mux !value_ref in V70427. cbn [LoFirrtl.type_of_fexpr] in V70427.
 rewrite (M.t70431 snap) (M.t70430 snap) N70432 N70431 in V70427.
 have N70427:Store.acc 70427%num s=[::true] := V70427.
 have A70424:=S.nodes snap _ _ (M.member lo_module_0_stmt_32507 ltac:(do 126 right;by left)).
 have [_ V70424]:=node_legacy _ _ _ _ _ _ _ A70424 Logic.eq_refl.
 rewrite value_mux !value_ref in V70424. cbn [LoFirrtl.type_of_fexpr] in V70424.
 rewrite (M.t70428 snap) (M.t70427 snap) N70429 N70427 in V70424.
 have N70424:Store.acc 70424%num s=[::true] := V70424.
 have A64904:=S.nodes snap _ _ (M.member lo_module_0_stmt_32508 ltac:(do 127 right;by left)).
 have [_ V64904]:=node_legacy _ _ _ _ _ _ _ A64904 Logic.eq_refl.
 rewrite value_mux !value_ref in V64904. cbn [LoFirrtl.type_of_fexpr] in V64904.
 rewrite (M.t70425 snap) (M.t70424 snap) N70426 N70424 in V64904.
 have N64904:Store.acc 64904%num s=[::true] := V64904.
 by rewrite /active N64904.
Qed.
End Runtime.
Print Assumptions a65265.
End CSRPortAlignTargets.
