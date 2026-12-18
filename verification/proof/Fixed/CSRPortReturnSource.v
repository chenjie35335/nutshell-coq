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
From NutFixed Require Import CSRPortData PCPortTypes RFPortJointImmWidths RFPortJointImmValue.
From NutFixed Require Import FixedCSRCommon CSRPortSepcTypes FixedCSRSelect CSRPortAlternate.
Module CSRPortReturnSource.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition loc:=[::59479;59478;59474;59469;59464;59460;59455;59450;59480].
Definition ops:=[::lo_module_0_stmt_59479;lo_module_0_stmt_59478;lo_module_0_stmt_59474;lo_module_0_stmt_59469;lo_module_0_stmt_59464;lo_module_0_stmt_59460;lo_module_0_stmt_59455;lo_module_0_stmt_59450;lo_module_0_stmt_59480].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma quiet f: active s 45344%num=true -> Store.acc (FixedCSRSelect.FixedCSRSelect.op f) s=[::false].
Proof.
 move=> On. rewrite (FixedCSRSelect.FixedCSRSelect.actual snap f).
 case E:(FixedCSRSelect.FixedCSRSelect.active s f);last reflexivity.
 have [_ [_ [_ [_ [_ [_ [_ [_ [Quiet _]]]]]]]]]:=CSRPortAlternate.CSRPortAlternate.closed snap _ E.
 by rewrite /active Quiet in On.
Qed.
Theorem sepc : active s 11610%num=true -> active s 19315%num=false -> active s 45344%num=true ->
 Store.acc 13541%num s = C.fit (Fuint 64) (Store.acc 21041%num s).
Proof.
 move=> Live Good On.
 have L:is_zero (Store.acc 11610%num s)=false:=negbTE Live.
 have G:is_zero (Store.acc 19315%num s)=true by move:Good;rewrite /active;case:(is_zero _).
 have T21041:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 21041%num ltac:(do 0 right;by left).
 have T45359:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45359%num ltac:(do 1 right;by left).
 have T45360:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45360%num ltac:(do 2 right;by left).
 have T45361:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45361%num ltac:(do 3 right;by left).
 have T45364:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45364%num ltac:(do 4 right;by left).
 have T45365:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45365%num ltac:(do 5 right;by left).
 have T45370:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45370%num ltac:(do 6 right;by left).
 have T45371:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45371%num ltac:(do 7 right;by left).
 have T45376:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45376%num ltac:(do 8 right;by left).
 have T45377:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45377%num ltac:(do 9 right;by left).
 have T45381:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45381%num ltac:(do 10 right;by left).
 have T45382:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45382%num ltac:(do 11 right;by left).
 have T45387:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45387%num ltac:(do 12 right;by left).
 have T45388:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45388%num ltac:(do 13 right;by left).
 have T45393:=CSRPortSepcTypes.CSRPortSepcTypes.typed snap 45393%num ltac:(do 14 right;by left).
 have [_ V45358]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59479 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 11610%num) (@Eref VarOrder.T 45359%num) (@Eref VarOrder.T 21041%num) s te T45359 T21041) !value_ref in V45358.
 cbn [LoFirrtl.type_of_fexpr] in V45358. rewrite T45359 T21041 in V45358.
 change (Store.acc 45358%num s=C.fit (Fuint 64) (if is_zero (Store.acc 11610%num s) then Store.acc 21041%num s else Store.acc 45359%num s)) in V45358.
 have [_ V45359]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59478 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 19315%num) (@Eref VarOrder.T 45361%num) (@Eref VarOrder.T 45360%num) s te T45361 T45360) !value_ref in V45359.
 cbn [LoFirrtl.type_of_fexpr] in V45359. rewrite T45361 T45360 in V45359.
 change (Store.acc 45359%num s=C.fit (Fuint 64) (if is_zero (Store.acc 19315%num s) then Store.acc 45360%num s else Store.acc 45361%num s)) in V45359.
 have [_ V45360]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59474 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 19553%num) (@Eref VarOrder.T 45365%num) (@Eref VarOrder.T 45364%num) s te T45365 T45364) !value_ref in V45360.
 cbn [LoFirrtl.type_of_fexpr] in V45360. rewrite T45365 T45364 in V45360.
 change (Store.acc 45360%num s=C.fit (Fuint 64) (if is_zero (Store.acc 19553%num s) then Store.acc 45364%num s else Store.acc 45365%num s)) in V45360.
 have [_ V45364]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59469 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 21887%num) (@Eref VarOrder.T 45371%num) (@Eref VarOrder.T 45370%num) s te T45371 T45370) !value_ref in V45364.
 cbn [LoFirrtl.type_of_fexpr] in V45364. rewrite T45371 T45370 in V45364.
 change (Store.acc 45364%num s=C.fit (Fuint 64) (if is_zero (Store.acc 21887%num s) then Store.acc 45370%num s else Store.acc 45371%num s)) in V45364.
 have [_ V45370]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59464 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 24051%num) (@Eref VarOrder.T 45377%num) (@Eref VarOrder.T 45376%num) s te T45377 T45376) !value_ref in V45370.
 cbn [LoFirrtl.type_of_fexpr] in V45370. rewrite T45377 T45376 in V45370.
 change (Store.acc 45370%num s=C.fit (Fuint 64) (if is_zero (Store.acc 24051%num s) then Store.acc 45376%num s else Store.acc 45377%num s)) in V45370.
 have [_ V45376]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59460 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 26247%num) (@Eref VarOrder.T 45382%num) (@Eref VarOrder.T 45381%num) s te T45382 T45381) !value_ref in V45376.
 cbn [LoFirrtl.type_of_fexpr] in V45376. rewrite T45382 T45381 in V45376.
 change (Store.acc 45376%num s=C.fit (Fuint 64) (if is_zero (Store.acc 26247%num s) then Store.acc 45381%num s else Store.acc 45382%num s)) in V45376.
 have [_ V45381]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59455 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 28418%num) (@Eref VarOrder.T 45388%num) (@Eref VarOrder.T 45387%num) s te T45388 T45387) !value_ref in V45381.
 cbn [LoFirrtl.type_of_fexpr] in V45381. rewrite T45388 T45387 in V45381.
 change (Store.acc 45381%num s=C.fit (Fuint 64) (if is_zero (Store.acc 28418%num s) then Store.acc 45387%num s else Store.acc 45388%num s)) in V45381.
 have [_ V45387]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59450 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 30588%num) (@Eref VarOrder.T 45393%num) (@Eref VarOrder.T 21041%num) s te T45393 T21041) !value_ref in V45387.
 cbn [LoFirrtl.type_of_fexpr] in V45387. rewrite T45393 T21041 in V45387.
 change (Store.acc 45387%num s=C.fit (Fuint 64) (if is_zero (Store.acc 30588%num s) then Store.acc 21041%num s else Store.acc 45393%num s)) in V45387.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59480 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 have T:=proj1 (S.nodes snap _ _ (member lo_module_0_stmt_59479 ltac:(by left))).
 cbn [LoFirrtl.type_of_fexpr] in T. rewrite T45359 T21041 in T.
 change (TE.vtyp 45358%num te=Fuint 64) in T. rewrite T in V.
 have A19553:Store.acc 19553%num s=[::false]:=quiet FixedCSRCommon.FixedCSRCommon.RCI On.
 have A21887:Store.acc 21887%num s=[::false]:=quiet FixedCSRCommon.FixedCSRCommon.RSI On.
 have A24051:Store.acc 24051%num s=[::false]:=quiet FixedCSRCommon.FixedCSRCommon.RWI On.
 have A26247:Store.acc 26247%num s=[::false]:=quiet FixedCSRCommon.FixedCSRCommon.RC On.
 have A28418:Store.acc 28418%num s=[::false]:=quiet FixedCSRCommon.FixedCSRCommon.RS On.
 have A30588:Store.acc 30588%num s=[::false]:=quiet FixedCSRCommon.FixedCSRCommon.RW On.
 rewrite V V45358 L V45359 G V45360 A19553 V45364 A21887 V45370 A24051 V45376 A26247 V45381 A28418 V45387 A30588.
 by rewrite !fit_idempotent.
Qed.
End Snap.
Print Assumptions sepc.
End CSRPortReturnSource.
