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
From NutFixed Require Import CSRPortData CSRPortDecode CSRPortFaultTypes CSRPortFaultWiring CSRPortFaultMath CSRPortTrapPulse.
Module CSRPortFaultSelect.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortFaultWiring.CSRPortFaultWiring
 CSRPortFaultTypes.CSRPortFaultTypes CSRPortFaultMath.CSRPortFaultMath.
Definition page x:=(active x 76015%num && active x 76041%num || active x 75988%num || active x 75987%num).
Definition mis x:=(active x 76025%num || active x 76022%num).
Lemma shape x:size x = 1 -> x=[::~~is_zero x].
Proof. by destruct x as [|[|][|u us]]. Qed.
Definition loc:= [::20420;20418;20744;20958;20959;20960;20961;20962;20963].
Definition ops:= [::lo_module_0_stmt_20420;lo_module_0_stmt_20418;lo_module_0_stmt_20744;lo_module_0_stmt_20958;lo_module_0_stmt_20959;lo_module_0_stmt_20960;lo_module_0_stmt_20961;lo_module_0_stmt_20962;lo_module_0_stmt_20963].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Lemma w75987: chain S.table S.base regs 1 75987%num 8341%num [::23589].
Proof. vm_compute;reflexivity. Qed.
Lemma w75988: chain S.table S.base regs 1 75988%num 8342%num [::23588].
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
Lemma l75987:size (Store.acc 75987%num s) = 1.
Proof. by rewrite (path_value snap _ _ _ _ w75987) fit_uint_low size_low. Qed.
Lemma l75988:size (Store.acc 75988%num s) = 1.
Proof. by rewrite (path_value snap _ _ _ _ w75988) fit_uint_low size_low. Qed.
Lemma select :
 active s 78833%num=page s /\ active s 78813%num=mis s /\
 active s 78022%num=(~~ (page s || mis s) || CSRPortTrapPulse.CSRPortTrapPulse.irq s).
Proof.
 have [T78342 V78342]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20420 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite value_ref in V78342. cbn [LoFirrtl.type_of_fexpr] in V78342. rewrite (t75987 snap) in V78342.
 have [T78344 V78344]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20418 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite value_ref in V78344. cbn [LoFirrtl.type_of_fexpr] in V78344. rewrite (t75988 snap) in V78344.
 have [T77856 V77856]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20744 ltac:(do 2 right;by left))) Logic.eq_refl.
 change (TE.vtyp 77856%num te=Fuint 1) in T77856.
 change (Store.acc 77856%num s=C.fit (Fuint 1) [::CSRPortTrapPulse.CSRPortTrapPulse.irq s]) in V77856.
 have [T78343 V78343]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20958 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V78343. cbn [LoFirrtl.type_of_fexpr] in T78343,V78343.
 rewrite (t78345 snap) (t78344 snap) in T78343 V78343.
 change (TE.vtyp 78343%num te=Fuint 1) in T78343.
 have [T78341 V78341]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20959 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V78341. cbn [LoFirrtl.type_of_fexpr] in T78341,V78341.
 rewrite T78343 (t78342 snap) in T78341 V78341.
 change (TE.vtyp 78341%num te=Fuint 1) in T78341.
 have [T78339 V78339]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20960 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V78339. cbn [LoFirrtl.type_of_fexpr] in T78339,V78339.
 rewrite T78341 (t78340 snap) in T78339 V78339.
 change (TE.vtyp 78339%num te=Fuint 1) in T78339.
 have [T78337 V78337]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20961 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V78337. cbn [LoFirrtl.type_of_fexpr] in T78337,V78337.
 rewrite T78339 (t78338 snap) in T78337 V78337.
 change (TE.vtyp 78337%num te=Fuint 1) in T78337.
 have [T78336 V78336]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20962 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V78336. cbn [LoFirrtl.type_of_fexpr] in T78336,V78336.
 rewrite T78337 in T78336 V78336.
 change (TE.vtyp 78336%num te=Fuint 1) in T78336.
 have [T78022 V78022]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20963 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V78022. cbn [LoFirrtl.type_of_fexpr] in T78022,V78022.
 rewrite T78336 T77856 in T78022 V78022.
 change (TE.vtyp 78022%num te=Fuint 1) in T78022.
 rewrite /page /mis /active (n78833 snap) (n78868 snap) (n78813 snap)
   V78022 V78336 V78337 V78339 V78341 V78343 V77856
   (n78345 snap) (n78869 snap) V78344 V78342 (n78340 snap) (n78338 snap).
 have E76015:=shape _ (l76015 snap). rewrite E76015.
 have E76041:=shape _ (l76041 snap). rewrite E76041.
 have E75988:=shape _ l75988. rewrite E75988.
 have E75987:=shape _ l75987. rewrite E75987.
 have E76025:=shape _ (l76025 snap). rewrite E76025.
 have E76022:=shape _ (l76022 snap). rewrite E76022.
 by case:(is_zero (Store.acc 76015%num s));case:(is_zero (Store.acc 76041%num s));case:(is_zero (Store.acc 75988%num s));case:(is_zero (Store.acc 75987%num s));case:(is_zero (Store.acc 76025%num s));case:(is_zero (Store.acc 76022%num s));case:(CSRPortTrapPulse.CSRPortTrapPulse.irq s).
Qed.
End Snap.
Print Assumptions select.
End CSRPortFaultSelect.
