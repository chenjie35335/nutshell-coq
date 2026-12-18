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
Module CSRPortAlignSum.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData.
Module Req:=MemoryDataRequest.MemoryDataRequest.
Definition loc:= [::27387;32643;32625;32604;32583;32562;32539;32516;32495;32642;32624;32603;32582;32561;32538;32515;32494].
Definition ops:= [::lo_module_0_stmt_27387;lo_module_0_stmt_32643;lo_module_0_stmt_32625;lo_module_0_stmt_32604;lo_module_0_stmt_32583;lo_module_0_stmt_32562;lo_module_0_stmt_32539;lo_module_0_stmt_32516;lo_module_0_stmt_32495;lo_module_0_stmt_32642;lo_module_0_stmt_32624;lo_module_0_stmt_32603;lo_module_0_stmt_32582;lo_module_0_stmt_32561;lo_module_0_stmt_32538;lo_module_0_stmt_32515;lo_module_0_stmt_32494].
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
Definition target := C.fit (Fuint 64) (LoFirrtl.addB_ext (Store.acc 19147%num s) (Store.acc 52564%num s)).
Lemma width:TE.vtyp 52564%num te=Fuint 64.
Proof.
 have [_ [_ [B _]]]:=RFJointImmValue.lens.
 have T:=RFImmediateWidths.widths snap _ _ B.
 have [A _]:=S.nodes snap _ _ (member lo_module_0_stmt_27387 ltac:(by left)).
 change (TE.vtyp 52564%num te=TE.vtyp 74839%num te) in A. exact (Logic.eq_trans A T).
Qed.
Lemma n65266:Store.acc 65266%num s=target.
Proof.
 have Base:=PCPortTypes.PCPortTypes.typed snap 19147%num ltac:(do 4 right;by left).
 have [Ta A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32642 ltac:(do 9 right;by left))) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32643 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base width in A. rewrite Base width in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 rewrite W A /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma jalr:extract 0 0 (Store.acc 65117%num s)=[::false].
Proof.
 have [Ta _]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32624 ltac:(do 10 right;by left))) Logic.eq_refl.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32625 ltac:(do 2 right;by left))) Logic.eq_refl.
 change (TE.vtyp 70325%num te=Fuint 63) in Ta.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite Ta in V.
 change (Store.acc 65117%num s=C.fit (Fuint 64) (false :: Store.acc 70325%num s)) in V.
 by rewrite V -(@low_as_extract 1 _ Logic.eq_refl) fit_uint_low (low_low _ (Logic.eq_refl true:1<=64)) low_cons low0.
Qed.
Lemma n65033:Store.acc 65033%num s=target.
Proof.
 have Base:=PCPortTypes.PCPortTypes.typed snap 19147%num ltac:(do 4 right;by left).
 have [Ta A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32603 ltac:(do 11 right;by left))) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32604 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base width in A. rewrite Base width in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 rewrite W A /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma n65009:Store.acc 65009%num s=target.
Proof.
 have Base:=PCPortTypes.PCPortTypes.typed snap 19147%num ltac:(do 4 right;by left).
 have [Ta A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32582 ltac:(do 12 right;by left))) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32583 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base width in A. rewrite Base width in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 rewrite W A /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma n64983:Store.acc 64983%num s=target.
Proof.
 have Base:=PCPortTypes.PCPortTypes.typed snap 19147%num ltac:(do 4 right;by left).
 have [Ta A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32561 ltac:(do 13 right;by left))) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32562 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base width in A. rewrite Base width in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 rewrite W A /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma n64957:Store.acc 64957%num s=target.
Proof.
 have Base:=PCPortTypes.PCPortTypes.typed snap 19147%num ltac:(do 4 right;by left).
 have [Ta A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32538 ltac:(do 14 right;by left))) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32539 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base width in A. rewrite Base width in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 rewrite W A /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma n64931:Store.acc 64931%num s=target.
Proof.
 have Base:=PCPortTypes.PCPortTypes.typed snap 19147%num ltac:(do 4 right;by left).
 have [Ta A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32515 ltac:(do 15 right;by left))) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32516 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base width in A. rewrite Base width in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 rewrite W A /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma n64905:Store.acc 64905%num s=target.
Proof.
 have Base:=PCPortTypes.PCPortTypes.typed snap 19147%num ltac:(do 4 right;by left).
 have [Ta A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32494 ltac:(do 16 right;by left))) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32495 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base width in A. rewrite Base width in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 rewrite W A /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
End Snap.
Print Assumptions jalr.
Print Assumptions n65266.
End CSRPortAlignSum.
