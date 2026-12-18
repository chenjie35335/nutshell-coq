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
From NutFixed Require Import CSRPortData.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require ForwardNodes.
Module CSRPortPendingInputs.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead.
Definition checked :=
 hit 78809%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79548%num (@Eref VarOrder.T (78809%num)) &&
 hit 79549%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79547%num (@Eref VarOrder.T (79549%num)) &&
 hit 79545%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79548%num)) (@Eref VarOrder.T (79547%num))) &&
 hit 79546%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79544%num (@Eref VarOrder.T (79546%num)) &&
 hit 79543%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79545%num)) (@Eref VarOrder.T (79544%num))) &&
 hit 79556%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79554%num (@Eref VarOrder.T (79556%num)) &&
 hit 79555%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79553%num (@Eref VarOrder.T (79555%num)) &&
 hit 79551%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79554%num)) (@Eref VarOrder.T (79553%num))) &&
 hit 79552%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79550%num (@Eref VarOrder.T (79552%num)) &&
 hit 79542%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79551%num)) (@Eref VarOrder.T (79550%num))) &&
 hit 79541%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79543%num)) (@Eref VarOrder.T (79542%num))) &&
 hit 79565%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79563%num (@Eref VarOrder.T (79565%num)) &&
 hit 79564%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79562%num (@Eref VarOrder.T (79564%num)) &&
 hit 79560%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79563%num)) (@Eref VarOrder.T (79562%num))) &&
 hit 79561%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79559%num (@Eref VarOrder.T (79561%num)) &&
 hit 79558%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79560%num)) (@Eref VarOrder.T (79559%num))) &&
 hit 79572%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79570%num (@Eref VarOrder.T (79572%num)) &&
 hit 79571%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79569%num (@Eref VarOrder.T (79571%num)) &&
 hit 79567%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79570%num)) (@Eref VarOrder.T (79569%num))) &&
 hit 79568%num (@Econst VarOrder.T (Fuint 1) [:: false]) &&
 hit 79566%num (@Eref VarOrder.T (79568%num)) &&
 hit 79557%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79567%num)) (@Eref VarOrder.T (79566%num))) &&
 hit 79540%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79558%num)) (@Eref VarOrder.T (79557%num))) &&
 hit 79539%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79541%num)) (@Eref VarOrder.T (79540%num))) &&
 hit 79538%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79539%num)) (@Eref VarOrder.T (76587%num))) &&
 hit 79537%num (@Eprim_unop VarOrder.T (Uextr 11 0) (@Eref VarOrder.T (79538%num))).
Lemma bound: checked=true.
Proof. vm_compute;reflexivity. Qed.
Lemma typed:check_wire S.table S.base 76587%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma or_empty n : orB (zeros n) [::]=zeros n.
Proof.
 elim:n=>[|n IH];first reflexivity.
 rewrite -zeros_cons /orB /lift0 lift_cons_nil.
 exact (f_equal (cons false) IH).
Qed.
Lemma restricted n bs: low n (orB (zeros n) bs)=low n bs.
Proof.
 elim:n bs=>[bs|n IH [|b bs]];first by rewrite !low0.
 - by rewrite or_empty low_zeros low_nil.
 - by rewrite -zeros_cons orB_cons !low_cons IH.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp ForwardNodes.ForwardNodes.dictionary.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma actual:
 TE.vtyp 79537%num te=Fuint 12 /\
 Store.acc 79537%num s=low 12 (Store.acc 76587%num s).
Proof.
 have T76587:=wire snap _ _ typed.
 have Hits:=bound. unfold checked in Hits.
 have [Tail79537 H79537]:=andP Hits. clear Hits. rename Tail79537 into Hits.
 have [Tail79538 H79538]:=andP Hits. clear Hits. rename Tail79538 into Hits.
 have [Tail79539 H79539]:=andP Hits. clear Hits. rename Tail79539 into Hits.
 have [Tail79540 H79540]:=andP Hits. clear Hits. rename Tail79540 into Hits.
 have [Tail79557 H79557]:=andP Hits. clear Hits. rename Tail79557 into Hits.
 have [Tail79566 H79566]:=andP Hits. clear Hits. rename Tail79566 into Hits.
 have [Tail79568 H79568]:=andP Hits. clear Hits. rename Tail79568 into Hits.
 have [Tail79567 H79567]:=andP Hits. clear Hits. rename Tail79567 into Hits.
 have [Tail79569 H79569]:=andP Hits. clear Hits. rename Tail79569 into Hits.
 have [Tail79571 H79571]:=andP Hits. clear Hits. rename Tail79571 into Hits.
 have [Tail79570 H79570]:=andP Hits. clear Hits. rename Tail79570 into Hits.
 have [Tail79572 H79572]:=andP Hits. clear Hits. rename Tail79572 into Hits.
 have [Tail79558 H79558]:=andP Hits. clear Hits. rename Tail79558 into Hits.
 have [Tail79559 H79559]:=andP Hits. clear Hits. rename Tail79559 into Hits.
 have [Tail79561 H79561]:=andP Hits. clear Hits. rename Tail79561 into Hits.
 have [Tail79560 H79560]:=andP Hits. clear Hits. rename Tail79560 into Hits.
 have [Tail79562 H79562]:=andP Hits. clear Hits. rename Tail79562 into Hits.
 have [Tail79564 H79564]:=andP Hits. clear Hits. rename Tail79564 into Hits.
 have [Tail79563 H79563]:=andP Hits. clear Hits. rename Tail79563 into Hits.
 have [Tail79565 H79565]:=andP Hits. clear Hits. rename Tail79565 into Hits.
 have [Tail79541 H79541]:=andP Hits. clear Hits. rename Tail79541 into Hits.
 have [Tail79542 H79542]:=andP Hits. clear Hits. rename Tail79542 into Hits.
 have [Tail79550 H79550]:=andP Hits. clear Hits. rename Tail79550 into Hits.
 have [Tail79552 H79552]:=andP Hits. clear Hits. rename Tail79552 into Hits.
 have [Tail79551 H79551]:=andP Hits. clear Hits. rename Tail79551 into Hits.
 have [Tail79553 H79553]:=andP Hits. clear Hits. rename Tail79553 into Hits.
 have [Tail79555 H79555]:=andP Hits. clear Hits. rename Tail79555 into Hits.
 have [Tail79554 H79554]:=andP Hits. clear Hits. rename Tail79554 into Hits.
 have [Tail79556 H79556]:=andP Hits. clear Hits. rename Tail79556 into Hits.
 have [Tail79543 H79543]:=andP Hits. clear Hits. rename Tail79543 into Hits.
 have [Tail79544 H79544]:=andP Hits. clear Hits. rename Tail79544 into Hits.
 have [Tail79546 H79546]:=andP Hits. clear Hits. rename Tail79546 into Hits.
 have [Tail79545 H79545]:=andP Hits. clear Hits. rename Tail79545 into Hits.
 have [Tail79547 H79547]:=andP Hits. clear Hits. rename Tail79547 into Hits.
 have [Tail79549 H79549]:=andP Hits. clear Hits. rename Tail79549 into Hits.
 have [Tail79548 H79548]:=andP Hits. clear Hits. rename Tail79548 into Hits.
 rename Hits into H78809.
 have [T78809 V78809]:=read snap _ _ H78809 Logic.eq_refl.
 have [T79548 V79548]:=read snap _ _ H79548 Logic.eq_refl.
 rewrite T.value_ref in V79548. cbn [E.type_of_fexpr] in T79548, V79548. rewrite T78809 in T79548 V79548.
 rewrite V78809 in V79548.
 have [T79549 V79549]:=read snap _ _ H79549 Logic.eq_refl.
 have [T79547 V79547]:=read snap _ _ H79547 Logic.eq_refl.
 rewrite T.value_ref in V79547. cbn [E.type_of_fexpr] in T79547, V79547. rewrite T79549 in T79547 V79547.
 rewrite V79549 in V79547.
 have [T79545 V79545]:=read snap _ _ H79545 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79545. cbn [E.type_of_fexpr] in T79545, V79545.
 rewrite T79548 T79547 in T79545 V79545.
 rewrite V79548 in V79545.
 rewrite V79547 in V79545.
 have [T79546 V79546]:=read snap _ _ H79546 Logic.eq_refl.
 have [T79544 V79544]:=read snap _ _ H79544 Logic.eq_refl.
 rewrite T.value_ref in V79544. cbn [E.type_of_fexpr] in T79544, V79544. rewrite T79546 in T79544 V79544.
 rewrite V79546 in V79544.
 have [T79543 V79543]:=read snap _ _ H79543 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79543. cbn [E.type_of_fexpr] in T79543, V79543.
 rewrite T79545 T79544 in T79543 V79543.
 rewrite V79545 in V79543.
 rewrite V79544 in V79543.
 have [T79556 V79556]:=read snap _ _ H79556 Logic.eq_refl.
 have [T79554 V79554]:=read snap _ _ H79554 Logic.eq_refl.
 rewrite T.value_ref in V79554. cbn [E.type_of_fexpr] in T79554, V79554. rewrite T79556 in T79554 V79554.
 rewrite V79556 in V79554.
 have [T79555 V79555]:=read snap _ _ H79555 Logic.eq_refl.
 have [T79553 V79553]:=read snap _ _ H79553 Logic.eq_refl.
 rewrite T.value_ref in V79553. cbn [E.type_of_fexpr] in T79553, V79553. rewrite T79555 in T79553 V79553.
 rewrite V79555 in V79553.
 have [T79551 V79551]:=read snap _ _ H79551 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79551. cbn [E.type_of_fexpr] in T79551, V79551.
 rewrite T79554 T79553 in T79551 V79551.
 rewrite V79554 in V79551.
 rewrite V79553 in V79551.
 have [T79552 V79552]:=read snap _ _ H79552 Logic.eq_refl.
 have [T79550 V79550]:=read snap _ _ H79550 Logic.eq_refl.
 rewrite T.value_ref in V79550. cbn [E.type_of_fexpr] in T79550, V79550. rewrite T79552 in T79550 V79550.
 rewrite V79552 in V79550.
 have [T79542 V79542]:=read snap _ _ H79542 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79542. cbn [E.type_of_fexpr] in T79542, V79542.
 rewrite T79551 T79550 in T79542 V79542.
 rewrite V79551 in V79542.
 rewrite V79550 in V79542.
 have [T79541 V79541]:=read snap _ _ H79541 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79541. cbn [E.type_of_fexpr] in T79541, V79541.
 rewrite T79543 T79542 in T79541 V79541.
 rewrite V79543 in V79541.
 rewrite V79542 in V79541.
 have [T79565 V79565]:=read snap _ _ H79565 Logic.eq_refl.
 have [T79563 V79563]:=read snap _ _ H79563 Logic.eq_refl.
 rewrite T.value_ref in V79563. cbn [E.type_of_fexpr] in T79563, V79563. rewrite T79565 in T79563 V79563.
 rewrite V79565 in V79563.
 have [T79564 V79564]:=read snap _ _ H79564 Logic.eq_refl.
 have [T79562 V79562]:=read snap _ _ H79562 Logic.eq_refl.
 rewrite T.value_ref in V79562. cbn [E.type_of_fexpr] in T79562, V79562. rewrite T79564 in T79562 V79562.
 rewrite V79564 in V79562.
 have [T79560 V79560]:=read snap _ _ H79560 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79560. cbn [E.type_of_fexpr] in T79560, V79560.
 rewrite T79563 T79562 in T79560 V79560.
 rewrite V79563 in V79560.
 rewrite V79562 in V79560.
 have [T79561 V79561]:=read snap _ _ H79561 Logic.eq_refl.
 have [T79559 V79559]:=read snap _ _ H79559 Logic.eq_refl.
 rewrite T.value_ref in V79559. cbn [E.type_of_fexpr] in T79559, V79559. rewrite T79561 in T79559 V79559.
 rewrite V79561 in V79559.
 have [T79558 V79558]:=read snap _ _ H79558 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79558. cbn [E.type_of_fexpr] in T79558, V79558.
 rewrite T79560 T79559 in T79558 V79558.
 rewrite V79560 in V79558.
 rewrite V79559 in V79558.
 have [T79572 V79572]:=read snap _ _ H79572 Logic.eq_refl.
 have [T79570 V79570]:=read snap _ _ H79570 Logic.eq_refl.
 rewrite T.value_ref in V79570. cbn [E.type_of_fexpr] in T79570, V79570. rewrite T79572 in T79570 V79570.
 rewrite V79572 in V79570.
 have [T79571 V79571]:=read snap _ _ H79571 Logic.eq_refl.
 have [T79569 V79569]:=read snap _ _ H79569 Logic.eq_refl.
 rewrite T.value_ref in V79569. cbn [E.type_of_fexpr] in T79569, V79569. rewrite T79571 in T79569 V79569.
 rewrite V79571 in V79569.
 have [T79567 V79567]:=read snap _ _ H79567 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79567. cbn [E.type_of_fexpr] in T79567, V79567.
 rewrite T79570 T79569 in T79567 V79567.
 rewrite V79570 in V79567.
 rewrite V79569 in V79567.
 have [T79568 V79568]:=read snap _ _ H79568 Logic.eq_refl.
 have [T79566 V79566]:=read snap _ _ H79566 Logic.eq_refl.
 rewrite T.value_ref in V79566. cbn [E.type_of_fexpr] in T79566, V79566. rewrite T79568 in T79566 V79566.
 rewrite V79568 in V79566.
 have [T79557 V79557]:=read snap _ _ H79557 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79557. cbn [E.type_of_fexpr] in T79557, V79557.
 rewrite T79567 T79566 in T79557 V79557.
 rewrite V79567 in V79557.
 rewrite V79566 in V79557.
 have [T79540 V79540]:=read snap _ _ H79540 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79540. cbn [E.type_of_fexpr] in T79540, V79540.
 rewrite T79558 T79557 in T79540 V79540.
 rewrite V79558 in V79540.
 rewrite V79557 in V79540.
 have [T79539 V79539]:=read snap _ _ H79539 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79539. cbn [E.type_of_fexpr] in T79539, V79539.
 rewrite T79541 T79540 in T79539 V79539.
 rewrite V79541 in V79539.
 rewrite V79540 in V79539.
 have [T79538 V79538]:=read snap _ _ H79538 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79538. cbn [E.type_of_fexpr] in T79538, V79538.
 rewrite T79539 T76587 in T79538 V79538.
 have [T79537 V79537]:=read snap _ _ H79537 Logic.eq_refl.
 change (Store.acc 79539%num s=zeros 12) in V79539.
 rewrite V79539 in V79538.
 change (Store.acc 79538%num s=C.fit (Fuint 64) (orB (zeros 64) (zext 0 (Store.acc 76587%num s)))) in V79538.
 rewrite zext0 dut_fit_uint_low restricted in V79538.
 split;first exact T79537.
 change (Store.acc 79537%num s=C.fit (Fuint 12) (extract 11 0 (Store.acc 79538%num s))) in V79537.
 rewrite V79537 V79538 dut_fit_at_width;last by rewrite size_extract.
 change (high 12 (low 12 (low 64 (Store.acc 76587%num s)))=low 12 (Store.acc 76587%num s)).
 rewrite low_low;last by done.
 have H:=high_size (low 12 (Store.acc 76587%num s)). by rewrite size_low in H.
Qed.
End Runtime.
Print Assumptions actual.
End CSRPortPendingInputs.
