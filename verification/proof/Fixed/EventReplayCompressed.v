From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutProof Require Import BooleanNodeZero OpcodeWordProjection.
From NutFixed Require Import CSRPortFrontendTypes RFPortJointBits.
From NutFixed Require Import RFPortJointReadTree.
From NutFixed Require Import RFPortJointReservedReference RFPortJointSignature.
Module EventReplayCompressed.
Import CSRRead RFJointBits RFJointReservedReference.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Definition field f word:=
 if f==70265%num then extract 12 5 word!=zeros 8 else
 if (f==74002%num) || (f==74006%num) then extract 6 2 word!=zeros 5 else
 let upper:=extract 6 2 word++extract 12 12 word!=zeros 6 in
 if f==73996%num then upper else
 if f==73983%num then (extract 11 7 word!=from_nat 5 2) && upper else
 extract 11 7 word!=zeros 5.
Definition nonzero n b:=C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint n) (Fuint 1) b [::false]).
Lemma small b:size b=5 ->nonzero 5 b=[::b!=zeros 5].
Proof. by case:b=>[|[] [|[] [|[] [|[] [|[] [|h t]]]]]]. Qed.
Lemma six b:size b=6 ->nonzero 6 b=[::b!=zeros 6].
Proof.
 move=> L. case E:(b==zeros 6);first by rewrite (eqP E).
 have NZ:b<>zeros 6 by move=> B;rewrite B eqxx in E.
 exact (fixed6 b L NZ).
Qed.
Lemma eight b:size b=8 ->nonzero 8 b=[::b!=zeros 8].
Proof.
 move=> L. case E:(b==zeros 8);first by rewrite (eqP E).
 have NZ:b<>zeros 8 by move=> B;rewrite B eqxx in E.
 exact (fixed8 b L NZ).
Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num s).
Lemma check y x n b: hit y (neq x) -> good te s x n b ->
 (nonzero n b=[::b!=zeros n]) ->good te s y 1 [::b!=zeros n].
Proof.
 move=> H [T [V Len]] E. have [Ty X]:=read snap y _ H Logic.eq_refl.
 split;first exact Ty. split;last reflexivity.
 unfold neq, bin, num in X. rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in X.
 cbn [L.type_of_fexpr ref] in X. rewrite T V in X. exact (Logic.eq_trans X E).
Qed.
Lemma different y x b:hit y (bin (Bcomp Bneq) (ref x) (num 2 [::false;true])) ->good te s x 5 b ->
 good te s y 1 [::b!=from_nat 5 2].
Proof.
 move=> H [T [V Len]]. have [Ty X]:=read snap y _ H Logic.eq_refl.
 split;first exact Ty. split;last reflexivity.
 unfold bin,num in X. rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in X.
 cbn [L.type_of_fexpr ref] in X. rewrite T V in X. rewrite X.
 case E:(b==from_nat 5 2);first by rewrite (eqP E).
 have NZ:b<>from_nat 5 2 by move=> B;rewrite B eqxx in E.
 exact (fixed5 b Len NZ).
Qed.
Lemma both x y z (a b:bool):hit x (bin Band (ref y) (ref z)) ->
 good te s y 1 [::a] ->good te s z 1 [::b] ->good te s x 1 [::a && b].
Proof.
 move=> H [T [V _]] [U [W _]]. have [Ty X]:=read snap _ _ H Logic.eq_refl.
 unfold bin in Ty,X. rewrite LoExpressionFacts.value_binary !T.value_ref in X.
 cbn [L.type_of_fexpr ref] in Ty,X. rewrite T U in Ty X.
 split;first exact Ty. split;last reflexivity. rewrite X V W. by destruct a,b.
Qed.
Theorem actual f:List.In f (73975%num::RFJointSignature.flags) ->lsb (Store.acc f s)=field f word.
Proof.
 have H73977:hit 73977%num (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V73977:=raw snap _ _ _ _ H73977.
 have H73975:hit 73975%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (73977%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V73975:=check _ _ _ _ H73975 V73977 (small _ (proj2 (proj2 V73977))).
 have H75507:hit 75507%num (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V75507:=raw snap _ _ _ _ H75507.
 have H75505:hit 75505%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75507%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V75505:=check _ _ _ _ H75505 V75507 (small _ (proj2 (proj2 V75507))).
 have H75456:hit 75456%num (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V75456:=raw snap _ _ _ _ H75456.
 have H75454:hit 75454%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75456%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V75454:=check _ _ _ _ H75454 V75456 (small _ (proj2 (proj2 V75456))).
 have H74008:hit 74008%num (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V74008:=raw snap _ _ _ _ H74008.
 have H74006:hit 74006%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (74008%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V74006:=check _ _ _ _ H74006 V74008 (small _ (proj2 (proj2 V74008))).
 have H74004:hit 74004%num (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V74004:=raw snap _ _ _ _ H74004.
 have H74002:hit 74002%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (74004%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V74002:=check _ _ _ _ H74002 V74004 (small _ (proj2 (proj2 V74004))).
 have H70267:hit 70267%num (@Eprim_unop VarOrder.T (Uextr 12 5) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V70267:=raw snap _ _ _ _ H70267.
 have H70265:hit 70265%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (70267%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V70265:=check _ _ _ _ H70265 V70267 (eight _ (proj2 (proj2 V70267))).
 have H74000:hit 74000%num (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V74000:=raw snap _ _ _ _ H74000.
 have H73999:hit 73999%num (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V73999:=raw snap _ _ _ _ H73999.
 have H73998:hit 73998%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (74000%num)) (@Eref VarOrder.T (73999%num))) by vm_compute;reflexivity.
 have V73998:=cat2 snap _ _ _ _ _ _ _ H73998 V74000 V73999.
 have H73996:hit 73996%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (73998%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V73996:=check _ _ _ _ H73996 V73998 (six _ (proj2 (proj2 V73998))).
 have H73994:hit 73994%num (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V73994:=raw snap _ _ _ _ H73994.
 have H73992:hit 73992%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (73994%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V73992:=check _ _ _ _ H73992 V73994 (small _ (proj2 (proj2 V73994))).
 have H73990:hit 73990%num (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V73990:=raw snap _ _ _ _ H73990.
 have H73986:hit 73986%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (73990%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true])) by vm_compute;reflexivity.
 have V73986:=different _ _ _ H73986 V73990.
 have H73989:hit 73989%num (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V73989:=raw snap _ _ _ _ H73989.
 have H73988:hit 73988%num (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V73988:=raw snap _ _ _ _ H73988.
 have H73987:hit 73987%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (73989%num)) (@Eref VarOrder.T (73988%num))) by vm_compute;reflexivity.
 have V73987:=cat2 snap _ _ _ _ _ _ _ H73987 V73989 V73988.
 have H73985:hit 73985%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (73987%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V73985:=check _ _ _ _ H73985 V73987 (six _ (proj2 (proj2 V73987))).
 have H73983:hit 73983%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (73986%num)) (@Eref VarOrder.T (73985%num))) by vm_compute;reflexivity.
 have V73983:=both _ _ _ _ _ H73983 V73986 V73985.
 have H73981:hit 73981%num (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V73981:=raw snap _ _ _ _ H73981.
 have H73979:hit 73979%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (73981%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V73979:=check _ _ _ _ H73979 V73981 (small _ (proj2 (proj2 V73981))).
 have H75255:hit 75255%num (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (19145%num))) by vm_compute;reflexivity.
 have V75255:=raw snap _ _ _ _ H75255.
 have H75253:hit 75253%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75255%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) by vm_compute;reflexivity.
 have V75253:=check _ _ _ _ H75253 V75255 (small _ (proj2 (proj2 V75255))).
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V73975)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V75505)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V75454)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V74006)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V74002)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V70265)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V73996)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V73992)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V73983)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V73979)).
 move:Rest.
 move=> [<-|Rest];first by rewrite (proj1 (proj2 V75253)).
 move:Rest.
 by move=> [].
Qed.
End Current.
Print Assumptions actual.
End EventReplayCompressed.
