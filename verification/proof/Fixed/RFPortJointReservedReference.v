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
Module RFJointReservedReference.
Import CSRRead RFJointBits CSRPortFrontendTypes.CSRPortFrontendTypes.
Definition neq x:=bin (Bcomp Bneq) (ref x) (num 1 [::false]).
Lemma checked :
 (hit 70267%num (ext 12 5 19145%num) &&
 (hit 70265%num (neq 70267%num) &&
 (hit 74000%num (ext 12 12 19145%num) &&
 (hit 73999%num (ext 6 2 19145%num) &&
 (hit 73998%num (bin Bcat (ref 74000%num) (ref 73999%num)) &&
 (hit 73996%num (neq 73998%num) &&
 (hit 73989%num (ext 12 12 19145%num) &&
 (hit 73988%num (ext 6 2 19145%num) &&
 (hit 73987%num (bin Bcat (ref 73989%num) (ref 73988%num)) &&
 (hit 73985%num (neq 73987%num) &&
 (hit 73990%num (ext 11 7 19145%num) &&
 (hit 73986%num (bin (Bcomp Bneq) (ref 73990%num) (num 2 [::false;true])) &&
 (hit 73983%num (bin Band (ref 73986%num) (ref 73985%num)) &&
 (hit 55673%num (bin (Bcomp Bneq) (num 2 [::false;true]) (num 1 [::false])))))))))))))))).
Proof. vm_compute;reflexivity. Qed.
Lemma fixed8 b:size b=8 -> b<>zeros 8 ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 8) (Fuint 1) b [::false])=[::true].
Proof. by case:b=>[|[] [|[] [|[] [|[] [|[] [|[] [|[] [|[] [|h t]]]]]]]]]. Qed.
Lemma fixed6 b:size b=6 -> b<>zeros 6 ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 6) (Fuint 1) b [::false])=[::true].
Proof. by case:b=>[|[] [|[] [|[] [|[] [|[] [|[] [|h t]]]]]]]. Qed.
Lemma fixed5 b:size b=5 -> b<>[::false;true;false;false;false] ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 5) (Fuint 2) b [::false;true])=[::true].
Proof. by case:b=>[|[] [|[] [|[] [|[] [|[] [|h t]]]]]]. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Definition on x:=TE.vtyp x te=Fuint 1 /\ Store.acc x s=[::true].
Lemma compare y x n b: hit y (neq x) -> good te s x n b ->
 (n=6 \/ n=8) -> b<>zeros n -> on y.
Proof.
 move=> H [T [V Len]] Width NZ. have [Ty X]:=read snap y _ H Logic.eq_refl.
 split;first exact Ty.
 unfold neq, bin, num in X. rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in X.
 cbn [L.type_of_fexpr ref] in X. rewrite T V in X.
 case:Width=> K;rewrite K in X Len NZ;rewrite X;[exact (fixed6 b Len NZ)|exact (fixed8 b Len NZ)].
Qed.
Theorem stack :extract 12 5 (Store.acc 19145%num s)<>zeros 8 -> on 70265%num.
Proof.
 move:checked=>/andP[A /andP[B _]]. exact (compare _ _ 8 _ B (raw snap _ _ _ _ A) (or_intror Logic.eq_refl)).
Qed.
Theorem upper :
 extract 6 2 (Store.acc 19145%num s) ++ extract 12 12 (Store.acc 19145%num s)<>zeros 6 ->
 on 73996%num /\ on 55673%num /\ (extract 11 7 (Store.acc 19145%num s)<>from_nat 5 2 -> on 73983%num).
Proof.
 move=> NZ. move:checked=>/andP[_ /andP[_ /andP[A /andP[B /andP[D /andP[U /andP[F /andP[G /andP[H /andP[I /andP[J /andP[K /andP[M P]]]]]]]]]]]]].
 have V:=cat2 snap _ _ _ _ _ _ _ D (raw snap _ _ _ _ A) (raw snap _ _ _ _ B).
 have W:=cat2 snap _ _ _ _ _ _ _ H (raw snap _ _ _ _ F) (raw snap _ _ _ _ G).
 split;first exact (compare _ _ 6 _ U V (or_introl Logic.eq_refl) NZ).
 split;first exact (read snap _ _ P Logic.eq_refl).
 move=> Away. have [Y R]:=compare _ _ 6 _ I W (or_introl Logic.eq_refl) NZ.
 have [T [Val Len]]:=raw snap _ _ _ _ J.
 have [Q E]:=read snap _ _ K Logic.eq_refl.
 unfold bin,num in E. rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in E.
 cbn [L.type_of_fexpr ref] in E. rewrite T Val in E.
 have Eq: Store.acc 73986%num s=[::true] :=Logic.eq_trans E (fixed5 _ Len Away).
 have Left:TE.vtyp 73986%num te=Fuint 1:=Q.
 have [Ty Fire]:=read snap _ _ M Logic.eq_refl. unfold bin in Ty,Fire.
 rewrite LoExpressionFacts.value_binary !T.value_ref in Fire. cbn [L.type_of_fexpr ref] in Fire.
 rewrite Left Y Eq R in Fire. cbn [L.type_of_fexpr ref] in Ty. rewrite Left Y in Ty. exact (conj Ty Fire).
Qed.
End Runtime.
Print Assumptions stack.
Print Assumptions upper.
End RFJointReservedReference.
