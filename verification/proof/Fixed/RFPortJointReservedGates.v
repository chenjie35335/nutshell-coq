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
Module RFJointReservedGates.
Import CSRRead RFJointBits CSRPortFrontendTypes.CSRPortFrontendTypes.
Definition neq x:=bin (Bcomp Bneq) (ref x) (num 1 [::false]).
Lemma checked:
 ( hit 82070%num (ext 12 5 82034%num) && (hit 82068%num (neq 82070%num) &&
     (hit 82076%num (ext 12 12 82034%num) && (hit 82075%num (ext 6 2 82034%num) &&
     (hit 82074%num (bin Bcat (ref 82076%num) (ref 82075%num)) && (hit 82072%num (neq 82074%num) &&
     (hit 82088%num (ext 12 12 82034%num) && (hit 82087%num (ext 6 2 82034%num) &&
     (hit 82086%num (bin Bcat (ref 82088%num) (ref 82087%num)) && (hit 82084%num (neq 82086%num) &&
     (hit 82085%num (bin (Bcomp Bneq) (ref 82089%num) (num 2 [::false;true])) &&
     (hit 82082%num (bin Band (ref 82085%num) (ref 82084%num)))))))))))))).
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma low_word :low 16 (Store.acc 82034%num s)=low 16 (Store.acc 82681%num s).
Proof. exact (OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase [::] te s
    82034%num 82681%num 64 31 16 Logic.eq_refl (at_width snap 0 Logic.eq_refl) (S.nodes snap _ _ (at_position 0 Logic.eq_refl))). Qed.
Lemma field h l:h+1<=16 -> extract h l (low 16 (Store.acc 82681%num s))=extract h l (Store.acc 82034%num s).
Proof. move=> H. by rewrite -low_word /extract (low_low _ H). Qed.
Lemma compare y x n b: hit y (neq x) -> good te s x n b ->
 (n=6 \/ n=8) -> b=zeros n ->
 TE.vtyp y te=Fuint 1 /\ Store.acc y s=[::false].
Proof.
 move=> H [T [V _]] Len Eq.
 have [Ty X]:=read snap y _ H Logic.eq_refl.
 split;first exact Ty.
 unfold neq, bin, num in X.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in X.
 cbn [L.type_of_fexpr ref] in X. rewrite T V Eq in X.
 case:Len=> N;rewrite N in X;exact X.
Qed.
Theorem upper :
 extract 6 2 (low 16 (Store.acc 82681%num s)) ++ extract 12 12 (low 16 (Store.acc 82681%num s))=zeros 6 ->
 Store.acc 82072%num s=[::false] /\ Store.acc 82082%num s=[::false].
Proof.
 rewrite (field 6 2 Logic.eq_refl) (field 12 12 Logic.eq_refl). move=> E.
 move:checked=> /andP[_ /andP[_ /andP[A /andP[B /andP[D /andP[U /andP[F /andP[G /andP[H /andP[I /andP[J K]]]]]]]]]]].
 have V:=cat2 snap _ _ _ _ _ _ _ D (raw snap _ _ _ _ A) (raw snap _ _ _ _ B).
 have W:=cat2 snap _ _ _ _ _ _ _ H (raw snap _ _ _ _ F) (raw snap _ _ _ _ G).
 split;first exact (proj2 (compare _ _ 6 _ U V (or_introl Logic.eq_refl) E)).
 have [R Z]:=compare _ _ 6 _ I W (or_introl Logic.eq_refl) E.
 exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te s _ 82085%num 82084%num
   (proj1 (read snap _ _ J Logic.eq_refl)) R (or_intror Z)
   (S.nodes snap _ _ (find_member _ K))).
Qed.
Theorem stack : extract 12 5 (low 16 (Store.acc 82681%num s))=zeros 8 ->
 Store.acc 82068%num s=[::false].
Proof.
 rewrite (field 12 5 Logic.eq_refl). move=> E.
 move:checked=> /andP[A /andP[B _]].
 exact (proj2 (compare _ _ 8 _ B (raw snap _ _ _ _ A) (or_intror Logic.eq_refl) E)).
Qed.
End Runtime.
Print Assumptions upper.
Print Assumptions stack.
End RFJointReservedGates.
