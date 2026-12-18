From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts DecoderMaskProjection.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef.
From NutFixed Require Import CSRPortPCPattern CSRPortPCDestination.
Module CSRPortPCSlot.
Import CSRRead CSRPortPCDestination.CSRPortPCDestination CSRPortPCPattern.CSRPortPCPattern.
Definition row s:=
 if enabled s 65014%num then Some BEQ else
 if enabled s 64988%num then Some BNE else
 if enabled s 64962%num then Some BLT else
 if enabled s 64936%num then Some BGE else
 if enabled s 64910%num then Some BLTU else
 if enabled s 64884%num then Some BGEU else
 if enabled s 65191%num then Some JAL else
 if enabled s 56163%num then Some BEQZ else
 if enabled s 56106%num then Some BNEZ else
 if enabled s 56275%num then Some CJ else
 None.
Lemma hit_row s i:row s=Some i ->enabled s (gate_id i)=true.
Proof.
 rewrite /row.
 case H65014:(enabled s 65014%num);first (move=> [<-];exact H65014).
 case H64988:(enabled s 64988%num);first (move=> [<-];exact H64988).
 case H64962:(enabled s 64962%num);first (move=> [<-];exact H64962).
 case H64936:(enabled s 64936%num);first (move=> [<-];exact H64936).
 case H64910:(enabled s 64910%num);first (move=> [<-];exact H64910).
 case H64884:(enabled s 64884%num);first (move=> [<-];exact H64884).
 case H65191:(enabled s 65191%num);first (move=> [<-];exact H65191).
 case H56163:(enabled s 56163%num);first (move=> [<-];exact H56163).
 case H56106:(enabled s 56106%num);first (move=> [<-];exact H56106).
 case H56275:(enabled s 56275%num);first (move=> [<-];exact H56275).
 discriminate.
Qed.
Lemma m75341:check_node dictionary lo_module_0_stmt_26850.
Proof. vm_compute;reflexivity. Qed.
Lemma m56254:check_node dictionary lo_module_0_stmt_26851.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Lemma disabled {choices phase states state te} (snap:S.snapshot choices phase states state te):
 is_zero (Store.acc 56254%num (C.current_values state))=true.
Proof.
 have T3:TE.vtyp 75341%num te=Fuint 1:=proj1 (S.nodes snap _ _ (find_member _ m75341)).
 have [_ V]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m56254)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in V.
 cbn [E.type_of_fexpr] in V. rewrite T3 in V.
 change (Store.acc 56254%num (C.current_values state)=C.fit (Fuint 1) (andB (zext 0 (Store.acc 75341%num (C.current_values state))) (zext 0 [::false]))) in V.
 rewrite V !zext0 T.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Sz:=size_low 1 (Store.acc 75341%num (C.current_values state)).
 move:Sz. by case:(low 1 (Store.acc 75341%num (C.current_values state)))=>[|[] [|x xs]].
Qed.
Lemma other s n p q:p<>Offset ->q<>Offset ->choose s n p q<>Offset.
Proof. rewrite /choose. by case:(is_zero _). Qed.
Lemma low_gate s n p q:is_zero (Store.acc n s)=true ->q<>Offset ->choose s n p q<>Offset.
Proof. by move=> H;rewrite /choose H. Qed.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in route s=Offset ->exists f,row s=Some f.
Proof.
 move=> s Target. case R:(row s)=> [f|];first by exists f.
 rewrite /row /enabled in R.
 case H65014:(is_zero (Store.acc 65014%num s)) in R;last discriminate R.
 case H64988:(is_zero (Store.acc 64988%num s)) in R;last discriminate R.
 case H64962:(is_zero (Store.acc 64962%num s)) in R;last discriminate R.
 case H64936:(is_zero (Store.acc 64936%num s)) in R;last discriminate R.
 case H64910:(is_zero (Store.acc 64910%num s)) in R;last discriminate R.
 case H64884:(is_zero (Store.acc 64884%num s)) in R;last discriminate R.
 case H65191:(is_zero (Store.acc 65191%num s)) in R;last discriminate R.
 case H56163:(is_zero (Store.acc 56163%num s)) in R;last discriminate R.
 case H56106:(is_zero (Store.acc 56106%num s)) in R;last discriminate R.
 case H56275:(is_zero (Store.acc 56275%num s)) in R;last discriminate R.
 have H56254:=disabled snap.
 have PHere:Here<>Offset by discriminate.
 have PIndirect:Indirect<>Offset by discriminate.
 have PJump:Jump<>Offset by discriminate.
 have PCall:Call<>Offset by discriminate.
 have PSupervisor:Supervisor<>Offset by discriminate.
 have PMachine:Machine<>Offset by discriminate.
 pose g65261:=choose s 65265%num Offset Here.
 pose g65109:=choose s 65191%num g65261 Here.
 have Pg65109:g65109<>Offset:=low_gate s 65191%num g65261 Here H65191 PHere.
 pose g65110:=choose s 65116%num Indirect g65109.
 have Pg65110:g65110<>Offset:=other s 65116%num Indirect g65109 PIndirect Pg65109.
 pose g65017:=choose s 65038%num g65110 g65109.
 have Pg65017:g65017<>Offset:=other s 65038%num g65110 g65109 Pg65110 Pg65109.
 pose g65030:=choose s 65032%num Offset g65017.
 pose g65018:=choose s 65028%num g65030 g65017.
 pose g64991:=choose s 65014%num g65018 g65017.
 have Pg64991:g64991<>Offset:=low_gate s 65014%num g65018 g65017 H65014 Pg65017.
 pose g65006:=choose s 65008%num Offset g64991.
 pose g64992:=choose s 65004%num g65006 g64991.
 pose g64965:=choose s 64988%num g64992 g64991.
 have Pg64965:g64965<>Offset:=low_gate s 64988%num g64992 g64991 H64988 Pg64991.
 pose g64980:=choose s 64982%num Offset g64965.
 pose g64966:=choose s 64978%num g64980 g64965.
 pose g64939:=choose s 64962%num g64966 g64965.
 have Pg64939:g64939<>Offset:=low_gate s 64962%num g64966 g64965 H64962 Pg64965.
 pose g64954:=choose s 64956%num Offset g64939.
 pose g64940:=choose s 64952%num g64954 g64939.
 pose g64913:=choose s 64936%num g64940 g64939.
 have Pg64913:g64913<>Offset:=low_gate s 64936%num g64940 g64939 H64936 Pg64939.
 pose g64928:=choose s 64930%num Offset g64913.
 pose g64914:=choose s 64926%num g64928 g64913.
 pose g64887:=choose s 64910%num g64914 g64913.
 have Pg64887:g64887<>Offset:=low_gate s 64910%num g64914 g64913 H64910 Pg64913.
 pose g64902:=choose s 64904%num Offset g64887.
 pose g64888:=choose s 64900%num g64902 g64887.
 pose g56273:=choose s 64884%num g64888 g64887.
 have Pg56273:g56273<>Offset:=low_gate s 64884%num g64888 g64887 H64884 Pg64887.
 pose g56258:=choose s 56275%num Offset g56273.
 have Pg56258:g56258<>Offset:=low_gate s 56275%num Offset g56273 H56275 Pg56273.
 pose g56239:=choose s 56254%num Offset g56258.
 have Pg56239:g56239<>Offset:=low_gate s 56254%num Offset g56258 H56254 Pg56258.
 pose g56223:=choose s 56241%num Jump g56239.
 have Pg56223:g56223<>Offset:=other s 56241%num Jump g56239 PJump Pg56239.
 pose g56161:=choose s 56219%num Call g56223.
 have Pg56161:g56161<>Offset:=other s 56219%num Call g56223 PCall Pg56223.
 pose g56162:=choose s 56178%num Offset g56161.
 pose g56104:=choose s 56163%num g56162 g56161.
 have Pg56104:g56104<>Offset:=low_gate s 56163%num g56162 g56161 H56163 Pg56161.
 pose g56105:=choose s 56121%num Offset g56104.
 pose g45342:=choose s 56106%num g56105 g56104.
 have Pg45342:g45342<>Offset:=low_gate s 56106%num g56105 g56104 H56106 Pg56104.
 pose g45343:=choose s 45354%num g45342 Supervisor.
 have Pg45343:g45343<>Offset:=other s 45354%num g45342 Supervisor Pg45342 PSupervisor.
 pose g45113:=choose s 45344%num g45343 g45342.
 have Pg45113:g45113<>Offset:=other s 45344%num g45343 g45342 Pg45343 Pg45342.
 pose g45114:=choose s 45128%num Machine g45113.
 have Pg45114:g45114<>Offset:=other s 45128%num Machine g45113 PMachine Pg45113.
 pose g19528:=choose s 45115%num g45114 g45113.
 have Pg19528:g19528<>Offset:=other s 45115%num g45114 g45113 Pg45114 Pg45113.
 exfalso. exact (Pg19528 Target).
Qed.
Print Assumptions actual.
End CSRPortPCSlot.
