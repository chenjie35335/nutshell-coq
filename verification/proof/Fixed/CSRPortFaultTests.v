From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutProof Require Import DecoderMaskDisjoint.
From NutFixed Require Import CheckerSnapshot FixedCSRSelect FixedCSRForeignWidths FixedCSRForeignBindings.
Module CSRPortFaultTests.
Import FixedCSRForeignBindings.FixedCSRForeignBindings.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation widths := FixedCSRForeignWidths.FixedCSRForeignWidths.widths.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation code := FixedCSRSelect.FixedCSRSelect.literal32.

Local Notation select := FixedCSRCommon.FixedCSRCommon.select.
Definition test53958:=Test (53958%num) (53958%num) (74011%num) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] Bare.
Definition test59878:=Test (59878%num) (59878%num) (75630%num) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test59887:=Test (59887%num) (59887%num) (75629%num) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true] Bare.
Definition test52573:=Test (52573%num) (52573%num) (75724%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] Bare.
Definition test53286:=Test (53286%num) (53286%num) (75470%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] Bare.
Definition test56287:=Test (56287%num) (56287%num) (75712%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test57044:=Test (57044%num) (57044%num) (75269%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test58815:=Test (58815%num) (58815%num) (75228%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; true; true] Bare.
Definition test62106:=Test (62106%num) (62106%num) (75227%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; false; true] Bare.
Definition test62369:=Test (62369%num) (62369%num) (75226%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; true] Bare.
Definition test62631:=Test (62631%num) (62631%num) (75225%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true] Bare.
Definition test52876:=Test (52876%num) (52876%num) (75727%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test53552:=Test (53552%num) (75455%num) (75457%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] (Input (75454%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75456%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
Definition test56615:=Test (56615%num) (56615%num) (75711%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test57309:=Test (57309%num) (75254%num) (75256%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] (Input (75253%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75255%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
Definition test59078:=Test (59078%num) (59078%num) (75632%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test59479:=Test (59479%num) (59479%num) (75631%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test62891:=Test (62891%num) (62891%num) (75618%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true] Bare.
Definition test63291:=Test (63291%num) (63291%num) (75617%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test63691:=Test (63691%num) (63691%num) (75616%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test64094:=Test (64094%num) (64094%num) (75615%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test64497:=Test (64497%num) (64497%num) (75614%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true] Bare.
Definition test64884:=Test (64884%num) (64884%num) (75131%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true] Bare.
Definition test64910:=Test (64910%num) (64910%num) (75130%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true] Bare.
Definition test64936:=Test (64936%num) (64936%num) (75129%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true] Bare.
Definition test64962:=Test (64962%num) (64962%num) (75128%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true] Bare.
Definition test64988:=Test (64988%num) (64988%num) (75127%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true] Bare.
Definition test65014:=Test (65014%num) (65014%num) (75126%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true] Bare.
Definition test65038:=Test (65038%num) (65038%num) (75613%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; false; false; true; true] Bare.
Definition test65191:=Test (65191%num) (65191%num) (75112%num) [:: true; true; true; true; true; true; true] [:: true; true; true; true; false; true; true] Bare.
Definition test45344:=Test (45344%num) (45344%num) (75637%num) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true] Bare.
Definition test45115:=Test (45115%num) (45115%num) (75638%num) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true] Bare.
Definition extras:=[::test53958;test59878;test59887;test52573;test53286;test56287;test57044;test58815;test62106;test62369;test62631;test52876;test53552;test56615;test57309;test59078;test59479;test62891;test63291;test63691;test64094;test64497;test64884;test64910;test64936;test64962;test64988;test65014;test65038;test65191;test45344;test45115].
Definition coordinates:=[::28416;28417;26531;26532;26534;26535;26323;26324;26708;26709;26385;26386;26928;26929;26977;26978;26980;26981;26983;26984;26986;26987;26310;26311;26723;26724;26727;26726;26391;26392;26943;26944;26947;26946;26525;26526;26528;26529;26567;26568;26570;26571;26573;26574;26576;26577;26579;26580;27117;27118;27120;27121;27123;27124;27126;27127;27129;27130;27132;27133;26582;26583;27185;27186;26510;26511;26507;26508].
Lemma source_locations : select coordinates = flatten (map circuit extras).
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : let n:=size lo_module_0_stmts in all (fun i=>i<n) coordinates.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : all valid extras.
Proof. vm_compute. reflexivity. Qed.
Lemma incompatible f : all (conflict f) extras.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp coordinates.
Lemma installed t st : List.In t extras -> List.In st (circuit t) -> List.In st lo_module_0_stmts.
Proof.
 move=> Row H. have Slot:=nested circuit extras t st Row H.
 rewrite -source_locations in Slot. apply (selected_nth_member (@Sskip VarOrder.T) _ coordinates).
 - move=> i X. exact (N.all_list_member _ _ _ _ bounded X).
 - exact Slot.
Qed.
Lemma padded_size b : size b <= 32 -> size (padded b) = 32.
Proof.
 move=> Len. by rewrite /padded size_zext -maxnE (maxn_idPr Len).
Qed.
Lemma masked s f : active s f=true -> code f == low 32 (andB (Store.acc 19145%num s) common).
Proof.
 change ((code f == C.fit (Fuint 32) (andB (zext 0 (Store.acc 19145%num s)) common))=true -> is_true (code f == low 32 (andB (Store.acc 19145%num s) common))).
 by rewrite zext0 fit_uint_low.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma rejected f t : active s f=true -> List.In t extras ->
 TE.vtyp (hit t) te=Fuint 1 /\ Store.acc (hit t) s=[::false].
Proof.
 move=> Sel In. have [/andP [M L] _]:=andP (N.all_list_member _ _ _ _ verified In).
 have T:=widths snap 19145%num 32 Logic.eq_refl.
 have D:=nodes snap _ _ (installed t (band t) In ltac:(by left)).
 have K:=nodes snap _ _ (installed t (compare t) In ltac:(right;by left)).
 have [Ty V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl T D.
 have Size:size (Store.acc (filtered t) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ L Logic.eq_refl Size Ty K.
 have Bad:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32
  (Store.acc 19145%num s) common (padded (mask t)) (code f) (padded (tag t))
  (size_from_nat _ _) (padded_size _ M) (N.all_list_member _ _ _ _ (incompatible f) In) (masked s f Sel).
 split;first exact (proj1 K).
 rewrite V fit_uint_low in Eq.
 change (Store.acc (hit t) s=[::padded (tag t) == low 32 (andB (Store.acc 19145%num s) (padded (mask t)))]) in Eq.
 by rewrite Eq (negbTE Bad).
Qed.
Theorem disabled f t : active s f=true -> List.In t extras ->
 Store.acc (gate t) s=[::false].
Proof.
 move=> Sel In. have [Ty V]:=rejected f t Sel In.
 have [_ Guard]:=andP (N.all_list_member _ _ _ _ verified In).
 have Tail:forall st,List.In st (behead (behead (circuit t))) -> List.In st lo_module_0_stmts.
 { move=> st M. apply (installed t st In). do 2 right. exact M. }
 cbn [circuit behead] in Tail.
 case: (other t) Guard Tail=> [|v|x e] Guard Tail.
 - by rewrite (eqP Guard).
 - have E:=nodes snap _ _ (Tail (join t (@Econst VarOrder.T (Fuint 1) [::v])) ltac:(by left)).
   rewrite (rhs _ _ _ _ _ _ _ _ _ _ E Ty) V. by destruct v.
 - have E:=nodes snap _ _ (Tail (join t (ref x)) ltac:(by left)).
   have X:=widths snap x 1 Guard.
   have [T [w [_ U]]]:=nodes snap _ _ (Tail (@Snode VarOrder.T x e) ltac:(right;by left)).
   have Size:size (Store.acc x s) = 1 by rewrite U -T X fit_uint_low size_low.
   rewrite (pair _ _ _ _ _ _ _ _ _ E Ty X) V.
   destruct (Store.acc x s) as [|a [|b l]];try discriminate. by destruct a.
Qed.
Definition others:=map gate extras.
Theorem clear f:active s f=true -> forall i,List.In i others -> Store.acc i s=[::false].
Proof.
 move=> Sel i H.
 have Seek:forall xs:seq test,List.In i (map gate xs) -> exists t,List.In t xs /\ gate t= i.
 { elim=>[|t tl IH] //=. move=> [E|Tail].
   - exists t. split;first by left. exact E.
   have [k [M E]]:=IH Tail. exists k. split;first by right. exact E. }
 have [k [M <-]]:=Seek extras H. exact (disabled f k Sel M).
Qed.
End Runtime.
Print Assumptions clear.
End CSRPortFaultTests.
