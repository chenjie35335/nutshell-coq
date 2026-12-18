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
Module CSRPortOffsetDecode.
Import FixedCSRForeignBindings.FixedCSRForeignBindings.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation widths := FixedCSRForeignWidths.FixedCSRForeignWidths.widths.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation code := FixedCSRSelect.FixedCSRSelect.literal32.

Local Notation select := FixedCSRCommon.FixedCSRCommon.select.
Definition test19546:=Test 19546%num 19546%num 75647%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; true; false; false; false; false; false; false; false; false; true] Bare.
Definition test19553:=Test 19553%num 19553%num 75646%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true; true] Bare.
Definition test21887:=Test 21887%num 21887%num 75645%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true; true] Bare.
Definition test24051:=Test 24051%num 24051%num 75644%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; true; false; true] Bare.
Definition test26247:=Test 26247%num 26247%num 75643%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true] Bare.
Definition test28418:=Test 28418%num 28418%num 75642%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true] Bare.
Definition test30588:=Test 30588%num 30588%num 75641%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; true] Bare.
Definition test45101:=Test 45101%num 45101%num 75640%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; true] Bare.
Definition test45108:=Test 45108%num 45108%num 75639%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; true] Bare.
Definition test45115:=Test 45115%num 45115%num 75638%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true] Bare.
Definition test45344:=Test 45344%num 45344%num 75637%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true] Bare.
Definition test52447:=Test 52447%num 75506%num 75508%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] (Input 75505%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75507%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
Definition test52573:=Test 52573%num 52573%num 75724%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] Bare.
Definition test52876:=Test 52876%num 52876%num 75727%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test53286:=Test 53286%num 53286%num 75470%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] Bare.
Definition test53552:=Test 53552%num 75455%num 75457%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] (Input 75454%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75456%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
Definition test54947:=Test 54947%num 54947%num 75719%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] Bare.
Definition test55099:=Test 55099%num 75717%num 75718%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] (Const true).
Definition test55254:=Test 55254%num 75715%num 75716%num [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (Const true).
Definition test55407:=Test 55407%num 75406%num 75407%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true] (Const true).
Definition test55992:=Test 55992%num 55992%num 75395%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test56106:=Test 56106%num 56106%num 75714%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] Bare.
Definition test56163:=Test 56163%num 56163%num 75713%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test56254:=Test 56254%num 75341%num 75342%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] (Const false).
Definition test56275:=Test 56275%num 56275%num 75315%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] Bare.
Definition test56287:=Test 56287%num 56287%num 75712%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test56615:=Test 56615%num 56615%num 75711%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test57044:=Test 57044%num 57044%num 75269%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test57309:=Test 57309%num 75254%num 75256%num [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] (Input 75253%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (75255%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
Definition test58338:=Test 58338%num 58338%num 75636%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test58458:=Test 58458%num 58458%num 75635%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true] Bare.
Definition test58577:=Test 58577%num 58577%num 75634%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] [:: true; true; false; true; true; false; false; false; false; false; false; false; true] Bare.
Definition test58696:=Test 58696%num 58696%num 75633%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; true; true] Bare.
Definition test58815:=Test 58815%num 58815%num 75228%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; true; true] Bare.
Definition test59078:=Test 59078%num 59078%num 75632%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test59479:=Test 59479%num 59479%num 75631%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test59878:=Test 59878%num 59878%num 75630%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test59887:=Test 59887%num 59887%num 75629%num [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true] Bare.
Definition test59901:=Test 59901%num 59901%num 75628%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; true] Bare.
Definition test61088:=Test 61088%num 61088%num 75627%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test61203:=Test 61203%num 61203%num 75626%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true] Bare.
Definition test61316:=Test 61316%num 61316%num 75625%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; true] Bare.
Definition test61429:=Test 61429%num 61429%num 75624%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true; true] Bare.
Definition test61541:=Test 61541%num 61541%num 75623%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true; true] Bare.
Definition test61653:=Test 61653%num 61653%num 75622%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test61765:=Test 61765%num 61765%num 75621%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true] Bare.
Definition test61878:=Test 61878%num 61878%num 75620%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true] Bare.
Definition test61993:=Test 61993%num 61993%num 75619%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; true] Bare.
Definition test62106:=Test 62106%num 62106%num 75227%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; false; true] Bare.
Definition test62369:=Test 62369%num 62369%num 75226%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; false; false; false; false; false; false; true] Bare.
Definition test62631:=Test 62631%num 62631%num 75225%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true] Bare.
Definition test62891:=Test 62891%num 62891%num 75618%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true] Bare.
Definition test63291:=Test 63291%num 63291%num 75617%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test63691:=Test 63691%num 63691%num 75616%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test64094:=Test 64094%num 64094%num 75615%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; false; false; false; false; false; false; false; true] Bare.
Definition test64497:=Test 64497%num 64497%num 75614%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true] Bare.
Definition test64884:=Test 64884%num 64884%num 75131%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true] Bare.
Definition test64910:=Test 64910%num 64910%num 75130%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true] Bare.
Definition test64936:=Test 64936%num 64936%num 75129%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true] Bare.
Definition test64962:=Test 64962%num 64962%num 75128%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true] Bare.
Definition test64988:=Test 64988%num 64988%num 75127%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true] Bare.
Definition test65014:=Test 65014%num 65014%num 75126%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true] Bare.
Definition test65038:=Test 65038%num 65038%num 75613%num [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; false; false; true; true] Bare.
Definition test65191:=Test 65191%num 65191%num 75112%num [:: true; true; true; true; true; true; true] [:: true; true; true; true; false; true; true] Bare.
Definition extras:=[::test19546;test19553;test21887;test24051;test26247;test28418;test30588;test45101;test45108;test45115;test45344;test52447;test52573;test52876;test53286;test53552;test54947;test55099;test55254;test55407;test55992;test56106;test56163;test56254;test56275;test56287;test56615;test57044;test57309;test58338;test58458;test58577;test58696;test58815;test59078;test59479;test59878;test59887;test59901;test61088;test61203;test61316;test61429;test61541;test61653;test61765;test61878;test61993;test62106;test62369;test62631;test62891;test63291;test63691;test64094;test64497;test64884;test64910;test64936;test64962;test64988;test65014;test65038;test65191].
Definition coordinates:=[::26480;26481;26483;26484;26486;26487;26489;26490;26492;26493;26495;26496;26498;26499;26501;26502;26504;26505;26507;26508;26510;26511;26666;26667;26670;26669;26323;26324;26310;26311;26708;26709;26723;26724;26727;26726;26353;26354;26359;26360;26361;26366;26367;26368;26778;26779;26780;26792;26793;26373;26374;26379;26380;26849;26850;26851;26878;26879;26385;26386;26391;26392;26928;26929;26943;26944;26947;26946;26513;26514;26516;26517;26519;26520;26522;26523;26977;26978;26525;26526;26528;26529;26531;26532;26534;26535;26537;26538;26540;26541;26543;26544;26546;26547;26549;26550;26552;26553;26555;26556;26558;26559;26561;26562;26564;26565;26980;26981;26983;26984;26986;26987;26567;26568;26570;26571;26573;26574;26576;26577;26579;26580;27117;27118;27120;27121;27123;27124;27126;27127;27129;27130;27132;27133;26582;26583;27185;27186].
Definition keys:=[::56106%num;56163%num;56254%num;56275%num;64884%num;64910%num;64936%num;64962%num;64988%num;65014%num;65191%num].
Lemma source_locations : select coordinates = flatten (map circuit extras).
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : let n:=size lo_module_0_stmts in all (fun i=>i<n) coordinates.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : all valid extras.
Proof. vm_compute. reflexivity. Qed.
Definition able t:=match other t with Const b=>b | _=>true end.
Definition disjoint a b:=andB (padded (tag a)) (padded (mask b)) != andB (padded (tag b)) (padded (mask a)).
Definition clean a b:=~~able a || ~~able b || (gate a==gate b) || disjoint a b.
Lemma unique : all (fun a=>(gate a \notin keys) || all (clean a) extras) extras.
Proof. vm_compute;reflexivity. Qed.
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
Definition matches s t:=(padded (tag t) == low 32 (andB (Store.acc 19145%num s) (padded (mask t)))).
Definition live s t:= ~~is_zero (Store.acc (gate t) s).
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma observed t: List.In t extras -> live s t=true -> able t && matches s t.
Proof.
 move=> In On. unfold live in On.
 have [/andP [M L] Guard]:=andP (N.all_list_member _ _ _ _ verified In).
 have T:=widths snap 19145%num 32 Logic.eq_refl.
 have D:=nodes snap _ _ (installed t (band t) In ltac:(by left)).
 have K:=nodes snap _ _ (installed t (compare t) In ltac:(right;by left)).
 have [Ty V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl T D.
 have Size:size (Store.acc (filtered t) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ L Logic.eq_refl Size Ty K.
 rewrite V fit_uint_low in Eq.
 change (Store.acc (hit t) s=[::matches s t]) in Eq.
 have Ty1:TE.vtyp (hit t) te=Fuint 1:=proj1 K.
 have Tail:forall st,List.In st (behead (behead (circuit t))) -> List.In st lo_module_0_stmts.
 { move=> st P. apply (installed t st In). do 2 right. exact P. }
 cbn [circuit behead] in Tail. unfold able.
 case: (other t) Guard Tail=> [|v|x e] Guard Tail.
 - rewrite (eqP Guard) Eq in On. by case:(matches s t) in On *.
 - have E:=nodes snap _ _ (Tail (join t (@Econst VarOrder.T (Fuint 1) [::v])) ltac:(by left)).
   rewrite (rhs _ _ _ _ _ _ _ _ _ _ E Ty1) Eq in On. by destruct v;case:(matches s t) in On *.
 - have E:=nodes snap _ _ (Tail (join t (ref x)) ltac:(by left)).
   have X:=widths snap x 1 Guard.
   have [Tx [w [_ U]]]:=nodes snap _ _ (Tail (@Snode VarOrder.T x e) ltac:(right;by left)).
   have Width:size (Store.acc x s) = 1 by rewrite U -Tx X fit_uint_low size_low.
   rewrite (pair _ _ _ _ _ _ _ _ _ E Ty1 X) Eq in On.
   case:(matches s t) in On *;first reflexivity.
   destruct (Store.acc x s) as [|a [|b l]];discriminate.
Qed.
Theorem exclusive a b : List.In a extras -> List.In b extras -> gate a \in keys ->
 live s a=true -> live s b=true -> gate a=gate b.
Proof.
 move=> A B Key X Y.
 have /andP[U V]:=observed _ A X. have /andP[W Z]:=observed _ B Y.
 have OK:=N.all_list_member _ _ _ _ unique A. rewrite Key in OK. change (is_true (all (clean a) extras)) in OK.
 have Good:=N.all_list_member _ _ _ _ OK B. rewrite /clean U W /= in Good.
 move/orP: Good=>[Eq|Bad];first exact (eqP Eq).
 have [/andP [M _] _]:=andP (N.all_list_member _ _ _ _ verified A).
 have [/andP [L _] _]:=andP (N.all_list_member _ _ _ _ verified B).
 have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 (Store.acc 19145%num s)
   (padded (mask a)) (padded (mask b)) (padded (tag a)) (padded (tag b))
   (padded_size _ M) (padded_size _ L) Bad V.
 by rewrite /matches (negbTE No) in Z.
Qed.
End Runtime.
Print Assumptions exclusive.
End CSRPortOffsetDecode.
