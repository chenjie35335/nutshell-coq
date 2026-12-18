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
From NutFixed Require Import CheckerSnapshot FixedCSRTypePath.
Module CSRPortIFUInvalidTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::83772%num;83814%num;83817%num;83859%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_10578;lo_module_0_stmt_10579;lo_module_0_stmt_10580;lo_module_0_stmt_10581;lo_module_0_stmt_10582;lo_module_0_stmt_10583;lo_module_0_stmt_10584;lo_module_0_stmt_10585;lo_module_0_stmt_10586;lo_module_0_stmt_10587;lo_module_0_stmt_10588;lo_module_0_stmt_10589;lo_module_0_stmt_10590;lo_module_0_stmt_10591;lo_module_0_stmt_10592;lo_module_0_stmt_10593;lo_module_0_stmt_10594;lo_module_0_stmt_10595;lo_module_0_stmt_10596;lo_module_0_stmt_10597;lo_module_0_stmt_10598;lo_module_0_stmt_10599;lo_module_0_stmt_10600;lo_module_0_stmt_10601;lo_module_0_stmt_10602;lo_module_0_stmt_10603;lo_module_0_stmt_10604;lo_module_0_stmt_10605;lo_module_0_stmt_10606;lo_module_0_stmt_10607;lo_module_0_stmt_10608;lo_module_0_stmt_10609;lo_module_0_stmt_10610;lo_module_0_stmt_10611;lo_module_0_stmt_10612;lo_module_0_stmt_10613;lo_module_0_stmt_10614;lo_module_0_stmt_10615;lo_module_0_stmt_10616;lo_module_0_stmt_10617;lo_module_0_stmt_10618;lo_module_0_stmt_10619;lo_module_0_stmt_10620;lo_module_0_stmt_10621;lo_module_0_stmt_10622;lo_module_0_stmt_10623;lo_module_0_stmt_10624;lo_module_0_stmt_10625;lo_module_0_stmt_10626;lo_module_0_stmt_10627;lo_module_0_stmt_10628;lo_module_0_stmt_10629;lo_module_0_stmt_10630;lo_module_0_stmt_10631;lo_module_0_stmt_10632;lo_module_0_stmt_10633;lo_module_0_stmt_10634;lo_module_0_stmt_10635;lo_module_0_stmt_10636;lo_module_0_stmt_10637;lo_module_0_stmt_10638;lo_module_0_stmt_10639;lo_module_0_stmt_10640;lo_module_0_stmt_10641;lo_module_0_stmt_10642;lo_module_0_stmt_10643;lo_module_0_stmt_10644;lo_module_0_stmt_10645;lo_module_0_stmt_10646;lo_module_0_stmt_10647;lo_module_0_stmt_10648;lo_module_0_stmt_10649;lo_module_0_stmt_10650;lo_module_0_stmt_10651;lo_module_0_stmt_10652;lo_module_0_stmt_10653;lo_module_0_stmt_10654;lo_module_0_stmt_10655;lo_module_0_stmt_10656;lo_module_0_stmt_10657;lo_module_0_stmt_10658;lo_module_0_stmt_10659;lo_module_0_stmt_10660;lo_module_0_stmt_10661;lo_module_0_stmt_10662;lo_module_0_stmt_10663;lo_module_0_stmt_10664;lo_module_0_stmt_10665;lo_module_0_stmt_10666;lo_module_0_stmt_10667;lo_module_0_stmt_10668;lo_module_0_stmt_10669;lo_module_0_stmt_10670;lo_module_0_stmt_10671;lo_module_0_stmt_10672;lo_module_0_stmt_10673;lo_module_0_stmt_10674;lo_module_0_stmt_10675;lo_module_0_stmt_10676;lo_module_0_stmt_10677;lo_module_0_stmt_10678;lo_module_0_stmt_10679;lo_module_0_stmt_10680;lo_module_0_stmt_10681;lo_module_0_stmt_10682;lo_module_0_stmt_10683;lo_module_0_stmt_10684;lo_module_0_stmt_10685;lo_module_0_stmt_10686;lo_module_0_stmt_10687;lo_module_0_stmt_10688;lo_module_0_stmt_10689;lo_module_0_stmt_10690;lo_module_0_stmt_10691;lo_module_0_stmt_10692;lo_module_0_stmt_10693;lo_module_0_stmt_10694;lo_module_0_stmt_10695;lo_module_0_stmt_10696;lo_module_0_stmt_10697;lo_module_0_stmt_10698;lo_module_0_stmt_10699;lo_module_0_stmt_10700;lo_module_0_stmt_10701;lo_module_0_stmt_10955;lo_module_0_stmt_11672;lo_module_0_stmt_10950;lo_module_0_stmt_10951;lo_module_0_stmt_10952;lo_module_0_stmt_11673;lo_module_0_stmt_11674;lo_module_0_stmt_12125;lo_module_0_stmt_12126;lo_module_0_stmt_12127;lo_module_0_stmt_12128;lo_module_0_stmt_12129;lo_module_0_stmt_12130;lo_module_0_stmt_12131;lo_module_0_stmt_12132;lo_module_0_stmt_12133;lo_module_0_stmt_12134;lo_module_0_stmt_12135;lo_module_0_stmt_12136;lo_module_0_stmt_12137;lo_module_0_stmt_12138;lo_module_0_stmt_12139;lo_module_0_stmt_12140;lo_module_0_stmt_12141;lo_module_0_stmt_12142;lo_module_0_stmt_12143;lo_module_0_stmt_12144;lo_module_0_stmt_12145;lo_module_0_stmt_12146;lo_module_0_stmt_12147;lo_module_0_stmt_12148;lo_module_0_stmt_12149;lo_module_0_stmt_12150;lo_module_0_stmt_12151;lo_module_0_stmt_12152;lo_module_0_stmt_12153;lo_module_0_stmt_12154;lo_module_0_stmt_12155;lo_module_0_stmt_12156;lo_module_0_stmt_12157;lo_module_0_stmt_12158;lo_module_0_stmt_12159;lo_module_0_stmt_12160;lo_module_0_stmt_12161;lo_module_0_stmt_12162;lo_module_0_stmt_12163;lo_module_0_stmt_12164;lo_module_0_stmt_12165;lo_module_0_stmt_12166;lo_module_0_stmt_12167;lo_module_0_stmt_12168;lo_module_0_stmt_12169;lo_module_0_stmt_12170;lo_module_0_stmt_12171;lo_module_0_stmt_12172;lo_module_0_stmt_12173;lo_module_0_stmt_12174;lo_module_0_stmt_12175;lo_module_0_stmt_12176;lo_module_0_stmt_12177;lo_module_0_stmt_12178;lo_module_0_stmt_12179;lo_module_0_stmt_12180;lo_module_0_stmt_12181;lo_module_0_stmt_12182;lo_module_0_stmt_12183;lo_module_0_stmt_12184;lo_module_0_stmt_12185;lo_module_0_stmt_12186;lo_module_0_stmt_12187;lo_module_0_stmt_12188;lo_module_0_stmt_12189;lo_module_0_stmt_12190;lo_module_0_stmt_12191;lo_module_0_stmt_12192;lo_module_0_stmt_12193;lo_module_0_stmt_12194;lo_module_0_stmt_12195;lo_module_0_stmt_12196;lo_module_0_stmt_12197;lo_module_0_stmt_12198;lo_module_0_stmt_12199;lo_module_0_stmt_12200;lo_module_0_stmt_12201;lo_module_0_stmt_12202;lo_module_0_stmt_12203;lo_module_0_stmt_12204;lo_module_0_stmt_12205;lo_module_0_stmt_12206;lo_module_0_stmt_12207;lo_module_0_stmt_12208;lo_module_0_stmt_12209;lo_module_0_stmt_12210;lo_module_0_stmt_12211;lo_module_0_stmt_12212;lo_module_0_stmt_12213;lo_module_0_stmt_12214;lo_module_0_stmt_12215;lo_module_0_stmt_12216;lo_module_0_stmt_12217;lo_module_0_stmt_12218;lo_module_0_stmt_12219;lo_module_0_stmt_12220;lo_module_0_stmt_12221;lo_module_0_stmt_12222;lo_module_0_stmt_12223;lo_module_0_stmt_12224;lo_module_0_stmt_12225;lo_module_0_stmt_12226;lo_module_0_stmt_12227;lo_module_0_stmt_12228;lo_module_0_stmt_12229;lo_module_0_stmt_12230;lo_module_0_stmt_12231;lo_module_0_stmt_12232;lo_module_0_stmt_12233;lo_module_0_stmt_12234;lo_module_0_stmt_12235;lo_module_0_stmt_12236;lo_module_0_stmt_12237;lo_module_0_stmt_12238;lo_module_0_stmt_12239;lo_module_0_stmt_12240;lo_module_0_stmt_12241;lo_module_0_stmt_12242;lo_module_0_stmt_12243;lo_module_0_stmt_12244;lo_module_0_stmt_12245;lo_module_0_stmt_12246;lo_module_0_stmt_12247;lo_module_0_stmt_12248;lo_module_0_stmt_12502;lo_module_0_stmt_13219;lo_module_0_stmt_12497;lo_module_0_stmt_12498;lo_module_0_stmt_12499;lo_module_0_stmt_13220;lo_module_0_stmt_13221].
Definition positions : seq nat := [::10578;10579;10580;10581;10582;10583;10584;10585;10586;10587;10588;10589;10590;10591;10592;10593;10594;10595;10596;10597;10598;10599;10600;10601;10602;10603;10604;10605;10606;10607;10608;10609;10610;10611;10612;10613;10614;10615;10616;10617;10618;10619;10620;10621;10622;10623;10624;10625;10626;10627;10628;10629;10630;10631;10632;10633;10634;10635;10636;10637;10638;10639;10640;10641;10642;10643;10644;10645;10646;10647;10648;10649;10650;10651;10652;10653;10654;10655;10656;10657;10658;10659;10660;10661;10662;10663;10664;10665;10666;10667;10668;10669;10670;10671;10672;10673;10674;10675;10676;10677;10678;10679;10680;10681;10682;10683;10684;10685;10686;10687;10688;10689;10690;10691;10692;10693;10694;10695;10696;10697;10698;10699;10700;10701;10955;11672;10950;10951;10952;11673;11674;12125;12126;12127;12128;12129;12130;12131;12132;12133;12134;12135;12136;12137;12138;12139;12140;12141;12142;12143;12144;12145;12146;12147;12148;12149;12150;12151;12152;12153;12154;12155;12156;12157;12158;12159;12160;12161;12162;12163;12164;12165;12166;12167;12168;12169;12170;12171;12172;12173;12174;12175;12176;12177;12178;12179;12180;12181;12182;12183;12184;12185;12186;12187;12188;12189;12190;12191;12192;12193;12194;12195;12196;12197;12198;12199;12200;12201;12202;12203;12204;12205;12206;12207;12208;12209;12210;12211;12212;12213;12214;12215;12216;12217;12218;12219;12220;12221;12222;12223;12224;12225;12226;12227;12228;12229;12230;12231;12232;12233;12234;12235;12236;12237;12238;12239;12240;12241;12242;12243;12244;12245;12246;12247;12248;12502;13219;12497;12498;12499;13220;13221].
Definition required : seq (VarOrder.T * nat) := [::(85431%num,1);(85430%num,1);(85429%num,1);(83859%num,1);(84046%num,1);(84045%num,1);(84044%num,1);(83814%num,1);(85433%num,4);(84048%num,4)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.
End CSRPortIFUInvalidTypes.
