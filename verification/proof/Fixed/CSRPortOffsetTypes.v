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
Module CSRPortOffsetTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::].
Definition positions : seq nat := [::26827;26809;26810;26811;26812;26813;26814;26815;26816;26817;26818;26819;26820;26821;26822;26823;26824;26828;26847;26829;26830;26831;26832;26833;26834;26835;26836;26837;26838;26839;26840;26841;26842;26843;26844;26848;26876;26852;26853;26854;26855;26856;26857;26858;26859;26860;26861;26862;26863;26864;26865;26866;26867;26868;26869;26870;26871;26872;26873;26877;26904;26880;26881;26882;26883;26884;26885;26886;26887;26888;26889;26890;26891;26892;26893;26894;26895;26896;26897;26898;26899;26900;26901;26905;27233;27119;27122;27125;27128;27131;27134;27135;27136;27137;27138;27139;27140;27141;27142;27149;27156;27163;27170;27177;27184;27189;27190;27191;27192;27193;27194;27195;27196;27197;27198;27199;27200;27201;27202;27203;27204;27205;27206;27207;27208;27209;27210;27211;27212;27213;27214;27215;27216;27217;27218;27219;27220;27221;27222;27223;27224;27225;27226;27227;27228;27229;27230;27234;27241;27235;27236;27237;27238;27242;27249;27243;27244;27245;27246;27250;27257;27251;27252;27253;27254;27258;27265;27259;27260;27261;27262;27266;27273;27267;27268;27269;27270;27274;27298;27279;27280;27281;27282;27284;27285;27286;27287;27288;27289;27290;27291;27292;27293;27294;27295;27299].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26827;lo_module_0_stmt_26809;lo_module_0_stmt_26810;lo_module_0_stmt_26811;lo_module_0_stmt_26812;lo_module_0_stmt_26813;lo_module_0_stmt_26814;lo_module_0_stmt_26815;lo_module_0_stmt_26816;lo_module_0_stmt_26817;lo_module_0_stmt_26818;lo_module_0_stmt_26819;lo_module_0_stmt_26820;lo_module_0_stmt_26821;lo_module_0_stmt_26822;lo_module_0_stmt_26823;lo_module_0_stmt_26824;lo_module_0_stmt_26828;lo_module_0_stmt_26847;lo_module_0_stmt_26829;lo_module_0_stmt_26830;lo_module_0_stmt_26831;lo_module_0_stmt_26832;lo_module_0_stmt_26833;lo_module_0_stmt_26834;lo_module_0_stmt_26835;lo_module_0_stmt_26836;lo_module_0_stmt_26837;lo_module_0_stmt_26838;lo_module_0_stmt_26839;lo_module_0_stmt_26840;lo_module_0_stmt_26841;lo_module_0_stmt_26842;lo_module_0_stmt_26843;lo_module_0_stmt_26844;lo_module_0_stmt_26848;lo_module_0_stmt_26876;lo_module_0_stmt_26852;lo_module_0_stmt_26853;lo_module_0_stmt_26854;lo_module_0_stmt_26855;lo_module_0_stmt_26856;lo_module_0_stmt_26857;lo_module_0_stmt_26858;lo_module_0_stmt_26859;lo_module_0_stmt_26860;lo_module_0_stmt_26861;lo_module_0_stmt_26862;lo_module_0_stmt_26863;lo_module_0_stmt_26864;lo_module_0_stmt_26865;lo_module_0_stmt_26866;lo_module_0_stmt_26867;lo_module_0_stmt_26868;lo_module_0_stmt_26869;lo_module_0_stmt_26870;lo_module_0_stmt_26871;lo_module_0_stmt_26872;lo_module_0_stmt_26873;lo_module_0_stmt_26877;lo_module_0_stmt_26904;lo_module_0_stmt_26880;lo_module_0_stmt_26881;lo_module_0_stmt_26882;lo_module_0_stmt_26883;lo_module_0_stmt_26884;lo_module_0_stmt_26885;lo_module_0_stmt_26886;lo_module_0_stmt_26887;lo_module_0_stmt_26888;lo_module_0_stmt_26889;lo_module_0_stmt_26890;lo_module_0_stmt_26891;lo_module_0_stmt_26892;lo_module_0_stmt_26893;lo_module_0_stmt_26894;lo_module_0_stmt_26895;lo_module_0_stmt_26896;lo_module_0_stmt_26897;lo_module_0_stmt_26898;lo_module_0_stmt_26899;lo_module_0_stmt_26900;lo_module_0_stmt_26901;lo_module_0_stmt_26905;lo_module_0_stmt_27233;lo_module_0_stmt_27119;lo_module_0_stmt_27122;lo_module_0_stmt_27125;lo_module_0_stmt_27128;lo_module_0_stmt_27131;lo_module_0_stmt_27134;lo_module_0_stmt_27135;lo_module_0_stmt_27136;lo_module_0_stmt_27137;lo_module_0_stmt_27138;lo_module_0_stmt_27139;lo_module_0_stmt_27140;lo_module_0_stmt_27141;lo_module_0_stmt_27142;lo_module_0_stmt_27149;lo_module_0_stmt_27156;lo_module_0_stmt_27163;lo_module_0_stmt_27170;lo_module_0_stmt_27177;lo_module_0_stmt_27184;lo_module_0_stmt_27189;lo_module_0_stmt_27190;lo_module_0_stmt_27191;lo_module_0_stmt_27192;lo_module_0_stmt_27193;lo_module_0_stmt_27194;lo_module_0_stmt_27195;lo_module_0_stmt_27196;lo_module_0_stmt_27197;lo_module_0_stmt_27198;lo_module_0_stmt_27199;lo_module_0_stmt_27200;lo_module_0_stmt_27201;lo_module_0_stmt_27202;lo_module_0_stmt_27203;lo_module_0_stmt_27204;lo_module_0_stmt_27205;lo_module_0_stmt_27206;lo_module_0_stmt_27207;lo_module_0_stmt_27208;lo_module_0_stmt_27209;lo_module_0_stmt_27210;lo_module_0_stmt_27211;lo_module_0_stmt_27212;lo_module_0_stmt_27213;lo_module_0_stmt_27214;lo_module_0_stmt_27215;lo_module_0_stmt_27216;lo_module_0_stmt_27217;lo_module_0_stmt_27218;lo_module_0_stmt_27219;lo_module_0_stmt_27220;lo_module_0_stmt_27221;lo_module_0_stmt_27222;lo_module_0_stmt_27223;lo_module_0_stmt_27224;lo_module_0_stmt_27225;lo_module_0_stmt_27226;lo_module_0_stmt_27227;lo_module_0_stmt_27228;lo_module_0_stmt_27229;lo_module_0_stmt_27230;lo_module_0_stmt_27234;lo_module_0_stmt_27241;lo_module_0_stmt_27235;lo_module_0_stmt_27236;lo_module_0_stmt_27237;lo_module_0_stmt_27238;lo_module_0_stmt_27242;lo_module_0_stmt_27249;lo_module_0_stmt_27243;lo_module_0_stmt_27244;lo_module_0_stmt_27245;lo_module_0_stmt_27246;lo_module_0_stmt_27250;lo_module_0_stmt_27257;lo_module_0_stmt_27251;lo_module_0_stmt_27252;lo_module_0_stmt_27253;lo_module_0_stmt_27254;lo_module_0_stmt_27258;lo_module_0_stmt_27265;lo_module_0_stmt_27259;lo_module_0_stmt_27260;lo_module_0_stmt_27261;lo_module_0_stmt_27262;lo_module_0_stmt_27266;lo_module_0_stmt_27273;lo_module_0_stmt_27267;lo_module_0_stmt_27268;lo_module_0_stmt_27269;lo_module_0_stmt_27270;lo_module_0_stmt_27274;lo_module_0_stmt_27298;lo_module_0_stmt_27279;lo_module_0_stmt_27280;lo_module_0_stmt_27281;lo_module_0_stmt_27282;lo_module_0_stmt_27284;lo_module_0_stmt_27285;lo_module_0_stmt_27286;lo_module_0_stmt_27287;lo_module_0_stmt_27288;lo_module_0_stmt_27289;lo_module_0_stmt_27290;lo_module_0_stmt_27291;lo_module_0_stmt_27292;lo_module_0_stmt_27293;lo_module_0_stmt_27294;lo_module_0_stmt_27295;lo_module_0_stmt_27299].
Definition required : seq (VarOrder.T * nat) := [::((75363%num),55);((75362%num),9);((75366%num),8);((75344%num),55);((75343%num),9);((75347%num),8);((75317%num),52);((75316%num),12);((75320%num),11);((75291%num),52);((75290%num),12);((75294%num),11);((75053%num),51);((75052%num),13);((75057%num),8);((75056%num),5);((75020%num),4);((75046%num),51);((75045%num),13);((75050%num),8);((75049%num),5);((75039%num),51);((75038%num),13);((75043%num),8);((75042%num),5);((75032%num),51);((75031%num),13);((75036%num),8);((75035%num),5);((75025%num),51);((75024%num),13);((75029%num),8);((75028%num),5);((75015%num),51);((75014%num),13);((75019%num),8);((75018%num),5);((74989%num),43);((74988%num),21);((74993%num),10);((74992%num),11);((74994%num),10)].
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
Local Transparent required.
Lemma t75363 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75363%num te = Fuint 55.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75362 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75362%num te = Fuint 9.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75366 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75366%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75344 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75344%num te = Fuint 55.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75343 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75343%num te = Fuint 9.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75347 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75347%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75317 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75317%num te = Fuint 52.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75316 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75316%num te = Fuint 12.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75320 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75320%num te = Fuint 11.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75291 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75291%num te = Fuint 52.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75290 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75290%num te = Fuint 12.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75294 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75294%num te = Fuint 11.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75053 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75053%num te = Fuint 51.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75052 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75052%num te = Fuint 13.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75057 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75057%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75056 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75056%num te = Fuint 5.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75020 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75020%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75046 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75046%num te = Fuint 51.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75045 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75045%num te = Fuint 13.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75050 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75050%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75049 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75049%num te = Fuint 5.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75039 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75039%num te = Fuint 51.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75038 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75038%num te = Fuint 13.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75043 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75043%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75042 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75042%num te = Fuint 5.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75032 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75032%num te = Fuint 51.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75031 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75031%num te = Fuint 13.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75036 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75036%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75035 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75035%num te = Fuint 5.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75025 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75025%num te = Fuint 51.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75024 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75024%num te = Fuint 13.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75029 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75029%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75028 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75028%num te = Fuint 5.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75015 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75015%num te = Fuint 51.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75014 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75014%num te = Fuint 13.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75019 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75019%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75018 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75018%num te = Fuint 5.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t74989 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 74989%num te = Fuint 43.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t74988 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 74988%num te = Fuint 21.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t74993 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 74993%num te = Fuint 10.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t74992 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 74992%num te = Fuint 11.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t74994 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 74994%num te = Fuint 10.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortOffsetTypes.
