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
Module CSRPortIFUSatpTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::76039%num;76549%num;76551%num;76553%num;76555%num;76557%num;76559%num;76561%num;76563%num;76565%num;76567%num;76569%num;76571%num;76573%num;76575%num;76577%num;76579%num;76581%num;76583%num;76585%num;76589%num;76591%num;76593%num;76595%num;76597%num;76599%num;76601%num;76603%num;76605%num;76607%num;76609%num;76652%num;76654%num;76656%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_19937;lo_module_0_stmt_19723;lo_module_0_stmt_19777;lo_module_0_stmt_19778;lo_module_0_stmt_19721;lo_module_0_stmt_19780;lo_module_0_stmt_19781;lo_module_0_stmt_19782;lo_module_0_stmt_19768;lo_module_0_stmt_19784;lo_module_0_stmt_19785;lo_module_0_stmt_19786;lo_module_0_stmt_19762;lo_module_0_stmt_19788;lo_module_0_stmt_19789;lo_module_0_stmt_19790;lo_module_0_stmt_19690;lo_module_0_stmt_19792;lo_module_0_stmt_19793;lo_module_0_stmt_19794;lo_module_0_stmt_19729;lo_module_0_stmt_19796;lo_module_0_stmt_19797;lo_module_0_stmt_19798;lo_module_0_stmt_19686;lo_module_0_stmt_19800;lo_module_0_stmt_19801;lo_module_0_stmt_19802;lo_module_0_stmt_19692;lo_module_0_stmt_19804;lo_module_0_stmt_19805;lo_module_0_stmt_19806;lo_module_0_stmt_19742;lo_module_0_stmt_19808;lo_module_0_stmt_19809;lo_module_0_stmt_19810;lo_module_0_stmt_19736;lo_module_0_stmt_19812;lo_module_0_stmt_19813;lo_module_0_stmt_19814;lo_module_0_stmt_19722;lo_module_0_stmt_19816;lo_module_0_stmt_19817;lo_module_0_stmt_19818;lo_module_0_stmt_19820;lo_module_0_stmt_19821;lo_module_0_stmt_19822;lo_module_0_stmt_19593;lo_module_0_stmt_19713;lo_module_0_stmt_19592;lo_module_0_stmt_19714;lo_module_0_stmt_19715;lo_module_0_stmt_19591;lo_module_0_stmt_19716;lo_module_0_stmt_19717;lo_module_0_stmt_19590;lo_module_0_stmt_19708;lo_module_0_stmt_19589;lo_module_0_stmt_19709;lo_module_0_stmt_19710;lo_module_0_stmt_19588;lo_module_0_stmt_19711;lo_module_0_stmt_19712;lo_module_0_stmt_19718;lo_module_0_stmt_19587;lo_module_0_stmt_19702;lo_module_0_stmt_19586;lo_module_0_stmt_19703;lo_module_0_stmt_19704;lo_module_0_stmt_19585;lo_module_0_stmt_19705;lo_module_0_stmt_19706;lo_module_0_stmt_19584;lo_module_0_stmt_19697;lo_module_0_stmt_19583;lo_module_0_stmt_19698;lo_module_0_stmt_19699;lo_module_0_stmt_19582;lo_module_0_stmt_19700;lo_module_0_stmt_19701;lo_module_0_stmt_19707;lo_module_0_stmt_19719;lo_module_0_stmt_19824;lo_module_0_stmt_19825;lo_module_0_stmt_19826;lo_module_0_stmt_19650;lo_module_0_stmt_19828;lo_module_0_stmt_19829;lo_module_0_stmt_19830;lo_module_0_stmt_19734;lo_module_0_stmt_19832;lo_module_0_stmt_19833;lo_module_0_stmt_19834;lo_module_0_stmt_19732;lo_module_0_stmt_19836;lo_module_0_stmt_19837;lo_module_0_stmt_19838;lo_module_0_stmt_19673;lo_module_0_stmt_19840;lo_module_0_stmt_19841;lo_module_0_stmt_19842;lo_module_0_stmt_19772;lo_module_0_stmt_19844;lo_module_0_stmt_19845;lo_module_0_stmt_19846;lo_module_0_stmt_19696;lo_module_0_stmt_19848;lo_module_0_stmt_19849;lo_module_0_stmt_19850;lo_module_0_stmt_19728;lo_module_0_stmt_19852;lo_module_0_stmt_19853;lo_module_0_stmt_19854;lo_module_0_stmt_19726;lo_module_0_stmt_19856;lo_module_0_stmt_19857;lo_module_0_stmt_19858;lo_module_0_stmt_19671;lo_module_0_stmt_19860;lo_module_0_stmt_19861;lo_module_0_stmt_19862;lo_module_0_stmt_19766;lo_module_0_stmt_19864;lo_module_0_stmt_19865;lo_module_0_stmt_19866;lo_module_0_stmt_19752;lo_module_0_stmt_19753;lo_module_0_stmt_19750;lo_module_0_stmt_19751;lo_module_0_stmt_19754;lo_module_0_stmt_19747;lo_module_0_stmt_19748;lo_module_0_stmt_19745;lo_module_0_stmt_19746;lo_module_0_stmt_19749;lo_module_0_stmt_19755;lo_module_0_stmt_19756;lo_module_0_stmt_19868;lo_module_0_stmt_19869;lo_module_0_stmt_19870;lo_module_0_stmt_19675;lo_module_0_stmt_19872;lo_module_0_stmt_19873;lo_module_0_stmt_19874;lo_module_0_stmt_19764;lo_module_0_stmt_19876;lo_module_0_stmt_19877;lo_module_0_stmt_19878;lo_module_0_stmt_19730;lo_module_0_stmt_19880;lo_module_0_stmt_19881;lo_module_0_stmt_19882;lo_module_0_stmt_19770;lo_module_0_stmt_19884;lo_module_0_stmt_19885;lo_module_0_stmt_19886;lo_module_0_stmt_19724;lo_module_0_stmt_19888;lo_module_0_stmt_19889;lo_module_0_stmt_19890;lo_module_0_stmt_19760;lo_module_0_stmt_19892;lo_module_0_stmt_19893;lo_module_0_stmt_19894;lo_module_0_stmt_19738;lo_module_0_stmt_19896;lo_module_0_stmt_19897;lo_module_0_stmt_19898;lo_module_0_stmt_19725;lo_module_0_stmt_19900;lo_module_0_stmt_19901;lo_module_0_stmt_19902;lo_module_0_stmt_19740;lo_module_0_stmt_19904;lo_module_0_stmt_19905;lo_module_0_stmt_19906;lo_module_0_stmt_19744;lo_module_0_stmt_19908;lo_module_0_stmt_19909;lo_module_0_stmt_19910;lo_module_0_stmt_19688;lo_module_0_stmt_19912;lo_module_0_stmt_19913;lo_module_0_stmt_19914;lo_module_0_stmt_19758;lo_module_0_stmt_19916;lo_module_0_stmt_19917;lo_module_0_stmt_19918;lo_module_0_stmt_19694;lo_module_0_stmt_19920;lo_module_0_stmt_19921;lo_module_0_stmt_19922;lo_module_0_stmt_19923;lo_module_0_stmt_19924;lo_module_0_stmt_19925;lo_module_0_stmt_19938;lo_module_0_stmt_19943;lo_module_0_stmt_19926;lo_module_0_stmt_19927;lo_module_0_stmt_19939;lo_module_0_stmt_19944;lo_module_0_stmt_19774;lo_module_0_stmt_19775;lo_module_0_stmt_19940;lo_module_0_stmt_19945;lo_module_0_stmt_19928;lo_module_0_stmt_19941;lo_module_0_stmt_19946;lo_module_0_stmt_19929;lo_module_0_stmt_19930;lo_module_0_stmt_19942;lo_module_0_stmt_19947;lo_module_0_stmt_19948;lo_module_0_stmt_19720;lo_module_0_stmt_19986;lo_module_0_stmt_19987;lo_module_0_stmt_19988;lo_module_0_stmt_19989;lo_module_0_stmt_19990].
Definition positions : seq nat := [::19937;19723;19777;19778;19721;19780;19781;19782;19768;19784;19785;19786;19762;19788;19789;19790;19690;19792;19793;19794;19729;19796;19797;19798;19686;19800;19801;19802;19692;19804;19805;19806;19742;19808;19809;19810;19736;19812;19813;19814;19722;19816;19817;19818;19820;19821;19822;19593;19713;19592;19714;19715;19591;19716;19717;19590;19708;19589;19709;19710;19588;19711;19712;19718;19587;19702;19586;19703;19704;19585;19705;19706;19584;19697;19583;19698;19699;19582;19700;19701;19707;19719;19824;19825;19826;19650;19828;19829;19830;19734;19832;19833;19834;19732;19836;19837;19838;19673;19840;19841;19842;19772;19844;19845;19846;19696;19848;19849;19850;19728;19852;19853;19854;19726;19856;19857;19858;19671;19860;19861;19862;19766;19864;19865;19866;19752;19753;19750;19751;19754;19747;19748;19745;19746;19749;19755;19756;19868;19869;19870;19675;19872;19873;19874;19764;19876;19877;19878;19730;19880;19881;19882;19770;19884;19885;19886;19724;19888;19889;19890;19760;19892;19893;19894;19738;19896;19897;19898;19725;19900;19901;19902;19740;19904;19905;19906;19744;19908;19909;19910;19688;19912;19913;19914;19758;19916;19917;19918;19694;19920;19921;19922;19923;19924;19925;19938;19943;19926;19927;19939;19944;19774;19775;19940;19945;19928;19941;19946;19929;19930;19942;19947;19948;19720;19986;19987;19988;19989;19990].
Definition required : seq (VarOrder.T * nat) := [::(76565%num,64);(79234%num,64);(76669%num,64)].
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
End CSRPortIFUSatpTypes.
