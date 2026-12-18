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
Module CSRPortIFUFaultTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::8351%num;8367%num;8409%num;75987%num;75988%num;75992%num;75994%num;76000%num;76001%num;76002%num;76003%num;76004%num;76005%num;76006%num;76007%num;76008%num;76009%num;76010%num;76011%num;76012%num;76013%num;76014%num;76015%num;76016%num;76017%num;76018%num;76019%num;76020%num;76021%num;76022%num;76023%num;76024%num;76025%num;76026%num;76027%num;76028%num;76029%num;76037%num;76039%num;76041%num;76053%num;76059%num;76067%num;76069%num;76071%num;76658%num;80167%num;80250%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_18325;lo_module_0_stmt_18326;lo_module_0_stmt_18327;lo_module_0_stmt_18317;lo_module_0_stmt_18318;lo_module_0_stmt_18328;lo_module_0_stmt_18342;lo_module_0_stmt_18387;lo_module_0_stmt_18402;lo_module_0_stmt_18417;lo_module_0_stmt_18435;lo_module_0_stmt_18443;lo_module_0_stmt_18451;lo_module_0_stmt_18459;lo_module_0_stmt_18468;lo_module_0_stmt_18478;lo_module_0_stmt_18488;lo_module_0_stmt_20420;lo_module_0_stmt_20785;lo_module_0_stmt_20786;lo_module_0_stmt_20787;lo_module_0_stmt_20418;lo_module_0_stmt_20782;lo_module_0_stmt_20783;lo_module_0_stmt_20784;lo_module_0_stmt_20788;lo_module_0_stmt_20746;lo_module_0_stmt_20747;lo_module_0_stmt_19773;lo_module_0_stmt_20366;lo_module_0_stmt_20367;lo_module_0_stmt_20368;lo_module_0_stmt_20369;lo_module_0_stmt_20370;lo_module_0_stmt_20748;lo_module_0_stmt_20778;lo_module_0_stmt_20779;lo_module_0_stmt_20780;lo_module_0_stmt_20749;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20775;lo_module_0_stmt_20752;lo_module_0_stmt_20753;lo_module_0_stmt_20754;lo_module_0_stmt_20776;lo_module_0_stmt_20777;lo_module_0_stmt_20781;lo_module_0_stmt_20789;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20772;lo_module_0_stmt_20767;lo_module_0_stmt_20768;lo_module_0_stmt_20769;lo_module_0_stmt_20773;lo_module_0_stmt_20361;lo_module_0_stmt_20362;lo_module_0_stmt_20363;lo_module_0_stmt_20364;lo_module_0_stmt_20365;lo_module_0_stmt_20745;lo_module_0_stmt_20763;lo_module_0_stmt_20262;lo_module_0_stmt_20264;lo_module_0_stmt_20266;lo_module_0_stmt_20268;lo_module_0_stmt_20270;lo_module_0_stmt_20272;lo_module_0_stmt_20274;lo_module_0_stmt_20276;lo_module_0_stmt_20278;lo_module_0_stmt_20280;lo_module_0_stmt_20282;lo_module_0_stmt_20284;lo_module_0_stmt_20286;lo_module_0_stmt_20288;lo_module_0_stmt_20290;lo_module_0_stmt_20292;lo_module_0_stmt_20294;lo_module_0_stmt_20296;lo_module_0_stmt_20298;lo_module_0_stmt_20300;lo_module_0_stmt_20302;lo_module_0_stmt_20304;lo_module_0_stmt_20306;lo_module_0_stmt_20308;lo_module_0_stmt_20310;lo_module_0_stmt_20312;lo_module_0_stmt_20314;lo_module_0_stmt_20316;lo_module_0_stmt_20318;lo_module_0_stmt_20320;lo_module_0_stmt_20322;lo_module_0_stmt_20324;lo_module_0_stmt_20326;lo_module_0_stmt_20328;lo_module_0_stmt_20330;lo_module_0_stmt_20332;lo_module_0_stmt_20334;lo_module_0_stmt_20755;lo_module_0_stmt_19969;lo_module_0_stmt_19970;lo_module_0_stmt_19962;lo_module_0_stmt_19963;lo_module_0_stmt_19964;lo_module_0_stmt_19952;lo_module_0_stmt_19953;lo_module_0_stmt_19954;lo_module_0_stmt_19958;lo_module_0_stmt_19959;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19965;lo_module_0_stmt_19966;lo_module_0_stmt_19967;lo_module_0_stmt_19968;lo_module_0_stmt_19976;lo_module_0_stmt_19977;lo_module_0_stmt_19978;lo_module_0_stmt_19971;lo_module_0_stmt_19972;lo_module_0_stmt_19973;lo_module_0_stmt_19974;lo_module_0_stmt_19975;lo_module_0_stmt_19979;lo_module_0_stmt_19980;lo_module_0_stmt_19981;lo_module_0_stmt_20756;lo_module_0_stmt_20757;lo_module_0_stmt_20758;lo_module_0_stmt_20759;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20760;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20766;lo_module_0_stmt_20774;lo_module_0_stmt_20790;lo_module_0_stmt_20802;lo_module_0_stmt_20801;lo_module_0_stmt_20803;lo_module_0_stmt_20799;lo_module_0_stmt_20798;lo_module_0_stmt_20800;lo_module_0_stmt_20804;lo_module_0_stmt_20795;lo_module_0_stmt_20794;lo_module_0_stmt_20796;lo_module_0_stmt_20792;lo_module_0_stmt_20791;lo_module_0_stmt_20793;lo_module_0_stmt_20797;lo_module_0_stmt_20805;lo_module_0_stmt_20806;lo_module_0_stmt_20807;lo_module_0_stmt_20740;lo_module_0_stmt_20741;lo_module_0_stmt_20738;lo_module_0_stmt_20739;lo_module_0_stmt_20742;lo_module_0_stmt_20735;lo_module_0_stmt_20736;lo_module_0_stmt_20733;lo_module_0_stmt_20734;lo_module_0_stmt_20737;lo_module_0_stmt_20743;lo_module_0_stmt_20744;lo_module_0_stmt_20840;lo_module_0_stmt_20841;lo_module_0_stmt_23030;lo_module_0_stmt_23031].
Definition positions : seq nat := [::18325;18326;18327;18317;18318;18328;18342;18387;18402;18417;18435;18443;18451;18459;18468;18478;18488;20420;20785;20786;20787;20418;20782;20783;20784;20788;20746;20747;19773;20366;20367;20368;20369;20370;20748;20778;20779;20780;20749;20750;20751;20775;20752;20753;20754;20776;20777;20781;20789;20770;20771;20772;20767;20768;20769;20773;20361;20362;20363;20364;20365;20745;20763;20262;20264;20266;20268;20270;20272;20274;20276;20278;20280;20282;20284;20286;20288;20290;20292;20294;20296;20298;20300;20302;20304;20306;20308;20310;20312;20314;20316;20318;20320;20322;20324;20326;20328;20330;20332;20334;20755;19969;19970;19962;19963;19964;19952;19953;19954;19958;19959;19960;19961;19965;19966;19967;19968;19976;19977;19978;19971;19972;19973;19974;19975;19979;19980;19981;20756;20757;20758;20759;20764;20765;20760;20761;20762;20766;20774;20790;20802;20801;20803;20799;20798;20800;20804;20795;20794;20796;20792;20791;20793;20797;20805;20806;20807;20740;20741;20738;20739;20742;20735;20736;20733;20734;20737;20743;20744;20840;20841;23030;23031].
Definition required : seq (VarOrder.T * nat) := [::(80226%num,1);(76059%num,1);(76024%num,1);(76021%num,1);(77895%num,1);(75994%num,1);(75993%num,1);(76497%num,1);(8409%num,1);(78461%num,1);(8351%num,1);(8367%num,3)].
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
End CSRPortIFUFaultTypes.
