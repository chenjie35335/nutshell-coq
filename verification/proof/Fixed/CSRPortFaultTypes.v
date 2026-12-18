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
Module CSRPortFaultTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(75987%num);(75988%num);(76658%num);(76041%num);(76037%num);(75992%num);(76039%num);(76012%num);(76013%num);(76014%num);(76015%num);(76016%num);(76017%num);(76018%num);(76019%num);(76020%num);(76022%num);(76023%num);(76025%num);(76026%num);(76027%num);(76028%num);(76029%num)].
Definition positions : seq nat := [::20420;20785;20786;20787;20418;20782;20783;20784;20788;20746;20747;19773;20366;20367;20368;20369;20370;20748;20778;20779;20780;20749;20750;20751;20775;20752;20753;20754;20776;20777;20781;20789;20770;20771;20772;20767;20768;20769;20773;20361;20362;20363;20364;20365;20745;20763;20262;20264;20266;20268;20270;20272;20274;20276;20278;20280;20282;20284;20286;20288;20290;20292;20294;20296;20298;20300;20302;20304;20306;20308;20310;20312;20314;20316;20318;20320;20322;20324;20326;20328;20330;20332;20334;20755;19969;19970;19962;19963;19964;19952;19953;19954;19958;19959;19960;19961;19965;19966;19967;19968;19976;19977;19978;19971;19972;19973;19974;19975;19979;19980;19981;20756;20757;20758;20759;20764;20765;20760;20761;20762;20766;20774;20790;20802;20801;20803;20799;20798;20800;20804;20795;20794;20796;20792;20791;20793;20797;20805;20806;20416;20417;20419;20421;20462;20463;20464].
Definition ss : seq C.stmt := [::lo_module_0_stmt_20420;lo_module_0_stmt_20785;lo_module_0_stmt_20786;lo_module_0_stmt_20787;lo_module_0_stmt_20418;lo_module_0_stmt_20782;lo_module_0_stmt_20783;lo_module_0_stmt_20784;lo_module_0_stmt_20788;lo_module_0_stmt_20746;lo_module_0_stmt_20747;lo_module_0_stmt_19773;lo_module_0_stmt_20366;lo_module_0_stmt_20367;lo_module_0_stmt_20368;lo_module_0_stmt_20369;lo_module_0_stmt_20370;lo_module_0_stmt_20748;lo_module_0_stmt_20778;lo_module_0_stmt_20779;lo_module_0_stmt_20780;lo_module_0_stmt_20749;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20775;lo_module_0_stmt_20752;lo_module_0_stmt_20753;lo_module_0_stmt_20754;lo_module_0_stmt_20776;lo_module_0_stmt_20777;lo_module_0_stmt_20781;lo_module_0_stmt_20789;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20772;lo_module_0_stmt_20767;lo_module_0_stmt_20768;lo_module_0_stmt_20769;lo_module_0_stmt_20773;lo_module_0_stmt_20361;lo_module_0_stmt_20362;lo_module_0_stmt_20363;lo_module_0_stmt_20364;lo_module_0_stmt_20365;lo_module_0_stmt_20745;lo_module_0_stmt_20763;lo_module_0_stmt_20262;lo_module_0_stmt_20264;lo_module_0_stmt_20266;lo_module_0_stmt_20268;lo_module_0_stmt_20270;lo_module_0_stmt_20272;lo_module_0_stmt_20274;lo_module_0_stmt_20276;lo_module_0_stmt_20278;lo_module_0_stmt_20280;lo_module_0_stmt_20282;lo_module_0_stmt_20284;lo_module_0_stmt_20286;lo_module_0_stmt_20288;lo_module_0_stmt_20290;lo_module_0_stmt_20292;lo_module_0_stmt_20294;lo_module_0_stmt_20296;lo_module_0_stmt_20298;lo_module_0_stmt_20300;lo_module_0_stmt_20302;lo_module_0_stmt_20304;lo_module_0_stmt_20306;lo_module_0_stmt_20308;lo_module_0_stmt_20310;lo_module_0_stmt_20312;lo_module_0_stmt_20314;lo_module_0_stmt_20316;lo_module_0_stmt_20318;lo_module_0_stmt_20320;lo_module_0_stmt_20322;lo_module_0_stmt_20324;lo_module_0_stmt_20326;lo_module_0_stmt_20328;lo_module_0_stmt_20330;lo_module_0_stmt_20332;lo_module_0_stmt_20334;lo_module_0_stmt_20755;lo_module_0_stmt_19969;lo_module_0_stmt_19970;lo_module_0_stmt_19962;lo_module_0_stmt_19963;lo_module_0_stmt_19964;lo_module_0_stmt_19952;lo_module_0_stmt_19953;lo_module_0_stmt_19954;lo_module_0_stmt_19958;lo_module_0_stmt_19959;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19965;lo_module_0_stmt_19966;lo_module_0_stmt_19967;lo_module_0_stmt_19968;lo_module_0_stmt_19976;lo_module_0_stmt_19977;lo_module_0_stmt_19978;lo_module_0_stmt_19971;lo_module_0_stmt_19972;lo_module_0_stmt_19973;lo_module_0_stmt_19974;lo_module_0_stmt_19975;lo_module_0_stmt_19979;lo_module_0_stmt_19980;lo_module_0_stmt_19981;lo_module_0_stmt_20756;lo_module_0_stmt_20757;lo_module_0_stmt_20758;lo_module_0_stmt_20759;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20760;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20766;lo_module_0_stmt_20774;lo_module_0_stmt_20790;lo_module_0_stmt_20802;lo_module_0_stmt_20801;lo_module_0_stmt_20803;lo_module_0_stmt_20799;lo_module_0_stmt_20798;lo_module_0_stmt_20800;lo_module_0_stmt_20804;lo_module_0_stmt_20795;lo_module_0_stmt_20794;lo_module_0_stmt_20796;lo_module_0_stmt_20792;lo_module_0_stmt_20791;lo_module_0_stmt_20793;lo_module_0_stmt_20797;lo_module_0_stmt_20805;lo_module_0_stmt_20806;lo_module_0_stmt_20416;lo_module_0_stmt_20417;lo_module_0_stmt_20419;lo_module_0_stmt_20421;lo_module_0_stmt_20462;lo_module_0_stmt_20463;lo_module_0_stmt_20464].
Definition required : seq (VarOrder.T * nat) := [::((78466%num),16);((78493%num),16);((78509%num),8);((78511%num),4);((78513%num),2);((78417%num),1);((78342%num),1);((75987%num),1);((78416%num),1);((78512%num),2);((78419%num),1);((78344%num),1);((75988%num),1);((78418%num),1);((78510%num),4);((78515%num),2);((78423%num),1);((78516%num),1);((78422%num),1);((78514%num),2);((78425%num),1);((78518%num),1);((78424%num),1);((78517%num),1);((78508%num),8);((78520%num),4);((78522%num),2);((78431%num),1);((78430%num),1);((78521%num),2);((78433%num),1);((78432%num),1);((78519%num),4);((78524%num),2);((78437%num),1);((78526%num),1);((78436%num),1);((78525%num),1);((78523%num),2);((78439%num),1);((78438%num),1);((78492%num),16);((78495%num),8);((78497%num),4);((78499%num),2);((76012%num),1);((76013%num),1);((78498%num),2);((76014%num),1);((76015%num),1);((78496%num),4);((78501%num),2);((76016%num),1);((76017%num),1);((78500%num),2);((76018%num),1);((76019%num),1);((78494%num),8);((78503%num),4);((78505%num),2);((76020%num),1);((76022%num),1);((78504%num),2);((76023%num),1);((76025%num),1);((78502%num),4);((78507%num),2);((76026%num),1);((76027%num),1);((78506%num),2);((76028%num),1);((76029%num),1);((78833%num),1);((78868%num),1);((78345%num),1);((78869%num),1);((76041%num),1);((78813%num),1);((78340%num),1);((78338%num),1)].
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
Lemma t78466 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78466%num te = Fuint 16.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78493 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78493%num te = Fuint 16.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78509 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78509%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78511 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78511%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78513 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78513%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78417 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78417%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78342 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78342%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75987 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75987%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78416 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78416%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78512 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78512%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78419 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78419%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78344 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78344%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75988 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75988%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78418 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78418%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78510 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78510%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78515 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78515%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78423 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78423%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78516 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78516%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78422 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78422%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78514 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78514%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78425 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78425%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78518 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78518%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78424 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78424%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78517 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78517%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78508 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78508%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78520 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78520%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78522 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78522%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78431 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78431%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78430 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78430%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78521 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78521%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78433 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78433%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78432 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78432%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78519 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78519%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78524 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78524%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78437 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78437%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78526 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78526%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78436 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78436%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78525 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78525%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78523 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78523%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78439 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78439%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78438 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78438%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78492 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78492%num te = Fuint 16.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78495 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78495%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78497 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78497%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78499 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78499%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76012 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76012%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76013 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76013%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78498 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78498%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76014 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76014%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76015 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76015%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78496 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78496%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78501 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78501%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76016 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76016%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76017 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76017%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78500 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78500%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76018 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76018%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76019 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76019%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78494 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78494%num te = Fuint 8.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78503 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78503%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78505 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78505%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76020 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76020%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76022 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76022%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78504 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78504%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76023 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76023%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76025 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76025%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78502 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78502%num te = Fuint 4.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78507 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78507%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76026 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76026%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76027 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76027%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78506 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78506%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76028 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76028%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76029 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76029%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78833 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78833%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78868 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78868%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78345 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78345%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78869 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78869%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76041 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76041%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78813 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78813%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78340 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78340%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78338 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78338%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortFaultTypes.
