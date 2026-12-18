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
Module CSRPortAbsentTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(76038%num)].
Definition positions : seq nat := [::19773;20333;20331;20329;20327;20325;20323;20321;20319;20317;20315;20313;20311;20309;20307;20305;20303;20301;20299;20297;20295;20293;20291;20289;20287;20285;20283;20281;20279;20277;20275;20273;20271;20269;20267;20265;20263;20261;20262;20264;20266;20268;20270;20272;20274;20276;20278;20280;20282;20284;20286;20288;20290;20292;20294;20296;20298;20300;20302;20304;20306;20308;20310;20312;20314;20316;20318;20320;20322;20324;20326;20328;20330;20332;20334].
Definition ss : seq C.stmt := [::lo_module_0_stmt_19773;lo_module_0_stmt_20333;lo_module_0_stmt_20331;lo_module_0_stmt_20329;lo_module_0_stmt_20327;lo_module_0_stmt_20325;lo_module_0_stmt_20323;lo_module_0_stmt_20321;lo_module_0_stmt_20319;lo_module_0_stmt_20317;lo_module_0_stmt_20315;lo_module_0_stmt_20313;lo_module_0_stmt_20311;lo_module_0_stmt_20309;lo_module_0_stmt_20307;lo_module_0_stmt_20305;lo_module_0_stmt_20303;lo_module_0_stmt_20301;lo_module_0_stmt_20299;lo_module_0_stmt_20297;lo_module_0_stmt_20295;lo_module_0_stmt_20293;lo_module_0_stmt_20291;lo_module_0_stmt_20289;lo_module_0_stmt_20287;lo_module_0_stmt_20285;lo_module_0_stmt_20283;lo_module_0_stmt_20281;lo_module_0_stmt_20279;lo_module_0_stmt_20277;lo_module_0_stmt_20275;lo_module_0_stmt_20273;lo_module_0_stmt_20271;lo_module_0_stmt_20269;lo_module_0_stmt_20267;lo_module_0_stmt_20265;lo_module_0_stmt_20263;lo_module_0_stmt_20261;lo_module_0_stmt_20262;lo_module_0_stmt_20264;lo_module_0_stmt_20266;lo_module_0_stmt_20268;lo_module_0_stmt_20270;lo_module_0_stmt_20272;lo_module_0_stmt_20274;lo_module_0_stmt_20276;lo_module_0_stmt_20278;lo_module_0_stmt_20280;lo_module_0_stmt_20282;lo_module_0_stmt_20284;lo_module_0_stmt_20286;lo_module_0_stmt_20288;lo_module_0_stmt_20290;lo_module_0_stmt_20292;lo_module_0_stmt_20294;lo_module_0_stmt_20296;lo_module_0_stmt_20298;lo_module_0_stmt_20300;lo_module_0_stmt_20302;lo_module_0_stmt_20304;lo_module_0_stmt_20306;lo_module_0_stmt_20308;lo_module_0_stmt_20310;lo_module_0_stmt_20312;lo_module_0_stmt_20314;lo_module_0_stmt_20316;lo_module_0_stmt_20318;lo_module_0_stmt_20320;lo_module_0_stmt_20322;lo_module_0_stmt_20324;lo_module_0_stmt_20326;lo_module_0_stmt_20328;lo_module_0_stmt_20330;lo_module_0_stmt_20332;lo_module_0_stmt_20334].
Definition required : seq (VarOrder.T * nat) := [::((76038%num),64);((78898%num),12);((78940%num),1);((78942%num),1);((78944%num),1);((78946%num),1);((78948%num),1);((78950%num),1);((78952%num),1);((78954%num),1);((78956%num),1);((78958%num),1);((78960%num),1);((78962%num),1);((78964%num),1);((78966%num),1);((78968%num),1);((78970%num),1);((78972%num),1);((78974%num),1);((78976%num),1);((78978%num),1);((78980%num),1);((78982%num),1);((78984%num),1);((78986%num),1);((78988%num),1);((78990%num),1);((78992%num),1);((78994%num),1);((78996%num),1);((78998%num),1);((79000%num),1);((79002%num),1);((79004%num),1);((79006%num),1);((79008%num),1);((79010%num),1);((79011%num),1);((79009%num),1);((79007%num),1);((79005%num),1);((79003%num),1);((79001%num),1);((78999%num),1);((78997%num),1);((78995%num),1);((78993%num),1);((78991%num),1);((78989%num),1);((78987%num),1);((78985%num),1);((78983%num),1);((78981%num),1);((78979%num),1);((78977%num),1);((78975%num),1);((78973%num),1);((78971%num),1);((78969%num),1);((78967%num),1);((78965%num),1);((78963%num),1);((78961%num),1);((78959%num),1);((78957%num),1);((78955%num),1);((78953%num),1);((78951%num),1);((78949%num),1);((78947%num),1);((78945%num),1);((78943%num),1);((78941%num),1);((78939%num),1);((78533%num),1)].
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
Lemma t76038 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76038%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78898 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78898%num te = Fuint 12.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78940 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78940%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78942 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78942%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78944 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78944%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78946 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78946%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78948 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78948%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78950 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78950%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78952 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78952%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78954 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78954%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78956 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78956%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78958 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78958%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78960 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78960%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78962 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78962%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78964 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78964%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78966 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78966%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78968 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78968%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78970 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78970%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78972 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78972%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78974 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78974%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78976 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78976%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78978 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78978%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78980 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78980%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78982 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78982%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78984 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78984%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78986 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78986%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78988 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78988%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78990 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78990%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78992 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78992%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78994 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78994%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78996 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78996%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78998 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78998%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79000 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79000%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79002 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79002%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79004 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79004%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79006 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79006%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79008 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79008%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79010 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79010%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79011 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79011%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79009 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79009%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79007 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79007%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79005 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79005%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79003 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79003%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t79001 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 79001%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78999 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78999%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78997 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78997%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78995 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78995%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78993 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78993%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78991 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78991%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78989 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78989%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78987 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78987%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78985 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78985%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78983 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78983%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78981 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78981%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78979 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78979%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78977 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78977%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78975 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78975%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78973 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78973%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78971 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78971%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78969 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78969%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78967 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78967%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78965 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78965%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78963 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78963%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78961 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78961%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78959 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78959%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78957 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78957%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78955 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78955%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78953 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78953%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78951 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78951%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78949 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78949%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78947 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78947%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78945 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78945%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78943 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78943%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78941 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78941%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78939 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78939%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78533 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78533%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortAbsentTypes.
