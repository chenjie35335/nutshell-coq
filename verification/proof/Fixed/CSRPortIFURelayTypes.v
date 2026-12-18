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
Module CSRPortIFURelayTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::5709%num;5742%num;5743%num;5752%num;5758%num;5765%num;5782%num;5783%num;5858%num;5859%num;5865%num;6000%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_95951;lo_module_0_stmt_95952;lo_module_0_stmt_95369;lo_module_0_stmt_95386;lo_module_0_stmt_95382;lo_module_0_stmt_95384;lo_module_0_stmt_95198;lo_module_0_stmt_95225;lo_module_0_stmt_95385;lo_module_0_stmt_95387;lo_module_0_stmt_95392;lo_module_0_stmt_95404;lo_module_0_stmt_95405;lo_module_0_stmt_95401;lo_module_0_stmt_95406;lo_module_0_stmt_95407;lo_module_0_stmt_95408;lo_module_0_stmt_95194;lo_module_0_stmt_95243;lo_module_0_stmt_95193;lo_module_0_stmt_95244;lo_module_0_stmt_95402;lo_module_0_stmt_95192;lo_module_0_stmt_95246;lo_module_0_stmt_95403;lo_module_0_stmt_95409;lo_module_0_stmt_95410;lo_module_0_stmt_95411;lo_module_0_stmt_95415;lo_module_0_stmt_95317;lo_module_0_stmt_95334;lo_module_0_stmt_95330;lo_module_0_stmt_95332;lo_module_0_stmt_95333;lo_module_0_stmt_95335;lo_module_0_stmt_95340;lo_module_0_stmt_95352;lo_module_0_stmt_95353;lo_module_0_stmt_95349;lo_module_0_stmt_95354;lo_module_0_stmt_95355;lo_module_0_stmt_95356;lo_module_0_stmt_95350;lo_module_0_stmt_95351;lo_module_0_stmt_95357;lo_module_0_stmt_95358;lo_module_0_stmt_95359;lo_module_0_stmt_95416;lo_module_0_stmt_95417;lo_module_0_stmt_95265;lo_module_0_stmt_95282;lo_module_0_stmt_95278;lo_module_0_stmt_95280;lo_module_0_stmt_95281;lo_module_0_stmt_95283;lo_module_0_stmt_95288;lo_module_0_stmt_95300;lo_module_0_stmt_95301;lo_module_0_stmt_95297;lo_module_0_stmt_95302;lo_module_0_stmt_95303;lo_module_0_stmt_95304;lo_module_0_stmt_95298;lo_module_0_stmt_95299;lo_module_0_stmt_95305;lo_module_0_stmt_95306;lo_module_0_stmt_95307;lo_module_0_stmt_95412;lo_module_0_stmt_95209;lo_module_0_stmt_95227;lo_module_0_stmt_95222;lo_module_0_stmt_95224;lo_module_0_stmt_95226;lo_module_0_stmt_95228;lo_module_0_stmt_95233;lo_module_0_stmt_95248;lo_module_0_stmt_95249;lo_module_0_stmt_95242;lo_module_0_stmt_95250;lo_module_0_stmt_95251;lo_module_0_stmt_95252;lo_module_0_stmt_95245;lo_module_0_stmt_95247;lo_module_0_stmt_95253;lo_module_0_stmt_95254;lo_module_0_stmt_95255;lo_module_0_stmt_95413;lo_module_0_stmt_95414;lo_module_0_stmt_95418;lo_module_0_stmt_95421;lo_module_0_stmt_95422;lo_module_0_stmt_95423;lo_module_0_stmt_95953;lo_module_0_stmt_95954;lo_module_0_stmt_95419;lo_module_0_stmt_95420;lo_module_0_stmt_95488;lo_module_0_stmt_95490;lo_module_0_stmt_95491;lo_module_0_stmt_95489;lo_module_0_stmt_95492;lo_module_0_stmt_95493;lo_module_0_stmt_95494;lo_module_0_stmt_95495;lo_module_0_stmt_95496;lo_module_0_stmt_95497;lo_module_0_stmt_95498;lo_module_0_stmt_95486;lo_module_0_stmt_95499;lo_module_0_stmt_95500;lo_module_0_stmt_95501;lo_module_0_stmt_95502;lo_module_0_stmt_95503;lo_module_0_stmt_95504;lo_module_0_stmt_95505;lo_module_0_stmt_95506;lo_module_0_stmt_95507;lo_module_0_stmt_95508;lo_module_0_stmt_95509;lo_module_0_stmt_95510;lo_module_0_stmt_95485;lo_module_0_stmt_95511;lo_module_0_stmt_95512;lo_module_0_stmt_95513;lo_module_0_stmt_95514;lo_module_0_stmt_95515;lo_module_0_stmt_95516;lo_module_0_stmt_95517;lo_module_0_stmt_95518;lo_module_0_stmt_95519;lo_module_0_stmt_95520;lo_module_0_stmt_95521;lo_module_0_stmt_95522;lo_module_0_stmt_95523;lo_module_0_stmt_95524;lo_module_0_stmt_95955;lo_module_0_stmt_95956;lo_module_0_stmt_95957;lo_module_0_stmt_95958;lo_module_0_stmt_95959;lo_module_0_stmt_95960;lo_module_0_stmt_95961;lo_module_0_stmt_95962;lo_module_0_stmt_95963;lo_module_0_stmt_95964;lo_module_0_stmt_95942;lo_module_0_stmt_95943;lo_module_0_stmt_95944;lo_module_0_stmt_95945;lo_module_0_stmt_95946;lo_module_0_stmt_95947;lo_module_0_stmt_95948;lo_module_0_stmt_95949;lo_module_0_stmt_95950;lo_module_0_stmt_95966;lo_module_0_stmt_95967;lo_module_0_stmt_95968].
Definition positions : seq nat := [::95951;95952;95369;95386;95382;95384;95198;95225;95385;95387;95392;95404;95405;95401;95406;95407;95408;95194;95243;95193;95244;95402;95192;95246;95403;95409;95410;95411;95415;95317;95334;95330;95332;95333;95335;95340;95352;95353;95349;95354;95355;95356;95350;95351;95357;95358;95359;95416;95417;95265;95282;95278;95280;95281;95283;95288;95300;95301;95297;95302;95303;95304;95298;95299;95305;95306;95307;95412;95209;95227;95222;95224;95226;95228;95233;95248;95249;95242;95250;95251;95252;95245;95247;95253;95254;95255;95413;95414;95418;95421;95422;95423;95953;95954;95419;95420;95488;95490;95491;95489;95492;95493;95494;95495;95496;95497;95498;95486;95499;95500;95501;95502;95503;95504;95505;95506;95507;95508;95509;95510;95485;95511;95512;95513;95514;95515;95516;95517;95518;95519;95520;95521;95522;95523;95524;95955;95956;95957;95958;95959;95960;95961;95962;95963;95964;95942;95943;95944;95945;95946;95947;95948;95949;95950;95966;95967;95968].
Definition required : seq (VarOrder.T * nat) := [::(6027%num,1);(6640%num,1);(6639%num,1);(6646%num,1);(6648%num,1);(6651%num,1);(6650%num,1);(6652%num,1);(6647%num,1);(6642%num,1);(6644%num,1);(6643%num,1);(6641%num,1);(6645%num,1);(6649%num,1);(6653%num,1);(5758%num,1);(5752%num,1);(5765%num,1);(7077%num,1);(7078%num,1);(7079%num,1);(6638%num,1);(6661%num,1);(6657%num,1);(6660%num,1);(6659%num,1);(6658%num,1);(6656%num,1);(6654%num,1);(6655%num,1);(6026%num,1);(6636%num,1);(6635%num,1);(5783%num,1);(5782%num,1);(6003%num,1);(6001%num,1);(6018%num,1);(5859%num,1);(5865%num,1);(5858%num,1);(5709%num,1)].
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
End CSRPortIFURelayTypes.
