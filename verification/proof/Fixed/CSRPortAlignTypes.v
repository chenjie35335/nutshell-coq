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
Module CSRPortAlignTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::].
Definition positions : seq nat := [::32639;32640;32641;32644;32645;32646;32647;32648;32649;32650;32651;32652;32653;32654;32655;32656;32618;32619;32620;32626;32627;32628;32629;32630;32631;32632;32633;32634;32635;32636;32637;32638;32600;32601;32602;32605;32606;32607;32608;32609;32610;32611;32612;32613;32614;32615;32616;32617;32579;32580;32581;32584;32585;32586;32587;32588;32589;32590;32591;32592;32593;32594;32595;32596;32558;32559;32560;32563;32564;32565;32566;32567;32568;32569;32570;32571;32572;32573;32574;32575;32535;32536;32537;32540;32541;32542;32543;32544;32545;32546;32547;32548;32549;32550;32551;32552;32512;32513;32514;32517;32518;32519;32520;32521;32522;32523;32524;32525;32526;32527;32528;32529;32490;32491;32492;32496;32497;32498;32499;32500;32501;32502;32503;32504;32505;32506;32507;32508].
Definition ss : seq C.stmt := [::lo_module_0_stmt_32639;lo_module_0_stmt_32640;lo_module_0_stmt_32641;lo_module_0_stmt_32644;lo_module_0_stmt_32645;lo_module_0_stmt_32646;lo_module_0_stmt_32647;lo_module_0_stmt_32648;lo_module_0_stmt_32649;lo_module_0_stmt_32650;lo_module_0_stmt_32651;lo_module_0_stmt_32652;lo_module_0_stmt_32653;lo_module_0_stmt_32654;lo_module_0_stmt_32655;lo_module_0_stmt_32656;lo_module_0_stmt_32618;lo_module_0_stmt_32619;lo_module_0_stmt_32620;lo_module_0_stmt_32626;lo_module_0_stmt_32627;lo_module_0_stmt_32628;lo_module_0_stmt_32629;lo_module_0_stmt_32630;lo_module_0_stmt_32631;lo_module_0_stmt_32632;lo_module_0_stmt_32633;lo_module_0_stmt_32634;lo_module_0_stmt_32635;lo_module_0_stmt_32636;lo_module_0_stmt_32637;lo_module_0_stmt_32638;lo_module_0_stmt_32600;lo_module_0_stmt_32601;lo_module_0_stmt_32602;lo_module_0_stmt_32605;lo_module_0_stmt_32606;lo_module_0_stmt_32607;lo_module_0_stmt_32608;lo_module_0_stmt_32609;lo_module_0_stmt_32610;lo_module_0_stmt_32611;lo_module_0_stmt_32612;lo_module_0_stmt_32613;lo_module_0_stmt_32614;lo_module_0_stmt_32615;lo_module_0_stmt_32616;lo_module_0_stmt_32617;lo_module_0_stmt_32579;lo_module_0_stmt_32580;lo_module_0_stmt_32581;lo_module_0_stmt_32584;lo_module_0_stmt_32585;lo_module_0_stmt_32586;lo_module_0_stmt_32587;lo_module_0_stmt_32588;lo_module_0_stmt_32589;lo_module_0_stmt_32590;lo_module_0_stmt_32591;lo_module_0_stmt_32592;lo_module_0_stmt_32593;lo_module_0_stmt_32594;lo_module_0_stmt_32595;lo_module_0_stmt_32596;lo_module_0_stmt_32558;lo_module_0_stmt_32559;lo_module_0_stmt_32560;lo_module_0_stmt_32563;lo_module_0_stmt_32564;lo_module_0_stmt_32565;lo_module_0_stmt_32566;lo_module_0_stmt_32567;lo_module_0_stmt_32568;lo_module_0_stmt_32569;lo_module_0_stmt_32570;lo_module_0_stmt_32571;lo_module_0_stmt_32572;lo_module_0_stmt_32573;lo_module_0_stmt_32574;lo_module_0_stmt_32575;lo_module_0_stmt_32535;lo_module_0_stmt_32536;lo_module_0_stmt_32537;lo_module_0_stmt_32540;lo_module_0_stmt_32541;lo_module_0_stmt_32542;lo_module_0_stmt_32543;lo_module_0_stmt_32544;lo_module_0_stmt_32545;lo_module_0_stmt_32546;lo_module_0_stmt_32547;lo_module_0_stmt_32548;lo_module_0_stmt_32549;lo_module_0_stmt_32550;lo_module_0_stmt_32551;lo_module_0_stmt_32552;lo_module_0_stmt_32512;lo_module_0_stmt_32513;lo_module_0_stmt_32514;lo_module_0_stmt_32517;lo_module_0_stmt_32518;lo_module_0_stmt_32519;lo_module_0_stmt_32520;lo_module_0_stmt_32521;lo_module_0_stmt_32522;lo_module_0_stmt_32523;lo_module_0_stmt_32524;lo_module_0_stmt_32525;lo_module_0_stmt_32526;lo_module_0_stmt_32527;lo_module_0_stmt_32528;lo_module_0_stmt_32529;lo_module_0_stmt_32490;lo_module_0_stmt_32491;lo_module_0_stmt_32492;lo_module_0_stmt_32496;lo_module_0_stmt_32497;lo_module_0_stmt_32498;lo_module_0_stmt_32499;lo_module_0_stmt_32500;lo_module_0_stmt_32501;lo_module_0_stmt_32502;lo_module_0_stmt_32503;lo_module_0_stmt_32504;lo_module_0_stmt_32505;lo_module_0_stmt_32506;lo_module_0_stmt_32507;lo_module_0_stmt_32508].
Definition required : seq (VarOrder.T * nat) := [::((70310%num),1);((70305%num),6);((70297%num),1);((70308%num),3);((70296%num),1);((70300%num),1);((70307%num),2);((70299%num),1);((70303%num),1);((70306%num),1);((70302%num),1);((70304%num),1);((70301%num),1);((70298%num),1);((70295%num),1);((65265%num),1);((70329%num),1);((70321%num),6);((70313%num),1);((70324%num),3);((70312%num),1);((70316%num),1);((70323%num),2);((70315%num),1);((70319%num),1);((70322%num),1);((70318%num),1);((70320%num),1);((70317%num),1);((70314%num),1);((70311%num),1);((65116%num),1);((70345%num),1);((70340%num),6);((70332%num),1);((70343%num),3);((70331%num),1);((70335%num),1);((70342%num),2);((70334%num),1);((70338%num),1);((70341%num),1);((70337%num),1);((70339%num),1);((70336%num),1);((70333%num),1);((70330%num),1);((65032%num),1);((70363%num),1);((70358%num),6);((70350%num),1);((70361%num),3);((70349%num),1);((70353%num),1);((70360%num),2);((70352%num),1);((70356%num),1);((70359%num),1);((70355%num),1);((70357%num),1);((70354%num),1);((70351%num),1);((70348%num),1);((65008%num),1);((70381%num),1);((70376%num),6);((70368%num),1);((70379%num),3);((70367%num),1);((70371%num),1);((70378%num),2);((70370%num),1);((70374%num),1);((70377%num),1);((70373%num),1);((70375%num),1);((70372%num),1);((70369%num),1);((70366%num),1);((64982%num),1);((70401%num),1);((70396%num),6);((70388%num),1);((70399%num),3);((70387%num),1);((70391%num),1);((70398%num),2);((70390%num),1);((70394%num),1);((70397%num),1);((70393%num),1);((70395%num),1);((70392%num),1);((70389%num),1);((70386%num),1);((64956%num),1);((70421%num),1);((70416%num),6);((70408%num),1);((70419%num),3);((70407%num),1);((70411%num),1);((70418%num),2);((70410%num),1);((70414%num),1);((70417%num),1);((70413%num),1);((70415%num),1);((70412%num),1);((70409%num),1);((70406%num),1);((64930%num),1);((70439%num),1);((70434%num),6);((70426%num),1);((70437%num),3);((70425%num),1);((70429%num),1);((70436%num),2);((70428%num),1);((70432%num),1);((70435%num),1);((70431%num),1);((70433%num),1);((70430%num),1);((70427%num),1);((70424%num),1);((64904%num),1)].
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
Lemma t70310 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70310%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70305 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70305%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70297 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70297%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70308 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70308%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70296 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70296%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70300 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70300%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70307 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70307%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70299 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70299%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70303 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70303%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70306 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70306%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70302 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70302%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70304 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70304%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70301 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70301%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70298 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70298%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70295 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70295%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t65265 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 65265%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70329 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70329%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70321 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70321%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70313 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70313%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70324 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70324%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70312 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70312%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70316 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70316%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70323 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70323%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70315 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70315%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70319 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70319%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70322 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70322%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70318 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70318%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70320 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70320%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70317 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70317%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70314 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70314%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70311 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70311%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t65116 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 65116%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70345 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70345%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70340 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70340%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70332 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70332%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70343 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70343%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70331 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70331%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70335 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70335%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70342 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70342%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70334 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70334%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70338 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70338%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70341 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70341%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70337 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70337%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70339 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70339%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70336 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70336%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70333 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70333%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70330 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70330%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t65032 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 65032%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70363 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70363%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70358 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70358%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70350 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70350%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70361 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70361%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70349 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70349%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70353 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70353%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70360 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70360%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70352 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70352%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70356 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70356%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70359 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70359%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70355 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70355%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70357 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70357%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70354 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70354%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70351 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70351%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70348 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70348%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t65008 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 65008%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70381 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70381%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70376 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70376%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70368 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70368%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70379 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70379%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70367 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70367%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70371 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70371%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70378 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70378%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70370 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70370%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70374 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70374%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70377 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70377%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70373 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70373%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70375 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70375%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70372 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70372%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70369 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70369%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70366 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70366%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t64982 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 64982%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70401 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70401%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70396 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70396%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70388 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70388%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70399 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70399%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70387 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70387%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70391 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70391%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70398 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70398%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70390 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70390%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70394 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70394%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70397 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70397%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70393 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70393%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70395 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70395%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70392 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70392%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70389 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70389%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70386 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70386%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t64956 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 64956%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70421 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70421%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70416 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70416%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70408 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70408%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70419 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70419%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70407 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70407%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70411 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70411%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70418 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70418%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70410 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70410%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70414 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70414%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70417 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70417%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70413 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70413%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70415 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70415%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70412 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70412%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70409 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70409%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70406 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70406%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t64930 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 64930%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70439 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70439%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70434 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70434%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70426 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70426%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70437 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70437%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70425 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70425%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70429 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70429%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70436 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70436%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70428 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70428%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70432 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70432%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70435 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70435%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70431 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70431%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70433 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70433%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70430 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70430%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70427 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70427%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t70424 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 70424%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t64904 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 64904%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortAlignTypes.
