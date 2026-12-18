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
Module CSRPortIFUIntrTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::76658%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_20687;lo_module_0_stmt_19593;lo_module_0_stmt_19713;lo_module_0_stmt_20505;lo_module_0_stmt_19592;lo_module_0_stmt_19714;lo_module_0_stmt_20506;lo_module_0_stmt_20695;lo_module_0_stmt_19591;lo_module_0_stmt_19716;lo_module_0_stmt_19570;lo_module_0_stmt_20488;lo_module_0_stmt_20508;lo_module_0_stmt_20696;lo_module_0_stmt_19590;lo_module_0_stmt_19708;lo_module_0_stmt_20500;lo_module_0_stmt_19589;lo_module_0_stmt_19709;lo_module_0_stmt_20501;lo_module_0_stmt_20693;lo_module_0_stmt_19588;lo_module_0_stmt_19711;lo_module_0_stmt_20503;lo_module_0_stmt_20694;lo_module_0_stmt_20697;lo_module_0_stmt_19587;lo_module_0_stmt_19702;lo_module_0_stmt_20494;lo_module_0_stmt_19586;lo_module_0_stmt_19703;lo_module_0_stmt_20495;lo_module_0_stmt_20690;lo_module_0_stmt_19585;lo_module_0_stmt_19705;lo_module_0_stmt_20497;lo_module_0_stmt_20691;lo_module_0_stmt_19584;lo_module_0_stmt_19697;lo_module_0_stmt_20489;lo_module_0_stmt_19583;lo_module_0_stmt_19698;lo_module_0_stmt_20490;lo_module_0_stmt_20688;lo_module_0_stmt_19582;lo_module_0_stmt_19700;lo_module_0_stmt_20492;lo_module_0_stmt_20689;lo_module_0_stmt_20692;lo_module_0_stmt_20698;lo_module_0_stmt_20699;lo_module_0_stmt_20678;lo_module_0_stmt_19616;lo_module_0_stmt_20578;lo_module_0_stmt_20679;lo_module_0_stmt_20680;lo_module_0_stmt_20681;lo_module_0_stmt_20682;lo_module_0_stmt_19618;lo_module_0_stmt_20583;lo_module_0_stmt_20683;lo_module_0_stmt_20684;lo_module_0_stmt_20685;lo_module_0_stmt_20686;lo_module_0_stmt_20716;lo_module_0_stmt_20669;lo_module_0_stmt_20670;lo_module_0_stmt_20671;lo_module_0_stmt_20672;lo_module_0_stmt_20673;lo_module_0_stmt_20674;lo_module_0_stmt_20675;lo_module_0_stmt_20676;lo_module_0_stmt_20677;lo_module_0_stmt_20717;lo_module_0_stmt_20718;lo_module_0_stmt_20660;lo_module_0_stmt_20661;lo_module_0_stmt_20662;lo_module_0_stmt_20663;lo_module_0_stmt_20664;lo_module_0_stmt_20665;lo_module_0_stmt_20666;lo_module_0_stmt_20667;lo_module_0_stmt_20668;lo_module_0_stmt_20719;lo_module_0_stmt_20720;lo_module_0_stmt_20651;lo_module_0_stmt_20652;lo_module_0_stmt_20653;lo_module_0_stmt_20654;lo_module_0_stmt_20655;lo_module_0_stmt_20656;lo_module_0_stmt_20657;lo_module_0_stmt_20658;lo_module_0_stmt_20659;lo_module_0_stmt_20711;lo_module_0_stmt_20642;lo_module_0_stmt_20643;lo_module_0_stmt_20644;lo_module_0_stmt_20645;lo_module_0_stmt_20646;lo_module_0_stmt_20647;lo_module_0_stmt_20648;lo_module_0_stmt_20649;lo_module_0_stmt_20650;lo_module_0_stmt_20712;lo_module_0_stmt_20713;lo_module_0_stmt_20633;lo_module_0_stmt_20634;lo_module_0_stmt_20635;lo_module_0_stmt_20636;lo_module_0_stmt_20637;lo_module_0_stmt_20638;lo_module_0_stmt_20639;lo_module_0_stmt_20640;lo_module_0_stmt_20641;lo_module_0_stmt_20714;lo_module_0_stmt_20715;lo_module_0_stmt_20721;lo_module_0_stmt_20624;lo_module_0_stmt_20625;lo_module_0_stmt_20626;lo_module_0_stmt_20627;lo_module_0_stmt_20628;lo_module_0_stmt_20629;lo_module_0_stmt_20630;lo_module_0_stmt_20631;lo_module_0_stmt_20632;lo_module_0_stmt_20705;lo_module_0_stmt_20615;lo_module_0_stmt_20616;lo_module_0_stmt_20617;lo_module_0_stmt_20618;lo_module_0_stmt_20619;lo_module_0_stmt_20620;lo_module_0_stmt_20621;lo_module_0_stmt_20622;lo_module_0_stmt_20623;lo_module_0_stmt_20706;lo_module_0_stmt_20707;lo_module_0_stmt_20606;lo_module_0_stmt_20607;lo_module_0_stmt_20608;lo_module_0_stmt_20609;lo_module_0_stmt_20610;lo_module_0_stmt_20611;lo_module_0_stmt_20612;lo_module_0_stmt_20613;lo_module_0_stmt_20614;lo_module_0_stmt_20708;lo_module_0_stmt_20709;lo_module_0_stmt_20597;lo_module_0_stmt_20598;lo_module_0_stmt_20599;lo_module_0_stmt_20600;lo_module_0_stmt_20601;lo_module_0_stmt_20602;lo_module_0_stmt_20603;lo_module_0_stmt_20604;lo_module_0_stmt_20605;lo_module_0_stmt_20700;lo_module_0_stmt_20588;lo_module_0_stmt_20589;lo_module_0_stmt_20590;lo_module_0_stmt_20591;lo_module_0_stmt_20592;lo_module_0_stmt_20593;lo_module_0_stmt_20594;lo_module_0_stmt_20595;lo_module_0_stmt_20596;lo_module_0_stmt_20701;lo_module_0_stmt_20702;lo_module_0_stmt_20577;lo_module_0_stmt_20579;lo_module_0_stmt_20580;lo_module_0_stmt_20581;lo_module_0_stmt_20582;lo_module_0_stmt_20584;lo_module_0_stmt_20585;lo_module_0_stmt_20586;lo_module_0_stmt_20587;lo_module_0_stmt_20703;lo_module_0_stmt_20704;lo_module_0_stmt_20710;lo_module_0_stmt_20722;lo_module_0_stmt_20723].
Definition positions : seq nat := [::20687;19593;19713;20505;19592;19714;20506;20695;19591;19716;19570;20488;20508;20696;19590;19708;20500;19589;19709;20501;20693;19588;19711;20503;20694;20697;19587;19702;20494;19586;19703;20495;20690;19585;19705;20497;20691;19584;19697;20489;19583;19698;20490;20688;19582;19700;20492;20689;20692;20698;20699;20678;19616;20578;20679;20680;20681;20682;19618;20583;20683;20684;20685;20686;20716;20669;20670;20671;20672;20673;20674;20675;20676;20677;20717;20718;20660;20661;20662;20663;20664;20665;20666;20667;20668;20719;20720;20651;20652;20653;20654;20655;20656;20657;20658;20659;20711;20642;20643;20644;20645;20646;20647;20648;20649;20650;20712;20713;20633;20634;20635;20636;20637;20638;20639;20640;20641;20714;20715;20721;20624;20625;20626;20627;20628;20629;20630;20631;20632;20705;20615;20616;20617;20618;20619;20620;20621;20622;20623;20706;20707;20606;20607;20608;20609;20610;20611;20612;20613;20614;20708;20709;20597;20598;20599;20600;20601;20602;20603;20604;20605;20700;20588;20589;20590;20591;20592;20593;20594;20595;20596;20701;20702;20577;20579;20580;20581;20582;20584;20585;20586;20587;20703;20704;20710;20722;20723].
Definition required : seq (VarOrder.T * nat) := [::(76694%num,12)].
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
End CSRPortIFUIntrTypes.
