From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers LoSelectedPath.
Module DUTRFCheckerObservationBindings.
Definition checker (i:nat) : VarOrder.T := N.of_nat (8600-2*i).
Definition bank (i:nat) : VarOrder.T := N.of_nat (45966-3*i).
Definition path (i:nat) : seq selected_edge := [::
 RefConnection (checker i) (N.of_nat (8599-2*i));
 RefNode (N.of_nat (8599-2*i)) (N.of_nat (7846-2*i));
 RefConnection (N.of_nat (7846-2*i)) (N.of_nat (7845-2*i));
 RefNode (N.of_nat (7845-2*i)) (N.of_nat (8209-i));
 RefConnection (N.of_nat (8209-i)) (N.of_nat (46002-i));
 RefNode (N.of_nat (46002-i)) (bank i)].
Definition indices := iota 1 31.
Definition positions : seq (seq nat) := [::
 [::55879;55759;56631;56285;16638;16545];
 [::55880;55760;56632;56286;16639;16546];
 [::55881;55761;56633;56287;16640;16547];
 [::55882;55762;56634;56288;16641;16548];
 [::55883;55763;56635;56289;16642;16549];
 [::55884;55764;56636;56290;16643;16550];
 [::55885;55765;56637;56291;16644;16551];
 [::55886;55766;56638;56292;16645;16552];
 [::55887;55767;56639;56293;16646;16553];
 [::55888;55768;56640;56294;16647;16554];
 [::55889;55769;56641;56295;16648;16555];
 [::55890;55770;56642;56296;16649;16556];
 [::55891;55771;56643;56297;16650;16557];
 [::55892;55772;56644;56298;16651;16558];
 [::55893;55773;56645;56299;16652;16559];
 [::55894;55774;56646;56300;16653;16560];
 [::55895;55775;56647;56301;16654;16561];
 [::55896;55776;56648;56302;16655;16562];
 [::55897;55777;56649;56303;16656;16563];
 [::55898;55778;56650;56304;16657;16564];
 [::55899;55779;56651;56305;16658;16565];
 [::55900;55780;56652;56306;16659;16566];
 [::55901;55781;56653;56307;16660;16567];
 [::55902;55782;56654;56308;16661;16568];
 [::55903;55783;56655;56309;16662;16569];
 [::55904;55784;56656;56310;16663;16570];
 [::55905;55785;56657;56311;16664;16571];
 [::55906;55786;56658;56312;16665;16572];
 [::55907;55787;56659;56313;16666;16573];
 [::55908;55788;56660;56314;16667;16574];
 [::55909;55789;56661;56315;16668;16575]].
Definition source_at (position:nat) := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Definition source_position_valid (position:nat) :=
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree.
Lemma actual_paths :
 map (fun i => map edge_statement (path i)) indices = map (map source_at) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_positions_valid : all (all source_position_valid) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_paths_connected :
 List.Forall (fun i => path_connected (checker i) (bank i) (path i)) indices.
Proof. unfold indices. cbn [iota]. repeat (apply List.Forall_cons; [repeat split; reflexivity|]). constructor. Qed.
Print Assumptions actual_paths.
Print Assumptions actual_positions_valid.
Print Assumptions actual_paths_connected.
End DUTRFCheckerObservationBindings.
