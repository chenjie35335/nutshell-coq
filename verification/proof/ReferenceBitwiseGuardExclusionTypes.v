From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings ActualFlatEdgeView ActualRegisterLane.
Module ReferenceBitwiseGuardExclusionTypes.
Definition positions : seq(nat*nat) := [::(189,17);(189,22);(189,27);(189,59);(189,63);(189,67);(226,5);(226,7);(226,9);(185,107);(185,111);(185,115);(185,119);(185,123);(185,127);(186,3);(186,7);(186,11);(186,15);(186,19);(186,23);(186,28);(186,33);(186,38);(186,43);(186,48);(186,53);(186,58);(186,63);(186,68);(186,73);(186,78);(186,83);(225,127);(226,1);(186,88);(186,90);(186,91);(191,123);(179,39);(192,19);(180,120);(180,122);(180,123);(186,101);(226,3);(186,107);(186,109);(186,111);(186,112);(186,113);(186,118);(186,120);(186,122);(186,123);(186,124);(192,47);(192,64);(192,68);(192,69);(192,70);(192,83);(192,87);(192,88);(192,89);(187,1);(187,3);(187,7);(187,8);(187,9);(187,10);(226,11);(226,13);(226,14);(187,16);(187,20);(187,21);(187,27);(187,29);(187,33);(187,34);(187,35);(187,41);(187,43);(187,45);(187,46);(187,50);(187,51);(187,52);(187,58);(187,60);(187,61);(193,0);(193,22);(187,67);(187,69);(187,70);(187,75);(187,77);(187,78);(193,73);(193,101);(182,73);(193,125);(184,23);(184,25);(184,26);(187,87);(185,104);(187,94);(187,98);(187,103);(187,108);(187,113);(187,118);(187,123);(188,0);(188,5);(188,10);(188,14);(188,18);(188,22);(188,26);(188,30);(188,34);(188,38);(188,42);(188,46);(188,50);(188,55);(188,60);(188,65);(188,69);(188,73);(188,77);(188,81);(188,85);(188,91);(188,97);(188,103);(188,109);(188,115);(188,121);(195,51);(188,125);(189,2);(189,7);(189,12);(189,32);(189,37);(189,42);(196,38);(196,41);(189,47);(189,51);(189,55);(189,71);(189,75);(189,79);(193,44);(193,45)].
Definition targets : seq VarOrder.T := [::(33445%num);(33522%num);(33599%num);(34278%num);(34352%num);(34426%num);(25246%num);(25391%num);(25536%num);(15269%num);(15276%num);(16207%num);(17133%num);(18066%num);(18992%num);(19917%num);(20856%num);(20863%num);(20870%num);(21070%num);(22386%num);(22472%num);(22568%num);(22654%num);(22754%num);(22838%num);(22919%num);(23013%num);(23094%num);(23191%num);(23269%num);(23352%num);(23433%num);(23511%num);(23665%num);(40485%num);(23817%num);(40484%num);(23905%num);(24204%num);(24549%num);(41050%num);(24778%num);(41049%num);(25087%num);(25100%num);(40477%num);(25679%num);(40476%num);(40470%num);(25755%num);(40469%num);(25830%num);(39959%num);(25944%num);(39958%num);(39942%num);(26061%num);(39941%num);(40460%num);(26176%num);(40459%num);(36064%num);(26257%num);(36063%num);(40454%num);(26351%num);(40453%num);(40445%num);(26383%num);(40444%num);(40433%num);(26510%num);(40432%num);(40429%num);(26604%num);(40428%num);(26682%num);(26736%num);(40425%num);(26790%num);(40424%num);(40421%num);(26805%num);(40420%num);(26832%num);(26844%num);(27167%num);(27562%num);(40691%num);(27790%num);(40690%num);(28098%num);(28347%num);(28704%num);(29060%num);(29145%num);(29230%num);(29314%num);(29398%num);(29483%num);(29563%num);(29641%num);(29719%num);(29801%num);(29881%num);(29962%num);(30039%num);(30114%num);(30189%num);(30269%num);(30276%num);(30289%num);(30298%num);(30547%num);(30795%num);(31021%num);(31377%num);(31682%num);(32041%num);(32400%num);(32743%num);(32768%num);(32793%num);(32818%num);(32843%num);(32868%num);(32893%num);(33018%num);(33131%num);(33211%num);(33289%num);(33367%num);(33676%num);(33754%num);(33834%num);(33911%num);(33982%num);(34051%num);(34128%num);(34203%num);(34500%num);(34575%num);(34651%num);(26816%num);(39865%num)].
Definition nodes := map reference_type_position_statement positions.
Lemma positions_valid : all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all reference_type_is_node nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma flow : check_type_targets targets(Fuint 1)(propagate_node_types nodes(frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque targets lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id : List.In id targets -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 intro Member. apply(checked_type_targets_sound [::] nodes targets(Fuint 1)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)nodes).
   apply List.Forall_forall. intros st InNodes. have Tag:=TFN.all_list_member _ _ _ _ tags InNodes.
   have Position:=InNodes. unfold nodes in Position. apply List.in_map_iff in Position as [position [Same InPositions]].
   have Valid:=TFN.all_list_member _ _ _ _ positions_valid InPositions.
   have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid. rewrite Same in Actual.
   destruct st;try discriminate Tag. apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact flow.
 - exact Member.
Qed.
Print Assumptions actual_type.
End ReferenceBitwiseGuardExclusionTypes.
