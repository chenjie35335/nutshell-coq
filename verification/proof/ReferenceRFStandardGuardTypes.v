From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings ActualFlatEdgeView ActualRegisterLane.
Module ReferenceRFStandardGuardTypes.
Definition positions : seq(nat*nat) := [::(189,17);(189,22);(189,27);(189,59);(189,63);(189,67);(226,5);(226,7);(226,9);(186,88);(186,90);(186,91);(180,120);(180,122);(180,123);(186,101);(186,107);(186,109);(186,111);(186,112);(186,113);(186,118);(186,120);(186,122);(186,123);(186,124);(187,1);(187,3);(187,7);(187,8);(187,9);(187,10);(187,16);(187,20);(187,21);(187,27);(187,29);(187,33);(187,34);(187,35);(187,41);(187,43);(187,45);(187,46);(187,50);(187,51);(187,52);(187,58);(187,60);(187,61);(187,67);(187,69);(187,70);(187,75);(187,77);(187,78);(184,23);(184,25);(184,26);(192,19);(193,125)].
Definition targets : seq VarOrder.T := [::(33445%num);(33522%num);(33599%num);(34278%num);(34352%num);(34426%num);(25246%num);(25391%num);(25536%num);(40485%num);(23817%num);(40484%num);(41050%num);(24778%num);(41049%num);(25087%num);(40477%num);(25679%num);(40476%num);(40470%num);(25755%num);(40469%num);(40460%num);(26176%num);(40459%num);(40454%num);(26351%num);(40453%num);(40445%num);(26383%num);(40444%num);(40433%num);(26510%num);(40432%num);(40429%num);(26604%num);(40428%num);(40425%num);(26790%num);(40424%num);(40421%num);(26805%num);(40420%num);(40691%num);(27790%num);(40690%num);(24549%num);(27562%num)].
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
End ReferenceRFStandardGuardTypes.
