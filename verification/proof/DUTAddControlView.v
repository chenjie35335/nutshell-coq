From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlTypes DUTAddDecoderFlow DUTAddWenFlow.
Module DCV := ActualFlatEdgeView.ActualFlatEdgeView.
Definition dut_decoder_positions : seq(nat*nat) := [::(85,70);(85,71);(85,72);(85,76);(85,77);(80,90);(80,91);(80,92);(80,93);(80,94);(80,95);(80,96);(80,97);(80,98);(80,99);(80,100);(80,101);(80,102);(80,103);(80,104);(80,105);(80,106);(80,107);(80,108);(80,109);(80,110);(80,111);(80,112);(80,113);(80,114);(80,115);(80,116);(80,117);(80,118);(80,119);(80,120);(80,121);(80,122);(80,123);(80,124);(80,125);(80,126);(80,127);(81,0);(81,1);(81,2);(81,3);(81,4);(81,5);(81,6);(81,7);(81,8);(81,9);(81,10);(81,11);(81,12);(81,13);(81,14);(81,15);(81,16);(81,17);(81,18);(81,19);(81,20);(81,21);(81,22);(81,23);(81,24);(81,25);(81,26);(81,27);(81,28);(81,29);(81,30);(81,31);(81,32);(81,33);(81,34);(81,35);(81,36);(81,37);(81,38);(81,39);(81,40);(81,41);(81,42);(81,43);(81,44);(81,45);(81,46);(81,47);(81,48);(81,49);(81,50);(81,51);(81,52);(81,53);(81,54);(81,55);(81,56);(81,57);(81,58);(81,59);(81,60);(81,61);(81,62);(81,63);(81,64);(81,65);(81,66);(81,67);(81,68);(81,69);(81,70);(81,71);(81,72);(81,73);(81,74);(81,75);(81,76);(81,77);(81,78);(81,79);(81,80);(81,81);(81,82);(81,83);(81,84);(81,85);(81,86);(81,87);(81,88);(81,89);(81,90);(81,91);(81,92);(81,93);(81,94);(81,95);(81,96);(81,97);(81,98);(81,99);(81,100);(81,101);(81,102);(81,103);(81,104);(81,105);(81,106);(81,107);(81,108);(81,109);(81,110);(81,111);(81,112);(81,113);(81,114);(81,115);(81,116);(81,117);(81,118);(81,119);(81,120);(81,121);(81,122);(81,123);(81,124);(81,125);(81,126);(81,127);(82,0);(82,1);(82,2);(82,3);(82,4);(82,5);(82,6);(82,7);(82,8);(82,9);(82,10);(82,11);(82,12);(82,13);(82,14);(82,15);(82,16);(82,17);(82,18);(82,19);(82,20);(82,21);(82,22);(82,23);(82,24);(82,25);(82,26);(82,27);(82,28);(82,29);(82,30);(82,31);(82,32);(82,33);(82,34);(82,35);(82,36);(82,37);(82,38);(82,39);(82,40);(82,41);(82,42);(82,43);(82,44);(82,45);(82,46);(82,47);(82,48);(82,49);(82,50);(82,51);(82,52);(82,53);(82,54);(82,55);(82,56);(82,57);(82,58);(82,59);(82,60);(82,61);(82,62);(82,63);(82,64);(82,65);(82,66);(82,67);(82,68);(82,69);(82,70);(82,71);(82,72);(82,73);(82,74);(82,75);(82,76);(82,77);(82,78);(82,79);(82,80);(82,81);(83,78);(83,79);(83,80);(83,81);(83,82);(83,83);(83,84);(83,85);(83,86);(83,87);(83,88);(83,89);(83,90);(83,91);(83,92);(83,93);(83,94);(83,95);(83,96);(83,97);(83,98);(83,99);(83,100);(83,101);(83,102);(83,103);(83,104);(83,105);(83,106);(83,107);(83,108);(83,109);(83,110);(83,111);(83,112);(83,113);(83,114);(83,115);(83,116);(83,117);(83,118);(83,119);(83,120);(83,121);(83,122);(83,123);(83,124);(83,125);(83,126);(83,127);(84,0);(84,1);(84,2);(84,3);(84,4);(84,5);(84,6);(84,7);(84,8);(84,9);(84,10);(84,11);(84,12);(84,13);(84,14);(84,15);(84,16);(84,17);(84,18);(84,19);(84,20);(84,21);(84,22);(84,23);(84,24);(84,25);(84,26);(84,27);(84,28);(84,29);(84,30);(84,31);(84,32);(84,33);(84,34);(84,35);(84,36);(84,37);(84,38);(84,39);(84,40);(84,41);(84,42);(84,43);(84,44);(84,45);(84,46);(84,47);(84,48);(84,49);(84,50);(84,51);(84,52);(84,53);(84,54);(84,55);(84,56);(84,57);(84,58);(84,59);(84,60);(84,61);(84,62);(84,63);(84,64);(84,65);(84,66);(84,67);(84,68);(84,69);(84,70);(84,71);(84,72);(84,73);(85,78);(90,94);(85,79);(85,80);(84,74);(84,75);(84,76);(84,77);(84,78);(84,79);(84,80);(84,81);(84,82);(84,83);(84,84);(84,85);(84,86);(84,87);(84,88);(84,89);(84,90);(84,91);(84,92);(84,93);(84,94);(84,95);(84,96);(84,97);(84,98);(84,99);(84,100);(84,101);(84,102);(84,103);(84,104);(84,105);(84,106);(84,107);(84,108);(84,109);(84,110);(84,111);(84,112);(84,113);(84,114);(84,115);(84,116);(84,117);(84,118);(84,119);(84,120);(84,121);(84,122);(84,123);(84,124);(84,125);(84,126);(84,127);(85,0);(85,1);(85,2);(85,3);(85,4);(85,5);(85,6);(85,7);(85,8);(85,9);(85,10);(85,11);(85,12);(85,13);(85,14);(85,15);(85,16);(85,17);(85,18);(85,19);(85,20);(85,21);(85,22);(85,23);(85,24);(85,25);(85,26);(85,27);(85,28);(85,29);(85,30);(85,31);(85,32);(85,33);(85,34);(85,35);(85,36);(85,37);(85,38);(85,39);(85,40);(85,41);(85,42);(85,43);(85,44);(85,45);(85,46);(85,47);(85,48);(85,49);(85,50);(85,51);(85,52);(85,53);(85,54);(85,55);(85,56);(85,57);(85,58);(85,59);(85,60);(85,61);(85,62);(85,63);(85,64);(85,65);(85,66);(85,67);(85,68);(85,69);(85,81);(90,101);(85,82);(85,83);(85,84);(85,85);(85,86);(85,87);(85,88);(85,89);(85,90);(85,91);(85,92);(85,93);(85,94);(85,95);(85,96);(85,97);(85,98);(85,99);(85,100);(85,101);(85,102);(85,103);(85,104);(85,105);(85,106);(85,107);(85,108);(85,109);(85,110);(85,111);(85,112);(85,113);(85,114);(85,115);(85,116);(85,117);(85,118);(85,119);(85,120);(85,121);(85,122);(85,123);(85,124);(85,125);(85,126);(85,127);(86,0);(86,1);(86,2);(86,3);(86,4);(86,5);(86,6);(86,7);(86,8);(86,9);(86,10);(86,11);(86,12);(86,13);(86,14);(86,15);(86,16);(86,17);(86,18);(86,19);(86,20);(86,21);(86,121);(86,122);(86,123);(86,124);(86,125);(86,126);(86,127);(87,0);(87,1);(87,2);(87,3);(87,4);(87,5);(87,6);(87,7);(87,8);(87,9);(87,10);(87,11);(87,12);(87,13);(87,14);(87,15);(87,16);(87,17);(87,18);(87,19);(87,20);(87,21);(87,22);(87,23);(87,24);(87,25);(88,60);(88,70);(88,61);(87,72);(88,71);(88,80);(88,62);(87,73);(88,72);(88,81);(88,63);(87,74);(88,73);(88,82);(88,64);(87,75);(88,74);(88,83);(88,65);(87,76);(88,75);(88,84);(88,66);(87,77);(87,78);(87,86);(87,79);(87,87);(87,94);(87,80);(87,88);(87,95);(87,81);(87,89);(87,96);(87,82);(87,90);(87,97);(87,83);(87,91);(87,98);(87,84);(87,92);(87,99);(87,85);(87,93);(87,100);(88,16);(88,76);(88,85);(88,67);(87,101);(87,102);(87,110);(87,103);(87,111);(87,118);(87,104);(87,112);(87,119);(87,105);(87,113);(87,120);(87,106);(87,114);(87,121);(87,107);(87,115);(87,122);(87,108);(87,116);(87,123);(87,109);(87,117);(87,124);(88,18);(88,77);(88,86);(88,68);(88,78);(88,87);(88,69);(88,79);(88,88);(88,93);(88,94);(90,106);(90,107);(90,108);(86,55);(86,56);(86,57);(86,58);(86,59);(86,60);(86,61);(86,62);(86,63);(86,64);(86,65);(86,66);(86,67);(86,68);(86,69);(86,70);(86,71);(86,72);(86,73);(86,74);(86,75);(86,76);(86,77);(86,78);(86,79);(86,80);(86,81);(86,82);(86,83);(86,84);(86,85);(86,86);(86,87);(88,0);(88,10);(88,1);(88,11);(88,22);(88,2);(88,12);(88,23);(88,3);(88,13);(88,24);(88,4);(88,14);(88,25);(88,5);(88,15);(88,26);(88,6);(88,17);(88,27);(88,7);(88,19);(88,28);(88,8);(88,20);(88,29);(88,9);(88,21);(88,30);(88,89);(88,90);(90,102);(90,103);(90,104);(90,95);(90,96);(90,97);(90,98);(90,99);(90,100);(90,105);(90,109);(90,110);(90,111);(85,73);(85,74);(82,82);(82,83);(82,84);(82,85);(82,86);(82,87);(82,88);(82,89);(82,90);(82,91);(82,92);(82,93);(82,94);(82,95);(82,96);(82,97);(82,98);(82,99);(82,100);(82,101);(82,102);(82,103);(82,104);(82,105);(82,106);(82,107);(82,108);(82,109);(82,110);(82,111);(82,112);(82,113);(82,114);(82,115);(82,116);(82,117);(82,118);(82,119);(82,120);(82,121);(82,122);(82,123);(82,124);(82,125);(82,126);(82,127);(83,0);(83,1);(83,2);(83,3);(83,4);(83,5);(83,6);(83,7);(83,8);(83,9);(83,10);(83,11);(83,12);(83,13);(83,14);(83,15);(83,16);(83,17);(83,18);(83,19);(83,20);(83,21);(83,22);(83,23);(83,24);(83,25);(83,26);(83,27);(83,28);(83,29);(83,30);(83,31);(83,32);(83,33);(83,34);(83,35);(83,36);(83,37);(83,38);(83,39);(83,40);(83,41);(83,42);(83,43);(83,44);(83,45);(83,46);(83,47);(83,48);(83,49);(83,50);(83,51);(83,52);(83,53);(83,54);(83,55);(83,56);(83,57);(83,58);(83,59);(83,60);(83,61);(83,62);(83,63);(83,64);(83,65);(83,66);(83,67);(83,68);(83,69);(83,70);(83,71);(83,72);(83,73);(83,74);(83,75);(83,76);(83,77);(85,75);(88,102);(88,103);(88,101)].
Lemma dut_decoder_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2) dut_decoder_positions = dut_add_decoder_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_decoder_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) dut_decoder_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_decoder_node_member statement : List.In statement dut_add_decoder_nodes -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- dut_decoder_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position dut_decoder_position_valid Position.
 move/andP: Valid => [Bound Has]. rewrite <- segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma dut_decoder_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end) dut_add_decoder_nodes=true.
Proof. reflexivity. Qed.
Lemma dut_decoder_nodes_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) :
 List.Forall (DVF.actual_node_equation choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view))) dut_add_decoder_nodes.
Proof.
 apply List.Forall_forall. move=> statement Member.
 have Flag:=TFN.all_list_member _ _ _ statement dut_decoder_nodes_tag Member.
 destruct statement;try discriminate.
 apply(DCV.view_nodes view). apply type_source_snode_pending. exact(dut_decoder_node_member _ Member).
Qed.
Definition dut_wen_positions : seq(nat*nat) := [::(169,30);(169,31);(169,32);(169,33);(169,34);(169,35);(169,3);(169,4);(169,5);(169,6);(169,36);(169,37);(169,38);(169,39);(169,11);(169,12);(169,13);(169,14);(169,40);(169,41);(169,42);(169,43)].
Lemma dut_wen_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2) dut_wen_positions = dut_add_wen_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_wen_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) dut_wen_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_wen_node_member statement : List.In statement dut_add_wen_nodes -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- dut_wen_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position dut_wen_position_valid Position.
 move/andP: Valid => [Bound Has]. rewrite <- segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma dut_wen_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end) dut_add_wen_nodes=true.
Proof. reflexivity. Qed.
Lemma dut_wen_nodes_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) :
 List.Forall (DVF.actual_node_equation choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view))) dut_add_wen_nodes.
Proof.
 apply List.Forall_forall. move=> statement Member.
 have Flag:=TFN.all_list_member _ _ _ statement dut_wen_nodes_tag Member.
 destruct statement;try discriminate.
 apply(DCV.view_nodes view). apply type_source_snode_pending. exact(dut_wen_node_member _ Member).
Qed.
Lemma dut_control_view_type choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) dut_add_control_type_frontier -> TE.vtyp identifier (DCV.view_types view)=typ.
Proof.
 move=> Member. exact(proj1(List.Forall_forall _ _) (dut_add_control_types_in_view choices phase previous inputs states view) (identifier,typ) Member).
Qed.
Lemma control_mem_list (A:eqType) (item:A) xs : item \in xs -> List.In item xs.
Proof.
 induction xs as [|head tail IH]; first discriminate.
 rewrite in_cons. move/orP=> [/eqP Equal|Tail].
 - left. symmetry. exact Equal.
 - right. exact(IH Tail).
Qed.
Lemma dut_decoder_frontier_type_coverage : all(fun field => (field.1,field.2.1) \in dut_add_control_type_frontier) dut_add_decoder_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_wen_frontier_type_coverage flush valid storemis loadmis csrfix pagefault : all(fun field => (field.1,field.2.1) \in dut_add_control_type_frontier) (dut_add_wen_frontier flush valid storemis loadmis csrfix pagefault) = true.
Proof. reflexivity. Qed.
Theorem dut_add_decoder_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_decoder_frontier -> Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word) ->
 forall identifier typ word, List.In(identifier,(typ,word)) dut_add_decoder_targets ->
 TE.vtyp identifier (DCV.view_types view)=typ /\ Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word.
Proof.
 move=> Values. apply(dut_add_decoder_from_frontiers choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view))).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split; last exact(Values _ _ _ Member).
   apply(dut_control_view_type choices phase previous inputs states view).
   exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ dut_decoder_frontier_type_coverage Member)).
 - exact(dut_decoder_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions dut_decoder_nodes_in_view.
Print Assumptions dut_wen_nodes_in_view.
Print Assumptions dut_add_decoder_in_view.
Theorem dut_add_masked_wen_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states)
 flush valid storemis loadmis csrfix pagefault :
 (forall identifier typ word, List.In(identifier,(typ,word)) (dut_add_wen_frontier flush valid storemis loadmis csrfix pagefault) -> Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word) ->
 TE.vtyp (41698%num) (DCV.view_types view)=Fuint 1 /\ Store.acc (41698%num) (DCV.C.current_values(DCV.view_state view))=[::true].
Proof.
 move=> Values. apply(dut_add_wen_from_frontiers choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view)) flush valid storemis loadmis csrfix pagefault).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split; last exact(Values _ _ _ Member).
   apply(dut_control_view_type choices phase previous inputs states view).
   exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ (dut_wen_frontier_type_coverage flush valid storemis loadmis csrfix pagefault) Member)).
 - exact(dut_wen_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions dut_add_masked_wen_in_view.
