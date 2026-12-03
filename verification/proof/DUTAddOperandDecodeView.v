From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlTypes DUTAddOperandDecodeFlow.
Module DCV := ActualFlatEdgeView.ActualFlatEdgeView.
Definition dut_operand_decoder_positions : seq(nat*nat) := [::(90,112);(90,113);(85,70);(85,71);(85,72);(85,73);(85,74);(80,90);(80,91);(80,92);(80,93);(80,94);(80,95);(80,96);(80,97);(80,98);(80,99);(80,100);(80,101);(80,102);(80,103);(80,104);(80,105);(80,106);(80,107);(80,108);(80,109);(80,110);(80,111);(80,112);(80,113);(80,114);(80,115);(80,116);(80,117);(80,118);(80,119);(80,120);(80,121);(80,122);(80,123);(80,124);(80,125);(80,126);(80,127);(81,0);(81,1);(81,2);(81,3);(81,4);(81,5);(81,6);(81,7);(81,8);(81,9);(81,10);(81,11);(81,12);(81,13);(81,14);(81,15);(81,16);(81,17);(81,18);(81,19);(81,20);(81,21);(81,22);(81,23);(81,24);(81,25);(81,26);(81,27);(81,28);(81,29);(81,30);(81,31);(81,32);(81,33);(81,34);(81,35);(81,36);(81,37);(81,38);(81,39);(81,40);(81,41);(81,42);(81,43);(81,44);(81,45);(81,46);(81,47);(81,48);(81,49);(81,50);(81,51);(81,52);(81,53);(81,54);(81,55);(81,56);(81,57);(81,58);(81,59);(81,60);(81,61);(81,62);(81,63);(81,64);(81,65);(81,66);(81,67);(81,68);(81,69);(81,70);(81,71);(81,72);(81,73);(81,74);(81,75);(81,76);(81,77);(81,78);(81,79);(81,80);(81,81);(81,82);(81,83);(81,84);(81,85);(81,86);(81,87);(81,88);(81,89);(81,90);(81,91);(81,92);(81,93);(81,94);(81,95);(81,96);(81,97);(81,98);(81,99);(81,100);(81,101);(81,102);(81,103);(81,104);(81,105);(81,106);(81,107);(81,108);(81,109);(81,110);(81,111);(81,112);(81,113);(81,114);(81,115);(81,116);(81,117);(81,118);(81,119);(81,120);(81,121);(81,122);(81,123);(81,124);(81,125);(81,126);(81,127);(82,0);(82,1);(82,2);(82,3);(82,4);(82,5);(82,6);(82,7);(82,8);(82,9);(82,10);(82,11);(82,12);(82,13);(82,14);(82,15);(82,16);(82,17);(82,18);(82,19);(82,20);(82,21);(82,22);(82,23);(82,24);(82,25);(82,26);(82,27);(82,28);(82,29);(82,30);(82,31);(82,32);(82,33);(82,34);(82,35);(82,36);(82,37);(82,38);(82,39);(82,40);(82,41);(82,42);(82,43);(82,44);(82,45);(82,46);(82,47);(82,48);(82,49);(82,50);(82,51);(82,52);(82,53);(82,54);(82,55);(82,56);(82,57);(82,58);(82,59);(82,60);(82,61);(82,62);(82,63);(82,64);(82,65);(82,66);(82,67);(82,68);(82,69);(82,70);(82,71);(82,72);(82,73);(82,74);(82,75);(82,76);(82,77);(82,78);(82,79);(82,80);(82,81);(82,82);(82,83);(82,84);(82,85);(82,86);(82,87);(82,88);(82,89);(82,90);(82,91);(82,92);(82,93);(82,94);(82,95);(82,96);(82,97);(82,98);(82,99);(82,100);(82,101);(82,102);(82,103);(82,104);(82,105);(82,106);(82,107);(82,108);(82,109);(82,110);(82,111);(82,112);(82,113);(82,114);(82,115);(82,116);(82,117);(82,118);(82,119);(82,120);(82,121);(82,122);(82,123);(82,124);(82,125);(82,126);(82,127);(83,0);(83,1);(83,2);(83,3);(83,4);(83,5);(83,6);(83,7);(83,8);(83,9);(83,10);(83,11);(83,12);(83,13);(83,14);(83,15);(83,16);(83,17);(83,18);(83,19);(83,20);(83,21);(83,22);(83,23);(83,24);(83,25);(83,26);(83,27);(83,28);(83,29);(83,30);(83,31);(83,32);(83,33);(83,34);(83,35);(83,36);(83,37);(83,38);(83,39);(83,40);(83,41);(83,42);(83,43);(83,44);(83,45);(83,46);(83,47);(83,48);(83,49);(83,50);(83,51);(83,52);(83,53);(83,54);(83,55);(83,56);(83,57);(83,58);(83,59);(83,60);(83,61);(83,62);(83,63);(83,64);(83,65);(83,66);(83,67);(83,68);(83,69);(83,70);(83,71);(83,72);(83,73);(83,74);(83,75);(83,76);(83,77);(85,75);(87,26);(87,34);(87,27);(87,35);(87,42);(87,28);(87,36);(87,43);(87,29);(87,37);(87,44);(87,30);(87,38);(87,45);(87,31);(87,39);(87,46);(87,32);(87,40);(87,47);(87,33);(87,41);(87,48);(88,95);(90,114);(87,49);(87,57);(87,50);(87,58);(87,65);(87,51);(87,59);(87,66);(87,52);(87,60);(87,67);(87,53);(87,61);(87,68);(87,54);(87,62);(87,69);(87,55);(87,63);(87,70);(87,56);(87,64);(87,71);(88,98);(88,96);(85,82);(85,83);(85,84);(85,85);(85,86);(85,87);(85,88);(85,89);(85,90);(85,91);(85,92);(85,93);(85,94);(85,95);(85,96);(85,97);(85,98);(85,99);(85,100);(85,101);(85,102);(85,103);(85,104);(85,105);(85,106);(85,107);(85,108);(85,109);(85,110);(85,111);(85,112);(85,113);(85,114);(85,115);(85,116);(85,117);(85,118);(85,119);(85,120);(85,121);(85,122);(85,123);(85,124);(85,125);(85,126);(85,127);(86,0);(86,1);(86,2);(86,3);(86,4);(86,5);(86,6);(86,7);(86,8);(86,9);(86,10);(86,11);(86,12);(86,13);(86,14);(86,15);(86,16);(86,17);(86,18);(86,19);(86,20);(86,21);(86,55);(86,56);(86,57);(86,58);(86,59);(86,60);(86,61);(86,62);(86,63);(86,64);(86,65);(86,66);(86,67);(86,68);(86,69);(86,70);(86,71);(86,72);(86,73);(86,74);(86,75);(86,76);(86,77);(86,78);(86,79);(86,80);(86,81);(86,82);(86,83);(86,84);(86,85);(86,86);(86,87);(88,0);(88,10);(88,1);(87,72);(88,11);(88,22);(88,2);(87,73);(88,12);(88,23);(88,3);(87,74);(88,13);(88,24);(88,4);(87,75);(88,14);(88,25);(88,5);(87,76);(88,15);(88,26);(88,6);(87,77);(87,78);(87,86);(87,79);(87,87);(87,94);(87,80);(87,88);(87,95);(87,81);(87,89);(87,96);(87,82);(87,90);(87,97);(87,83);(87,91);(87,98);(87,84);(87,92);(87,99);(87,85);(87,93);(87,100);(88,16);(88,17);(88,27);(88,7);(87,101);(87,102);(87,110);(87,103);(87,111);(87,118);(87,104);(87,112);(87,119);(87,105);(87,113);(87,120);(87,106);(87,114);(87,121);(87,107);(87,115);(87,122);(87,108);(87,116);(87,123);(87,109);(87,117);(87,124);(88,18);(88,19);(88,28);(88,8);(88,20);(88,29);(88,9);(88,21);(88,30);(88,89);(88,90);(88,97);(88,99);(86,88);(86,89);(86,90);(86,91);(86,92);(86,93);(86,94);(86,95);(86,96);(86,97);(86,98);(86,99);(86,100);(86,101);(86,102);(86,103);(86,104);(86,105);(86,106);(86,107);(86,108);(86,109);(86,110);(86,111);(86,112);(86,113);(86,114);(86,115);(86,116);(86,117);(86,118);(86,119);(86,120);(88,31);(88,41);(88,32);(88,42);(88,51);(88,33);(88,43);(88,52);(88,34);(88,44);(88,53);(88,35);(88,45);(88,54);(88,36);(88,46);(88,55);(88,37);(88,47);(88,56);(88,38);(88,48);(88,57);(88,39);(88,49);(88,58);(88,40);(88,50);(88,59);(88,91);(88,92);(88,100)].
Lemma dut_operand_decoder_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2) dut_operand_decoder_positions = dut_add_operand_decoder_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_decoder_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) dut_operand_decoder_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_decoder_node_member statement : List.In statement dut_add_operand_decoder_nodes -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- dut_operand_decoder_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position dut_operand_decoder_position_valid Position.
 move/andP: Valid => [Bound Has]. rewrite <- segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma dut_operand_decoder_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end) dut_add_operand_decoder_nodes=true.
Proof. reflexivity. Qed.
Lemma dut_operand_decoder_nodes_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) :
 List.Forall (DVF.actual_node_equation choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view))) dut_add_operand_decoder_nodes.
Proof.
 apply List.Forall_forall. move=> statement Member.
 have Flag:=TFN.all_list_member _ _ _ statement dut_operand_decoder_nodes_tag Member.
 destruct statement;try discriminate.
 apply(DCV.view_nodes view). apply type_source_snode_pending. exact(dut_operand_decoder_node_member _ Member).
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
Lemma dut_operand_decoder_frontier_type_coverage : all(fun field => (field.1,field.2.1) \in dut_add_control_type_frontier) dut_add_operand_decoder_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Theorem dut_add_operand_decoder_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_operand_decoder_frontier -> Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word) ->
 forall identifier typ word, List.In(identifier,(typ,word)) dut_add_operand_decoder_targets ->
 TE.vtyp identifier (DCV.view_types view)=typ /\ Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word.
Proof.
 move=> Values. apply(dut_add_operand_decoder_from_frontiers choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view))).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split; last exact(Values _ _ _ Member).
   apply(dut_control_view_type choices phase previous inputs states view).
   exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ dut_operand_decoder_frontier_type_coverage Member)).
 - exact(dut_operand_decoder_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions dut_operand_decoder_nodes_in_view.
Print Assumptions dut_add_operand_decoder_in_view.
