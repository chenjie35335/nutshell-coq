From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane.
From NutProof Require Import TypeFlowCertificates FastLoSegments ReferenceAddPathTypeMembers.
From NutProof Require ActualSelectedNodeEquations ReferenceRFActiveEffectBindings.
Module IMCExceptionReferenceBindings.
Local Notation Circuit := LoCircuit.LoCircuit.stmt.
(* The type dependencies include both branches of the trap and software CSR muxes. *)
Definition positions : seq (nat*nat) := 
[::(178,3);(178,6);(209,58);(222,102);(223,111);(224,8);(224,19);(224,26);
   (224,32);(225,125);(234,52);(234,55);(234,61);(234,66);(400,21);(400,22);
   (401,35);(401,36);(345,103);(396,32);(396,33);(396,34);(347,29);(185,109);
   (185,113);(185,117);(185,121);(185,125);(186,1);(186,5);(186,9);(186,13);
   (186,17);(186,21);(186,26);(186,31);(186,36);(186,41);(186,46);(186,51);
   (186,56);(186,61);(186,66);(186,71);(186,76);(186,81);(186,86);(186,95);
   (186,99);(186,105);(186,116);(186,127);(187,14);(187,25);(187,39);(187,56);
   (187,65);(187,73);(187,81);(187,85);(187,90);(187,92);(187,96);(187,101);
   (187,106);(187,111);(187,116);(187,121);(187,126);(188,3);(188,8);(188,12);
   (188,16);(188,20);(188,24);(188,28);(188,32);(188,36);(188,40);(188,44);
   (188,48);(188,53);(188,58);(188,63);(188,67);(188,71);(188,75);(188,79);
   (188,83);(188,89);(188,95);(188,101);(188,107);(188,113);(188,119);(188,123);
   (189,0);(189,5);(189,10);(189,15);(189,20);(189,25);(189,30);(189,35);
   (189,40);(189,45);(189,49);(189,53);(189,57);(189,61);(189,65);(189,69);
   (189,73);(189,77);(189,81);(189,82);(189,83);(189,84);(189,85);(189,86);
   (189,87);(189,88);(189,89);(189,90);(189,91);(189,92);(189,93);(189,94);
   (189,95);(189,96);(189,97);(189,98);(189,99);(189,100);(189,101);(189,102);
   (189,103);(189,104);(189,105);(189,106);(189,107);(189,108);(189,109);(189,110);
   (189,111);(189,112);(189,113);(189,114);(189,115);(189,116);(189,117);(189,118);
   (189,119);(189,120);(189,121);(189,122);(189,123);(189,124);(189,125);(189,126);
   (189,127);(190,0);(190,1);(190,2);(190,3);(190,4);(190,5);(190,6);
   (190,7);(190,8);(190,9);(190,10);(190,11);(190,12);(190,13);(190,14);
   (190,15);(190,16);(190,17);(190,18);(190,19);(190,20);(190,21);(190,22);
   (190,23);(190,24);(190,25);(190,26);(190,27);(190,28);(190,29);(190,30);
   (190,31);(190,32);(190,33);(190,34);(190,35);(190,36);(190,37);(190,38);
   (190,39);(190,40);(190,41);(190,42);(190,43);(190,44);(190,45);(190,46);
   (190,47);(347,30);(347,31);(347,32);(396,35);(396,36);(396,37);(389,9);
   (389,10);(389,11);(349,47);(349,48);(349,49);(389,12);(389,13);(389,14);
   (382,11);(382,12);(382,13);(349,57);(382,14);(382,15);(382,16);(374,83);
   (374,84);(374,85);(351,72);(190,48);(190,49);(190,50);(190,51);(190,52);
   (190,53);(190,54);(190,55);(190,56);(190,57);(190,58);(190,59);(190,60);
   (190,61);(190,62);(190,63);(190,64);(190,65);(190,66);(190,67);(190,68);
   (190,69);(190,70);(190,71);(190,72);(190,73);(190,74);(190,75);(190,76);
   (190,77);(190,78);(190,79);(190,80);(190,81);(190,82);(190,83);(190,84);
   (190,85);(190,86);(190,87);(190,88);(190,89);(190,90);(190,91);(190,92);
   (190,93);(190,94);(190,95);(190,96);(190,97);(190,98);(190,99);(190,100);
   (190,101);(190,102);(190,103);(190,104);(190,105);(190,106);(190,107);(190,108);
   (190,109);(190,110);(190,111);(351,73);(351,74);(351,75);(374,86);(374,87);
   (374,88);(367,60);(367,61);(367,62);(353,90);(353,91);(353,92);(367,63);
   (367,64);(367,65);(360,46);(360,47);(360,48);(360,50);(360,49);(360,51);
   (360,52);(360,53);(362,59);(362,116);(363,47);(367,66);(369,57);(369,82);
   (370,11);(370,70);(374,89);(376,80);(376,105);(377,34);(377,93);(382,17);
   (384,8);(384,65);(384,124);(389,15);(391,6);(391,31);(391,88);(392,19);
   (396,38);(398,29);(398,54);(398,111);(399,42);(401,99);(401,104);(402,101);
   (402,102);(402,103);(402,104);(345,111);(395,121);(395,122);(395,123);(395,124);
   (395,125);(395,126);(388,98);(388,99);(388,100);(388,101);(388,102);(388,103);
   (381,100);(381,101);(381,102);(381,103);(381,104);(381,105);(374,44);(374,45);
   (374,46);(374,47);(374,48);(374,49);(367,21);(367,22);(367,23);(367,24);
   (367,25);(367,26);(360,2);(360,3);(360,4);(360,6);(360,5);(360,7);
   (360,8);(360,9);(362,54);(362,111);(363,42);(367,27);(369,52);(369,77);
   (370,6);(370,65);(374,50);(376,75);(376,100);(377,29);(377,88);(381,106);
   (384,3);(384,60);(384,119);(388,104);(391,1);(391,26);(391,83);(392,14);
   (395,127);(398,24);(398,49);(398,106);(399,37);(401,109);(401,110);(402,36);
   (402,37);(402,91);(402,96);(402,105);(402,106);(402,107);(402,108);(402,109);
   (403,13);(403,14);(404,0);(404,118);(224,73);(403,15);(403,16);(404,1);
   (404,119);(345,2);(355,28);(355,29);(355,30);(355,31);(355,32);(355,33);
   (355,35);(355,36);(355,37);(355,38);(355,39);(355,40);(355,42);(355,43);
   (355,44);(355,45);(355,46);(355,47);(355,49);(355,50);(355,51);(355,52);
   (355,53);(355,54);(355,56);(355,57);(355,58);(355,59);(355,60);(355,61);
   (355,63);(355,64);(355,65);(355,66);(355,67);(355,68);(355,69);(355,70);
   (355,71);(355,72);(355,73);(355,74);(355,75);(355,76);(355,77);(355,78);
   (355,79);(355,80);(355,81);(355,82);(355,83);(355,84);(355,85);(355,86);
   (355,87);(355,88);(355,89);(355,90);(355,91);(355,92);(355,93);(355,94);
   (355,95);(355,96);(355,97);(355,100);(355,101);(355,102);(355,103);(355,104);
   (355,105)].
Definition nodes := map reference_type_position_statement positions.
Definition fields : seq (VarOrder.T * fgtyp) :=
[::(8909%num,Fuint 64);(8912%num,Fuint 64);(8969%num,Fuint 64);(8984%num,Fuint 64);
   (8987%num,Fuint 64);(9660%num,Fuint 64);(9668%num,Fuint 64);(9670%num,Fuint 64);
   (9700%num,Fuint 64);(9702%num,Fuint 64);(9704%num,Fuint 64);(9706%num,Fuint 64);
   (9708%num,Fuint 64);(9710%num,Fuint 64);(9712%num,Fuint 64);(9714%num,Fuint 64);
   (9716%num,Fuint 64);(9718%num,Fuint 64);(9720%num,Fuint 64);(9722%num,Fuint 64);
   (9724%num,Fuint 64);(9726%num,Fuint 64);(9728%num,Fuint 64);(9730%num,Fuint 64);
   (9732%num,Fuint 64);(9734%num,Fuint 64);(9736%num,Fuint 64);(9738%num,Fuint 64);
   (9740%num,Fuint 64);(9742%num,Fuint 64);(9744%num,Fuint 64);(9746%num,Fuint 64);
   (9748%num,Fuint 64);(9750%num,Fuint 64);(9752%num,Fuint 64);(9754%num,Fuint 64);
   (9756%num,Fuint 64);(9758%num,Fuint 64);(9760%num,Fuint 64);(9762%num,Fuint 64);
   (9764%num,Fuint 64);(9810%num,Fuint 64);(9818%num,Fuint 64);(9820%num,Fuint 64);
   (9917%num,Fuint 64);(9918%num,Fuint 64)].
Definition targets : seq VarOrder.T := [::14718%num;14616%num;14618%num;14617%num;14619%num;14508%num;14509%num;10165%num;
   10166%num;14820%num;10190%num;10191%num;14881%num;14883%num;14885%num;14886%num;
   14901%num;20889%num;20890%num;20892%num;20893%num;20894%num;14882%num;14884%num;
   14907%num;10186%num;15952%num;20891%num].
Lemma valid : all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute; reflexivity. Qed.
Lemma tags : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node nodes=true.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : check_type_targets targets (Fuint 64)
 (propagate_node_types nodes (frontier_type_table fields))=true.
Proof. vm_compute; reflexivity. Qed.
Lemma initial_types : all (fun f=> TE.vtyp f.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2) fields=true.
Proof. vm_compute; reflexivity. Qed.
Lemma frames : all (fun f=> all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) fields=true.
Proof. vm_compute; reflexivity. Qed.

(* Value equations only require these nodes and connections. *)
Definition selected_positions : seq (nat*nat) :=
[::(224,73);(403,15);(403,13);(403,16);(403,14);(404,1);(404,0);(404,119);
   (404,118);(402,109);(402,108);(355,105);(402,107);(402,106);(402,105);(402,96);
   (402,91);(355,104);(355,103);(355,102);(355,101);(355,100);(426,114);(422,84);
   (422,83);(425,127);(425,126);(422,59);(425,102);(422,63);(425,106);(422,58);
   (425,101)].
Definition statements : seq Circuit := [::lo_module_0_stmt_28745;lo_module_0_stmt_51599;lo_module_0_stmt_51597;
   lo_module_0_stmt_51600;lo_module_0_stmt_51598;lo_module_0_stmt_51713;
   lo_module_0_stmt_51712;lo_module_0_stmt_51831;lo_module_0_stmt_51830;
   lo_module_0_stmt_51565;lo_module_0_stmt_51564;lo_module_0_stmt_45545;
   lo_module_0_stmt_51563;lo_module_0_stmt_51562;lo_module_0_stmt_51561;
   lo_module_0_stmt_51552;lo_module_0_stmt_51547;lo_module_0_stmt_45544;
   lo_module_0_stmt_45543;lo_module_0_stmt_45542;lo_module_0_stmt_45541;
   lo_module_0_stmt_45540;lo_module_0_stmt_54642;lo_module_0_stmt_54100;
   lo_module_0_stmt_54099;lo_module_0_stmt_54527;lo_module_0_stmt_54526;
   lo_module_0_stmt_54075;lo_module_0_stmt_54502;lo_module_0_stmt_54079;
   lo_module_0_stmt_54506;lo_module_0_stmt_54074;lo_module_0_stmt_54501].
Lemma selected_source : map reference_type_position_statement selected_positions=statements.
Proof. vm_compute; reflexivity. Qed.
Lemma selected_valid : all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position selected_positions=true.
Proof. vm_compute; reflexivity. Qed.
Lemma filters : all x0_pending_filter statements=true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma source ps st :
 all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position ps=true ->
 List.In st (map reference_type_position_statement ps) -> List.In st lo_module_0_stmts.
Proof.
 move=> Valid In. apply List.in_map_iff in In as [pos [Same At]]. subst st.
 exact (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member pos
  (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Valid At)).
Qed.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In; split.
 - apply (source selected_positions st selected_valid). by rewrite selected_source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters In).
Qed.
Lemma node_pending st : List.In st nodes -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In; split.
 - exact (source positions st valid In).
 - have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
   destruct st; try discriminate Tag; reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ :
 List.In (id,typ) fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> In. apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types In)=> Found. exact Found.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames In).
Qed.
Lemma node_type id :
 List.In id targets -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> In.
 apply (checked_type_targets_sound fields nodes targets (Fuint 64) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=> [key typ] Member. exact (field_type key typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::]
     (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact (ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes tags node_pending).
 - exact checked.
 - exact In.
Qed.
End Actual.
End IMCExceptionReferenceBindings.
Print Assumptions IMCExceptionReferenceBindings.node_type.
