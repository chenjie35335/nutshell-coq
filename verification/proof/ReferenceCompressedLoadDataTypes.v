From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings ReferenceImmediateMuxSemantics ReferenceLDDataShape ReferenceCompressedMemoryReportTypes ReferenceRFSharedTypeCertificates.
Module ReferenceCompressedLoadDataTypes.
Definition nodes:seq(fstmt VarOrder.T):=[::lo_module_0_stmt_38581;lo_module_0_stmt_38582;lo_module_0_stmt_38863;lo_module_0_stmt_38589;lo_module_0_stmt_38587;lo_module_0_stmt_38585;lo_module_0_stmt_38583;lo_module_0_stmt_38584;lo_module_0_stmt_38586;lo_module_0_stmt_38588;lo_module_0_stmt_38590;lo_module_0_stmt_38864;lo_module_0_stmt_38865;lo_module_0_stmt_38866;lo_module_0_stmt_38867;lo_module_0_stmt_38868;lo_module_0_stmt_38869;lo_module_0_stmt_38870;lo_module_0_stmt_41764;lo_module_0_stmt_41765;lo_module_0_stmt_42046;lo_module_0_stmt_41772;lo_module_0_stmt_41770;lo_module_0_stmt_41768;lo_module_0_stmt_41766;lo_module_0_stmt_41767;lo_module_0_stmt_41769;lo_module_0_stmt_41771;lo_module_0_stmt_41773;lo_module_0_stmt_42047;lo_module_0_stmt_42048;lo_module_0_stmt_42050;lo_module_0_stmt_42051;lo_module_0_stmt_37768;lo_module_0_stmt_37769;lo_module_0_stmt_38050;lo_module_0_stmt_37776;lo_module_0_stmt_37774;lo_module_0_stmt_37772;lo_module_0_stmt_37770;lo_module_0_stmt_37771;lo_module_0_stmt_37773;lo_module_0_stmt_37775;lo_module_0_stmt_37777;lo_module_0_stmt_38051;lo_module_0_stmt_38052;lo_module_0_stmt_38053;lo_module_0_stmt_38054;lo_module_0_stmt_38055;lo_module_0_stmt_38056;lo_module_0_stmt_38057;lo_module_0_stmt_41050;lo_module_0_stmt_41051;lo_module_0_stmt_41332;lo_module_0_stmt_41058;lo_module_0_stmt_41056;lo_module_0_stmt_41054;lo_module_0_stmt_41052;lo_module_0_stmt_41053;lo_module_0_stmt_41055;lo_module_0_stmt_41057;lo_module_0_stmt_41059;lo_module_0_stmt_41333;lo_module_0_stmt_41334;lo_module_0_stmt_41336;lo_module_0_stmt_41337].
Definition positions:seq(nat*nat):=[::(301,53);(301,54);(303,79);(301,61);(301,59);(301,57);(301,55);(301,56);(301,58);(301,60);(301,62);(303,80);(303,81);(303,82);(303,83);(303,84);(303,85);(303,86);(326,36);(326,37);(328,62);(326,44);(326,42);(326,40);(326,38);(326,39);(326,41);(326,43);(326,45);(328,63);(328,64);(328,66);(328,67);(295,8);(295,9);(297,34);(295,16);(295,14);(295,12);(295,10);(295,11);(295,13);(295,15);(295,17);(297,35);(297,36);(297,37);(297,38);(297,39);(297,40);(297,41);(320,90);(320,91);(322,116);(320,98);(320,96);(320,94);(320,92);(320,93);(320,95);(320,97);(320,99);(322,117);(322,118);(322,120);(322,121)].
Lemma selected_source:map reference_type_position_statement positions=nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma positions_valid:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tags:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. vm_compute;reflexivity. Qed.
Definition frontier:seq(VarOrder.T*fgtyp):=[::(24316%num,Fuint 64);(27281%num,Fuint 64);(24319%num,Fuint 64);(27902%num,Fuint 64);(24891%num,Fuint 64)].
Definition targets1:seq VarOrder.T:=[::27463%num;27465%num;27467%num;27468%num;27274%num;27273%num;24501%num;24503%num;24505%num;24506%num;28084%num;28086%num;28088%num;28089%num;27895%num;27894%num;25073%num;25075%num;25077%num;25078%num].
Lemma certificate1:check_type_targets targets1(Fuint 1)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets3:seq VarOrder.T:=[::27469%num;24507%num;28090%num;25079%num].
Lemma certificate3:check_type_targets targets3(Fuint 3)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets6:seq VarOrder.T:=[::27278%num;24315%num;27899%num;24888%num].
Lemma certificate6:check_type_targets targets6(Fuint 6)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets32:seq VarOrder.T:=[::27271%num;27272%num;27892%num;27893%num].
Lemma certificate32:check_type_targets targets32(Fuint 32)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets64:seq VarOrder.T:=[::27277%num;27466%num;27464%num;27462%num;27276%num;27275%num;27270%num;27268%num;24314%num;24504%num;24502%num;24500%num;24313%num;24312%num;24310%num;24309%num;24307%num;27898%num;28087%num;28085%num;28083%num;27897%num;27896%num;27891%num;27890%num;24887%num;25076%num;25074%num;25072%num;24886%num;24885%num;24883%num;24882%num;24881%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(fun st=>match st with Snode sink body=>LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body|_=>False end)nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
 rewrite -selected_source in Member. apply List.in_map_iff in Member as[position[Same InPositions]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid InPositions.
 have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid.
 rewrite Same in Actual. destruct st;try discriminate Tag.
 apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply type_source_snode_pending. exact Actual.
Qed.
Lemma frontier_facts:frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
Proof.
 unfold frontier_type_facts,frontier.
 apply List.Forall_cons;first exact(proj1(ReferenceLDDataShape.ReferenceLDDataShape.actual_raw view)).
 apply List.Forall_cons;first exact(ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.node64 view 27281%num (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 27281%num ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.targets64 Logic.eq_refl)).
 apply List.Forall_cons;first exact(ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.node64 view 24319%num (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 24319%num ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.targets64 Logic.eq_refl)).
 apply List.Forall_cons;first exact(ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.node64 view 27902%num (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 27902%num ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.targets64 Logic.eq_refl)).
 apply List.Forall_cons;first exact(ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.node64 view 24891%num (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 24891%num ReferenceCompressedMemoryReportTypes.ReferenceCompressedMemoryReportTypes.targets64 Logic.eq_refl)).
 constructor.
Qed.
Lemma type1 id:id \in targets1 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. apply(checked_type_targets_sound frontier nodes targets1(Fuint 1)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact frontier_facts.
 - exact(formal_node_equations_give_type_equations choices phase[::]_ _ nodes equations).
 - exact certificate1.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma type3 id:id \in targets3 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof.
 move=>Member. apply(checked_type_targets_sound frontier nodes targets3(Fuint 3)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact frontier_facts.
 - exact(formal_node_equations_give_type_equations choices phase[::]_ _ nodes equations).
 - exact certificate3.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma type6 id:id \in targets6 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 move=>Member. apply(checked_type_targets_sound frontier nodes targets6(Fuint 6)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact frontier_facts.
 - exact(formal_node_equations_give_type_equations choices phase[::]_ _ nodes equations).
 - exact certificate6.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma type32 id:id \in targets32 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 move=>Member. apply(checked_type_targets_sound frontier nodes targets32(Fuint 32)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact frontier_facts.
 - exact(formal_node_equations_give_type_equations choices phase[::]_ _ nodes equations).
 - exact certificate32.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma type64 id:id \in targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. apply(checked_type_targets_sound frontier nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact frontier_facts.
 - exact(formal_node_equations_give_type_equations choices phase[::]_ _ nodes equations).
 - exact certificate64.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
End Actual.
End ReferenceCompressedLoadDataTypes.
