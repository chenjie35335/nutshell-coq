From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
  NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers
 TypeFlowCertificates X0ConnectionEquations OriginalX0Assertion
 ParameterizedRFTransitionCone.
From NutProof Require NutCoreValidIfTypeTable.
Module DUTMisalignmentExceptionBindings.
Definition control_equation_positions := [::18087;21986;18086;21984;21987;21985;20154;20142;20141;20143;20139;20138;20140;20144;20149;20148;20150;20146;20145;20147;20151;20152;19767;20132;20133;20134;19765;20129;20130;20131;20135;20093;20094;19713;19714;19715;19716;19717;20095;20125;20126;20127;20096;20097;20098;20122;20099;20100;20101;20123;20124;20128;20136;20117;20118;20119;20114;20115;20116;20120;19708;19709;19710;19711;19712;20092;20110;19609;19611;19613;19615;19617;19619;19621;19623;19625;19627;19629;19631;19633;19635;19637;19639;19641;19643;19645;19647;19649;19651;19653;19655;19657;19659;19661;19663;19665;19667;19669;19671;19673;19675;19677;19679;19681;20102;19317;19309;19310;19311;19301;19307;19308;19312;19313;19314;19315;19324;19325;19326;19327;19328;20103;20104;20105;20106;20111;20112;20107;20108;20109;20113;20121;20137;20153].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18087;lo_module_0_stmt_21986;lo_module_0_stmt_18086;lo_module_0_stmt_21984;lo_module_0_stmt_21987;lo_module_0_stmt_21985;lo_module_0_stmt_20154;lo_module_0_stmt_20142;lo_module_0_stmt_20141;lo_module_0_stmt_20143;lo_module_0_stmt_20139;lo_module_0_stmt_20138;lo_module_0_stmt_20140;lo_module_0_stmt_20144;lo_module_0_stmt_20149;lo_module_0_stmt_20148;lo_module_0_stmt_20150;lo_module_0_stmt_20146;lo_module_0_stmt_20145;lo_module_0_stmt_20147;lo_module_0_stmt_20151;lo_module_0_stmt_20152;lo_module_0_stmt_19767;lo_module_0_stmt_20132;lo_module_0_stmt_20133;lo_module_0_stmt_20134;lo_module_0_stmt_19765;lo_module_0_stmt_20129;lo_module_0_stmt_20130;lo_module_0_stmt_20131;lo_module_0_stmt_20135;lo_module_0_stmt_20093;lo_module_0_stmt_20094;lo_module_0_stmt_19713;lo_module_0_stmt_19714;lo_module_0_stmt_19715;lo_module_0_stmt_19716;lo_module_0_stmt_19717;lo_module_0_stmt_20095;lo_module_0_stmt_20125;lo_module_0_stmt_20126;lo_module_0_stmt_20127;lo_module_0_stmt_20096;lo_module_0_stmt_20097;lo_module_0_stmt_20098;lo_module_0_stmt_20122;lo_module_0_stmt_20099;lo_module_0_stmt_20100;lo_module_0_stmt_20101;lo_module_0_stmt_20123;lo_module_0_stmt_20124;lo_module_0_stmt_20128;lo_module_0_stmt_20136;lo_module_0_stmt_20117;lo_module_0_stmt_20118;lo_module_0_stmt_20119;lo_module_0_stmt_20114;lo_module_0_stmt_20115;lo_module_0_stmt_20116;lo_module_0_stmt_20120;lo_module_0_stmt_19708;lo_module_0_stmt_19709;lo_module_0_stmt_19710;lo_module_0_stmt_19711;lo_module_0_stmt_19712;lo_module_0_stmt_20092;lo_module_0_stmt_20110;lo_module_0_stmt_19609;lo_module_0_stmt_19611;lo_module_0_stmt_19613;lo_module_0_stmt_19615;lo_module_0_stmt_19617;lo_module_0_stmt_19619;lo_module_0_stmt_19621;lo_module_0_stmt_19623;lo_module_0_stmt_19625;lo_module_0_stmt_19627;lo_module_0_stmt_19629;lo_module_0_stmt_19631;lo_module_0_stmt_19633;lo_module_0_stmt_19635;lo_module_0_stmt_19637;lo_module_0_stmt_19639;lo_module_0_stmt_19641;lo_module_0_stmt_19643;lo_module_0_stmt_19645;lo_module_0_stmt_19647;lo_module_0_stmt_19649;lo_module_0_stmt_19651;lo_module_0_stmt_19653;lo_module_0_stmt_19655;lo_module_0_stmt_19657;lo_module_0_stmt_19659;lo_module_0_stmt_19661;lo_module_0_stmt_19663;lo_module_0_stmt_19665;lo_module_0_stmt_19667;lo_module_0_stmt_19669;lo_module_0_stmt_19671;lo_module_0_stmt_19673;lo_module_0_stmt_19675;lo_module_0_stmt_19677;lo_module_0_stmt_19679;lo_module_0_stmt_19681;lo_module_0_stmt_20102;lo_module_0_stmt_19317;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_19324;lo_module_0_stmt_19325;lo_module_0_stmt_19326;lo_module_0_stmt_19327;lo_module_0_stmt_19328;lo_module_0_stmt_20103;lo_module_0_stmt_20104;lo_module_0_stmt_20105;lo_module_0_stmt_20106;lo_module_0_stmt_20111;lo_module_0_stmt_20112;lo_module_0_stmt_20107;lo_module_0_stmt_20108;lo_module_0_stmt_20109;lo_module_0_stmt_20113;lo_module_0_stmt_20121;lo_module_0_stmt_20137;lo_module_0_stmt_20153].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Definition frontier : seq(VarOrder.T*fgtyp) := [::(44971%num,Fuint 1);(44972%num,Fuint 1);(41523%num,Fuint 1);(41524%num,Fuint 1);(41526%num,Fuint 1);(41527%num,Fuint 1);(41522%num,Fuint 1);(41525%num,Fuint 1);(41528%num,Fuint 1);(41529%num,Fuint 1);(41530%num,Fuint 1);(41531%num,Fuint 1);(41514%num,Fuint 1);(41515%num,Fuint 1);(41516%num,Fuint 1);(41517%num,Fuint 1);(41518%num,Fuint 1);(41519%num,Fuint 1);(41520%num,Fuint 1);(41521%num,Fuint 1);(41489%num,Fuint 1);(41490%num,Fuint 1);(41543%num,Fuint 1)].
Definition checked_types := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)frontier|None=>false end.
Lemma canonical_types : checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20154;lo_module_0_stmt_20142;lo_module_0_stmt_20141;lo_module_0_stmt_20143;lo_module_0_stmt_20139;lo_module_0_stmt_20138;lo_module_0_stmt_20140;lo_module_0_stmt_20144;lo_module_0_stmt_20149;lo_module_0_stmt_20148;lo_module_0_stmt_20150;lo_module_0_stmt_20146;lo_module_0_stmt_20145;lo_module_0_stmt_20147;lo_module_0_stmt_20151;lo_module_0_stmt_20152;lo_module_0_stmt_19767;lo_module_0_stmt_20132;lo_module_0_stmt_20133;lo_module_0_stmt_20134;lo_module_0_stmt_19765;lo_module_0_stmt_20129;lo_module_0_stmt_20130;lo_module_0_stmt_20131;lo_module_0_stmt_20135;lo_module_0_stmt_20093;lo_module_0_stmt_20094;lo_module_0_stmt_19713;lo_module_0_stmt_19714;lo_module_0_stmt_19715;lo_module_0_stmt_19716;lo_module_0_stmt_19717;lo_module_0_stmt_20095;lo_module_0_stmt_20125;lo_module_0_stmt_20126;lo_module_0_stmt_20127;lo_module_0_stmt_20096;lo_module_0_stmt_20097;lo_module_0_stmt_20098;lo_module_0_stmt_20122;lo_module_0_stmt_20099;lo_module_0_stmt_20100;lo_module_0_stmt_20101;lo_module_0_stmt_20123;lo_module_0_stmt_20124;lo_module_0_stmt_20128;lo_module_0_stmt_20136;lo_module_0_stmt_20117;lo_module_0_stmt_20118;lo_module_0_stmt_20119;lo_module_0_stmt_20114;lo_module_0_stmt_20115;lo_module_0_stmt_20116;lo_module_0_stmt_20120;lo_module_0_stmt_19708;lo_module_0_stmt_19709;lo_module_0_stmt_19710;lo_module_0_stmt_19711;lo_module_0_stmt_19712;lo_module_0_stmt_20092;lo_module_0_stmt_20110;lo_module_0_stmt_19609;lo_module_0_stmt_19611;lo_module_0_stmt_19613;lo_module_0_stmt_19615;lo_module_0_stmt_19617;lo_module_0_stmt_19619;lo_module_0_stmt_19621;lo_module_0_stmt_19623;lo_module_0_stmt_19625;lo_module_0_stmt_19627;lo_module_0_stmt_19629;lo_module_0_stmt_19631;lo_module_0_stmt_19633;lo_module_0_stmt_19635;lo_module_0_stmt_19637;lo_module_0_stmt_19639;lo_module_0_stmt_19641;lo_module_0_stmt_19643;lo_module_0_stmt_19645;lo_module_0_stmt_19647;lo_module_0_stmt_19649;lo_module_0_stmt_19651;lo_module_0_stmt_19653;lo_module_0_stmt_19655;lo_module_0_stmt_19657;lo_module_0_stmt_19659;lo_module_0_stmt_19661;lo_module_0_stmt_19663;lo_module_0_stmt_19665;lo_module_0_stmt_19667;lo_module_0_stmt_19669;lo_module_0_stmt_19671;lo_module_0_stmt_19673;lo_module_0_stmt_19675;lo_module_0_stmt_19677;lo_module_0_stmt_19679;lo_module_0_stmt_19681;lo_module_0_stmt_20102;lo_module_0_stmt_19317;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_19324;lo_module_0_stmt_19325;lo_module_0_stmt_19326;lo_module_0_stmt_19327;lo_module_0_stmt_19328;lo_module_0_stmt_20103;lo_module_0_stmt_20104;lo_module_0_stmt_20105;lo_module_0_stmt_20106;lo_module_0_stmt_20111;lo_module_0_stmt_20112;lo_module_0_stmt_20107;lo_module_0_stmt_20108;lo_module_0_stmt_20109;lo_module_0_stmt_20113;lo_module_0_stmt_20121;lo_module_0_stmt_20137;lo_module_0_stmt_20153].
Lemma type_tags : all(fun st=>match st with Snode _ _=>true|_=>false end)type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included st : List.In st type_nodes -> List.In st control_equation_statements.
Proof. unfold type_nodes,control_equation_statements. cbn[List.In]. tauto. Qed.
Definition targets1 : seq VarOrder.T := [::44971%num;44972%num;41523%num;41524%num;41526%num;41527%num;41522%num;41525%num;42038%num].
Lemma type_flow1 : check_type_targets targets1(Fuint 1)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2 : seq VarOrder.T := [::43290%num;43289%num].
Lemma type_flow2 : check_type_targets targets2(Fuint 2)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::43288%num;43287%num].
Lemma type_flow4 : check_type_targets targets4(Fuint 4)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets8 : seq VarOrder.T := [::43279%num;43280%num].
Lemma type_flow8 : check_type_targets targets8(Fuint 8)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets16 : seq VarOrder.T := [::43277%num;43278%num;43251%num].
Lemma type_flow16 : check_type_targets targets16(Fuint 16)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMisalignmentExceptionBindings.
