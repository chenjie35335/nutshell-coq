From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes DUTFrontendPipelineBits ParameterizedRFTransitionCone ActualRegisterLane ActualFlatEdgeView ReferenceImmediateMuxSemantics ValueFlowCertificates ValueFlowTypedTargets.
Module FetchRequestHandshakeControl.






Definition fields:seq(VarOrder.T*fgtyp):=[::(187%num,Fuint 1);(204%num,Fuint 1);(5858%num,Fuint 1);(5859%num,Fuint 1);(5851%num,Fuint 1);(5847%num,Fuint 1);(156%num,Fuint 1);(188%num,Fuint 1);(203%num,Fuint 1);(46719%num,Fuint 1);(46593%num,Fuint 1);(1342%num,Fuint 1);(1341%num,Fuint 1);(155%num,Fuint 1);(5860%num,Fuint 1);(5846%num,Fuint 1);(5802%num,Fuint 1);(5797%num,Fuint 1);(5630%num,Fuint 1)].
Definition frontier_fields:seq(VarOrder.T*fgtyp):=[::(187%num,Fuint 1);(204%num,Fuint 1);(5858%num,Fuint 1);(5859%num,Fuint 1);(156%num,Fuint 1);(188%num,Fuint 1);(203%num,Fuint 1);(46719%num,Fuint 1);(46593%num,Fuint 1);(1342%num,Fuint 1);(1341%num,Fuint 1);(155%num,Fuint 1);(5842%num,Fuint 1)].
Definition checked_fields:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)frontier_fields|None=>false end.
Lemma canonical_fields:checked_fields=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma frontier_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In(id,Fuint 1)frontier_fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=canonical_fields. unfold checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id(Fuint 1)Found).
Qed.
Definition node_ids:seq VarOrder.T:=[::5851%num;5847%num;5860%num;5846%num;5802%num;5797%num;5630%num].
Lemma node_types {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(fun id=>TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)node_ids.
Proof.
 have F187:TE.vtyp 187%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F204:TE.vtyp 204%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F5858:TE.vtyp 5858%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F5859:TE.vtyp 5859%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F156:TE.vtyp 156%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F188:TE.vtyp 188%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F203:TE.vtyp 203%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F46719:TE.vtyp 46719%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F46593:TE.vtyp 46593%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F1342:TE.vtyp 1342%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F1341:TE.vtyp 1341%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F155:TE.vtyp 155%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have F5842:TE.vtyp 5842%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply frontier_type;cbn[frontier_fields List.In];tauto.
 have T5851:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,8) 5851%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5845%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(erefl _)(erefl true)).
 change(TE.vtyp 5851%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5851.
 have T5867:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,114) 5867%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5868%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(erefl _)(erefl true)).
 change(TE.vtyp 5867%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5867.
 have T5866:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,115) 5866%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (168%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))(erefl _)(erefl true)).
 change(TE.vtyp 5866%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5866.
 have T5845:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,116) 5845%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5867%num)) (@Eref VarOrder.T (5866%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T5845. rewrite ?T5867 ?T5866 in T5845.
 have T5847:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,19) 5847%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5842%num)) (@Eref VarOrder.T (5845%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T5847. rewrite ?F5842 ?T5845 in T5847.
 have T5860:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,123) 5860%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (204%num)) (@Eref VarOrder.T (5858%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T5860. rewrite ?F204 ?F5858 in T5860.
 have T5846:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,11) 5846%num (@Emux VarOrder.T (@Eref VarOrder.T (5851%num)) (@Eref VarOrder.T (204%num)) (@Eref VarOrder.T (5859%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T5846. rewrite ?T5851 ?F204 ?F5859 in T5846.
 have T5802:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,12) 5802%num (@Emux VarOrder.T (@Eref VarOrder.T (5851%num)) (@Eref VarOrder.T (188%num)) (@Eref VarOrder.T (5858%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T5802. rewrite ?T5851 ?F188 ?F5858 in T5802.
 have T5797:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,22) 5797%num (@Emux VarOrder.T (@Eref VarOrder.T (5847%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5846%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T5797. rewrite ?T5847 ?T5846 in T5797.
 have T5630:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(462,45) 5630%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (187%num)) (@Eref VarOrder.T (156%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T5630. rewrite ?F187 ?F156 in T5630.
 unfold node_ids.
 constructor;[exact T5851|].
 constructor;[exact T5847|].
 constructor;[exact T5860|].
 constructor;[exact T5846|].
 constructor;[exact T5802|].
 constructor;[exact T5797|].
 constructor;[exact T5630|].
 constructor. Qed.
Lemma field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In(id,Fuint 1)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Class:List.In(id,Fuint 1)frontier_fields \/List.In id node_ids.
 { cbn[fields List.In]in Member.
   do 19 (destruct Member as[Equal|Member];
     [inversion Equal;subst;cbn[frontier_fields node_ids List.In];tauto|]).
   contradiction. }
 destruct Class as[Initial|Node];first exact(frontier_type view id Initial).
 exact((proj1(List.Forall_forall _ _)(node_types view))id Node).
Qed.
Definition control_equation_positions := [::58875;58891;58892;58902;59181;64999;15448;15574;64535;58952;65025;58957;65007;59226;58680;58681;9545;58888;58899].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_58875;lo_module_0_stmt_58891;lo_module_0_stmt_58892;lo_module_0_stmt_58902;lo_module_0_stmt_59181;lo_module_0_stmt_64999;lo_module_0_stmt_15448;lo_module_0_stmt_15574;lo_module_0_stmt_64535;lo_module_0_stmt_58952;lo_module_0_stmt_65025;lo_module_0_stmt_58957;lo_module_0_stmt_65007;lo_module_0_stmt_59226;lo_module_0_stmt_58680;lo_module_0_stmt_58681;lo_module_0_stmt_9545;lo_module_0_stmt_58888;lo_module_0_stmt_58899].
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
Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::(@Snode VarOrder.T (5860%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (204%num)) (@Eref VarOrder.T (5858%num))));(@Snode VarOrder.T (5846%num) (@Emux VarOrder.T (@Eref VarOrder.T (5851%num)) (@Eref VarOrder.T (204%num)) (@Eref VarOrder.T (5859%num))));(@Snode VarOrder.T (5802%num) (@Emux VarOrder.T (@Eref VarOrder.T (5851%num)) (@Eref VarOrder.T (188%num)) (@Eref VarOrder.T (5858%num))));(@Snode VarOrder.T (5797%num) (@Emux VarOrder.T (@Eref VarOrder.T (5847%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5846%num))));(@Snode VarOrder.T (5630%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (187%num)) (@Eref VarOrder.T (156%num))))].
Definition frontier(a b c d e f g:bool):=[::(187%num,(Fuint 1,[::a]));(204%num,(Fuint 1,[::b]));(5858%num,(Fuint 1,[::c]));(5859%num,(Fuint 1,[::d]));(5851%num,(Fuint 1,[::e]));(5847%num,(Fuint 1,[::f]));(156%num,(Fuint 1,[::g]));(188%num,(Fuint 1,[::a]))].
Definition targets(a b c d e f g:bool):=[::(5860%num,(Fuint 1,[::b&&c]));(5802%num,(Fuint 1,[::if e then a else c]));(5797%num,(Fuint 1,[::if f then false else if e then b else d]));(5630%num,(Fuint 1,[::a&&g]))].
Lemma certificate a b c d e f g:
 all(fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier a b c d e f g)nodes))(targets a b c d e f g)=true.
Proof. destruct a,b,c,d,e,f,g;vm_compute;reflexivity. Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field:=apply field_type;cbn[fields List.In];tauto.
Ltac pending:=apply control_equation_pending;cbn[control_equation_statements List.In];tauto.
Lemma equations {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof.
 unfold nodes.
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,123) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,11) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,12) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,22) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(462,45) _ _ (erefl _)(erefl true))|].
 constructor. Qed.
Theorem actual_controls {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 exists a b c d e f,
 Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e] /\
 Store.acc 5860%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b&&c] /\
 Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a&&(if f then false else if e then b else d)] /\
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::if e then a else c] /\
 Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b].
Proof.
 have[a W187]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 187%num 5597%num ltac:(pending)ltac:(field).
 have[b W204]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 204%num 203%num ltac:(pending)ltac:(field).
 have[c W5858]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 5858%num 6027%num ltac:(pending)ltac:(field).
 have[d W5859]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 5859%num 6026%num ltac:(pending)ltac:(field).
 have[g W156]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 156%num 155%num ltac:(pending)ltac:(field).
 have[e W5851]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.node_bit view 5851%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5845%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(pending)ltac:(field).
 have[f W5847]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.node_bit view 5847%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5842%num)) (@Eref VarOrder.T (5845%num))) ltac:(pending)ltac:(field).
 have W188:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 188%num 187%num 1 ltac:(pending)ltac:(field).
 rewrite W187 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /= in W188.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier a b c d e f g).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
   constructor;[split;[field|exact W187]|].
   constructor;[split;[field|exact W204]|].
   constructor;[split;[field|exact W5858]|].
   constructor;[split;[field|exact W5859]|].
   constructor;[split;[field|exact W5851]|].
   constructor;[split;[field|exact W5847]|].
   constructor;[split;[field|exact W156]|].
   constructor;[split;[field|exact W188]|].
   constructor. }
 have Target:forall id word,List.In(id,(Fuint 1,word))(targets a b c d e f g)->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
 { move=>id word Member.
   have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate a b c d e f g)Member.
   exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
     (frontier a b c d e f g)nodes id(Fuint 1)word choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front(equations view)Check)). }
 have V5860:=Target 5860%num[::b&&c]ltac:(cbn[targets List.In];tauto).
 have V5802:=Target 5802%num[::if e then a else c]ltac:(cbn[targets List.In];tauto).
 have V5797:=Target 5797%num[::if f then false else if e then b else d]ltac:(cbn[targets List.In];tauto).
 have V5630:=Target 5630%num[::a&&g]ltac:(cbn[targets List.In];tauto).
 have C156:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 156%num 155%num 1 ltac:(pending)ltac:(field).
 have C155:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 155%num 5797%num 1 ltac:(pending)ltac:(field).
 rewrite C155 V5797 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /= in C156.
 rewrite W156 in C156. have G:g=(if f then false else if e then b else d) by inversion C156.
 have C46593:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46593%num 1342%num 1 ltac:(pending)ltac:(field).
 have C1342:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1342%num 1341%num 1 ltac:(pending)ltac:(field).
 have C1341:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1341%num 5802%num 1 ltac:(pending)ltac:(field).
 have C204:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 204%num 203%num 1 ltac:(pending)ltac:(field).
 have C203:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 203%num 46719%num 1 ltac:(pending)ltac:(field).
 have Ready:Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b].
 { rewrite C203 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in C204.
   (* The sink46719 itself is a width-one connected value. *)
   have[ready ReadyWord]:=NutProof.DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46719%num 46588%num ltac:(pending)ltac:(field).
   rewrite ReadyWord NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /= W204 in C204.
   have Equal:b=ready by inversion C204. by rewrite ReadyWord -Equal. }
 exists a,b,c,d,e,f. split;first exact W5851. split;first exact V5860.
 split;first by rewrite V5630 G.
 split;last exact Ready.
 by rewrite C46593 C1342 C1341 V5802 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /=.
Qed.
Theorem direct_cache_write_accepted {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Direct Active. have[a[b[c[d[e[f[Select[Relay[Cache[Valid Ready]]]]]]]]]]:=actual_controls view.
 rewrite Select in Direct. destruct e;last discriminate Direct.
 rewrite Cache in Active. destruct a,b,f;try discriminate Active;split;[exact Valid|exact Ready].
Qed.
Theorem translated_relay_write_accepted {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 5860%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Translated Active. have[a[b[c[d[e[f[Select[Relay[Cache[Valid Ready]]]]]]]]]]:=actual_controls view.
 rewrite Select in Translated. destruct e;first discriminate Translated.
 rewrite Relay in Active. destruct b,c;try discriminate Active;split;[exact Valid|exact Ready].
Qed.
Print Assumptions direct_cache_write_accepted.
Print Assumptions translated_relay_write_accepted.
End FetchRequestHandshakeControl.
