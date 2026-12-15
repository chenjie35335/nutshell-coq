From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTPMPHoldBindings TypeFlowCertificates ActualSelectedNodeEquations ActualFlatEdgeView ActualRegisterLane.
Module DUTSoftwareCSRTypes.






Definition fields:seq VarOrder.T:=[::41867%num;41971%num;44019%num;41869%num;41967%num;43998%num;41887%num;41989%num;43931%num;43930%num;41875%num;41972%num;43985%num;41879%num;41966%num;43812%num;41891%num;41982%num;43854%num;41893%num;41983%num;43992%num;41895%num;41993%num;43964%num;41897%num;41994%num;43938%num;41899%num;41981%num;43833%num;43958%num].
Definition extra_frontier:seq(VarOrder.T*fgtyp):=[::].
Definition frontier:=NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.frontier++extra_frontier.
Definition extra_positions:seq nat:=[::19067;19333;19334;19335;19336;19337;19036;19354;19355;19356;19357;19358;19078;19447;19448;19449;19450;19396;19397;19398;19399;19400;19451;19032;19368;19369;19370;19371;19372;19034;19589;19590;19591;19592;19593;19547;19548;19549;19550;19551;19361;19362;19363;19364;19365;19082;19389;19390;19391;19392;19393;19080;19440;19441;19442;19443;19444;19084;19568;19569;19570;19571;19572].
Definition extra_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19067;lo_module_0_stmt_19333;lo_module_0_stmt_19334;lo_module_0_stmt_19335;lo_module_0_stmt_19336;lo_module_0_stmt_19337;lo_module_0_stmt_19036;lo_module_0_stmt_19354;lo_module_0_stmt_19355;lo_module_0_stmt_19356;lo_module_0_stmt_19357;lo_module_0_stmt_19358;lo_module_0_stmt_19078;lo_module_0_stmt_19447;lo_module_0_stmt_19448;lo_module_0_stmt_19449;lo_module_0_stmt_19450;lo_module_0_stmt_19396;lo_module_0_stmt_19397;lo_module_0_stmt_19398;lo_module_0_stmt_19399;lo_module_0_stmt_19400;lo_module_0_stmt_19451;lo_module_0_stmt_19032;lo_module_0_stmt_19368;lo_module_0_stmt_19369;lo_module_0_stmt_19370;lo_module_0_stmt_19371;lo_module_0_stmt_19372;lo_module_0_stmt_19034;lo_module_0_stmt_19589;lo_module_0_stmt_19590;lo_module_0_stmt_19591;lo_module_0_stmt_19592;lo_module_0_stmt_19593;lo_module_0_stmt_19547;lo_module_0_stmt_19548;lo_module_0_stmt_19549;lo_module_0_stmt_19550;lo_module_0_stmt_19551;lo_module_0_stmt_19361;lo_module_0_stmt_19362;lo_module_0_stmt_19363;lo_module_0_stmt_19364;lo_module_0_stmt_19365;lo_module_0_stmt_19082;lo_module_0_stmt_19389;lo_module_0_stmt_19390;lo_module_0_stmt_19391;lo_module_0_stmt_19392;lo_module_0_stmt_19393;lo_module_0_stmt_19080;lo_module_0_stmt_19440;lo_module_0_stmt_19441;lo_module_0_stmt_19442;lo_module_0_stmt_19443;lo_module_0_stmt_19444;lo_module_0_stmt_19084;lo_module_0_stmt_19568;lo_module_0_stmt_19569;lo_module_0_stmt_19570;lo_module_0_stmt_19571;lo_module_0_stmt_19572].
Definition nodes:=NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_nodes++extra_nodes.
Lemma extra_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)extra_positions=extra_nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma extra_bounds:all(fun n=>n<size lo_module_0_stmts)extra_positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma extra_filter:all x0_pending_filter extra_nodes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma extra_initial:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==f.2)extra_frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma extra_frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)extra_frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma certificate:NutProof.TypeFlowCertificates.check_type_targets fields(Fuint 64)(NutProof.TypeFlowCertificates.propagate_node_types nodes(NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_sound(actual:TE.env):NutProof.TypeFlowCertificates.frontier_type_facts actual frontier ->List.Forall(NutProof.TypeFlowCertificates.type_node_equation actual)nodes ->
 forall id,List.In id fields ->TE.vtyp id actual=Fuint 64.
Proof. move=>Front Types. exact(@NutProof.TypeFlowCertificates.checked_type_targets_sound frontier nodes fields(Fuint 64)actual Front Types certificate). Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma extra_pending st:List.In st extra_nodes->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -extra_slice in Member. apply(selected_nth_member (@Sskip VarOrder.T)lo_module_0_stmts extra_positions);last exact Member.
   move=>n In. exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ extra_bounds In).
 - exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ extra_filter Member).
Qed.
Lemma all_pending st:List.In st nodes->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. apply List.in_app_or in Member as[Base|Extra];[exact(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_pending _ Base)|exact(extra_pending _ Extra)]. Qed.
Lemma tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node nodes=true.
Proof. reflexivity. Qed.
Lemma field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member.
 have Front:NutProof.TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { unfold frontier. apply List.Forall_app. split.
   - apply List.Forall_forall. move=>[key typ]In.
     apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
     + rewrite type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct.
       move/eqP:(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.initial_frontier In)=>Found. exact Found.
     + exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.frame_frontier In).
   - apply List.Forall_forall. move=>[key typ]In.
     have Initial:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ extra_initial In.
     have Frame:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ extra_frames In.
     cbn[fst snd]in Initial,Frame. move/eqP:Initial=>Initial.
     exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view key typ Initial Frame). }
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes tags all_pending.
 have Types:=NutProof.TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)nodes Facts.
 exact(type_sound(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Front Types id Member).
Qed.
End DUTSoftwareCSRTypes.
