From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortLoadBindings.
Module DUTLSUOuterCompletionBindings.
Definition wires : seq (VarOrder.T * fgtyp) := [::(80153%num,Fuint 3);(76059%num,Fuint 1);(76024%num,Fuint 1);(76021%num,Fuint 1);(80187%num,Fuint 1);(80186%num,Fuint 1);(80250%num,Fuint 1);(76071%num,Fuint 1);(76439%num,Fuint 1);(80167%num,Fuint 1)].
Definition wire_check (kv:VarOrder.T*fgtyp) := match kv.2 with Fuint width=>check_wire CheckerSnapshot.CheckerSnapshot.table CheckerSnapshot.CheckerSnapshot.base kv.1 width|_=>false end.
Lemma wires_ok : all wire_check wires=true.
Proof. vm_compute. reflexivity. Qed.
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18387;lo_module_0_stmt_18402;lo_module_0_stmt_18417;lo_module_0_stmt_18435;lo_module_0_stmt_18443;lo_module_0_stmt_18451;lo_module_0_stmt_18459;lo_module_0_stmt_18468;lo_module_0_stmt_18478;lo_module_0_stmt_18327;lo_module_0_stmt_18317;lo_module_0_stmt_18318;lo_module_0_stmt_18328;lo_module_0_stmt_18342;lo_module_0_stmt_18488;lo_module_0_stmt_18492;lo_module_0_stmt_18493;lo_module_0_stmt_18494;lo_module_0_stmt_18496;lo_module_0_stmt_18332;lo_module_0_stmt_18214;lo_module_0_stmt_18539;lo_module_0_stmt_18540;lo_module_0_stmt_18528].
Definition positions : seq nat := [::18387;18402;18417;18435;18443;18451;18459;18468;18478;18327;18317;18318;18328;18342;18488;18492;18493;18494;18496;18332;18214;18539;18540;18528].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all DUTALUBitwise64Bindings.x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
Lemma member_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Member' := Member. rewrite <- selected_slice in Member'.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i In. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.
Lemma wire_type choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In(identifier,Fuint width)wires -> TE.vtyp identifier(ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=>Member. have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ wires_ok Member.
 exact (CheckerRows.CheckerRows.wire (RFStorage.snapshot view) _ _ Check).
Qed.
Print Assumptions wire_type.
End DUTLSUOuterCompletionBindings.
Module DUTLSUOuterCompletionTypes.


Definition nodes : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18387;lo_module_0_stmt_18402;lo_module_0_stmt_18417;lo_module_0_stmt_18435;lo_module_0_stmt_18443;lo_module_0_stmt_18451;lo_module_0_stmt_18459;lo_module_0_stmt_18468;lo_module_0_stmt_18478;lo_module_0_stmt_18327;lo_module_0_stmt_18317;lo_module_0_stmt_18318;lo_module_0_stmt_18328;lo_module_0_stmt_18342;lo_module_0_stmt_18488;lo_module_0_stmt_18492;lo_module_0_stmt_18493;lo_module_0_stmt_18494;lo_module_0_stmt_18496;lo_module_0_stmt_18332].
Definition targets : seq VarOrder.T := [::80234%num;80370%num;80211%num;80210%num;80235%num;80226%num;80229%num;80228%num;80225%num;80198%num;80126%num].
Lemma type_certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types nodes (frontier_type_table DUTLSUOuterCompletionBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) DUTLSUOuterCompletionBindings.wires.
Proof.
 unfold frontier_type_facts,DUTLSUOuterCompletionBindings.wires.
 repeat (apply List.Forall_cons; [apply DUTLSUOuterCompletionBindings.wire_type; cbn [DUTLSUOuterCompletionBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st DUTLSUOuterCompletionBindings.statements.
 { cbn[nodes List.In]in Member. cbn[DUTLSUOuterCompletionBindings.statements List.In];tauto. }
 have Pending:=DUTLSUOuterCompletionBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound DUTLSUOuterCompletionBindings.wires nodes targets (Fuint 1) (ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTLSUOuterCompletionTypes.
Module DUTLoadResultRouteTypes.


Definition nodes : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18057;lo_module_0_stmt_18058;lo_module_0_stmt_18059;lo_module_0_stmt_18060;lo_module_0_stmt_18061;lo_module_0_stmt_18062;lo_module_0_stmt_18063;lo_module_0_stmt_18064;lo_module_0_stmt_18065;lo_module_0_stmt_18066;lo_module_0_stmt_18067;lo_module_0_stmt_18068;lo_module_0_stmt_18069;lo_module_0_stmt_18070;lo_module_0_stmt_18071;lo_module_0_stmt_18072;lo_module_0_stmt_18073;lo_module_0_stmt_18074;lo_module_0_stmt_18075;lo_module_0_stmt_18076;lo_module_0_stmt_18077;lo_module_0_stmt_18078;lo_module_0_stmt_18079;lo_module_0_stmt_18080;lo_module_0_stmt_18081;lo_module_0_stmt_18082;lo_module_0_stmt_18083;lo_module_0_stmt_18084;lo_module_0_stmt_18085;lo_module_0_stmt_18086;lo_module_0_stmt_18087;lo_module_0_stmt_18088;lo_module_0_stmt_18089;lo_module_0_stmt_18090;lo_module_0_stmt_18091;lo_module_0_stmt_18092;lo_module_0_stmt_18093;lo_module_0_stmt_18094;lo_module_0_stmt_18095;lo_module_0_stmt_18096;lo_module_0_stmt_18097;lo_module_0_stmt_18098;lo_module_0_stmt_18099;lo_module_0_stmt_18100;lo_module_0_stmt_18101;lo_module_0_stmt_18102;lo_module_0_stmt_18103;lo_module_0_stmt_18104;lo_module_0_stmt_18105;lo_module_0_stmt_18106;lo_module_0_stmt_18107;lo_module_0_stmt_18108;lo_module_0_stmt_18109;lo_module_0_stmt_18110;lo_module_0_stmt_18111;lo_module_0_stmt_18112;lo_module_0_stmt_18113;lo_module_0_stmt_18114;lo_module_0_stmt_18115;lo_module_0_stmt_18116;lo_module_0_stmt_18117;lo_module_0_stmt_18118;lo_module_0_stmt_18119;lo_module_0_stmt_18120;lo_module_0_stmt_18121;lo_module_0_stmt_18122;lo_module_0_stmt_18123;lo_module_0_stmt_18124;lo_module_0_stmt_18125;lo_module_0_stmt_18126;lo_module_0_stmt_18127;lo_module_0_stmt_18128;lo_module_0_stmt_18129;lo_module_0_stmt_18130;lo_module_0_stmt_18131;lo_module_0_stmt_18132;lo_module_0_stmt_18133;lo_module_0_stmt_18134;lo_module_0_stmt_18135;lo_module_0_stmt_18136;lo_module_0_stmt_18137;lo_module_0_stmt_18138;lo_module_0_stmt_18139;lo_module_0_stmt_18140;lo_module_0_stmt_18141;lo_module_0_stmt_18142;lo_module_0_stmt_18143;lo_module_0_stmt_18162;lo_module_0_stmt_18163;lo_module_0_stmt_18164;lo_module_0_stmt_18512;lo_module_0_stmt_18513].
Definition targets : seq VarOrder.T := [::80518%num;80517%num;80471%num;80209%num;80197%num].
Definition frontiers_table := DUTLoadResultRouteBindings.wires ++ [::(80210%num,Fuint 1)].
Lemma type_certificate : check_type_targets targets (Fuint 64)
 (propagate_node_types nodes (frontier_type_table frontiers_table))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) frontiers_table.
Proof.
 unfold frontier_type_facts,frontiers_table,DUTLoadResultRouteBindings.wires.
 repeat (apply List.Forall_cons; [apply DUTLoadResultRouteBindings.wire_type; cbn [DUTLoadResultRouteBindings.wires List.In];tauto|]).
 apply List.Forall_cons.
 - apply DUTLSUOuterCompletionTypes.node_type.
   cbn[DUTLSUOuterCompletionTypes.targets List.In];tauto.
 - constructor.
Qed.
Lemma equations choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st DUTLoadResultRouteBindings.statements.
 { cbn[nodes List.In]in Member. cbn[DUTLoadResultRouteBindings.statements List.In];tauto. }
 have Pending:=DUTLoadResultRouteBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply (checked_type_targets_sound frontiers_table nodes targets (Fuint 64) (ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTLoadResultRouteTypes.
Module DUTLoadResultRoute.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=first[apply DUTLoadResultRouteBindings.wire_type;unfold DUTLoadResultRouteBindings.wires;cbn[List.In];tauto|apply DUTLoadResultRouteTypes.node_type;unfold DUTLoadResultRouteTypes.targets;cbn[List.In];tauto].
Definition selected_data store :=
 if is_zero(Store.acc 80211%num store) then
   if is_zero(Store.acc 80213%num store) then
     if is_zero(Store.acc 80519%num store) then
       firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num store)
     else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 80518%num store)
   else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 80150%num store)
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 63(Store.acc 80210%num store)).
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma alias sink source width:List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))DUTLoadResultRouteBindings.statements ->List.In(sink,Fuint width)DUTLoadResultRouteBindings.wires ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source store).
Proof. move=>Member Ty. exact(ActualRegisterLane.lane_reference_connection view _ _ _ (DUTLoadResultRouteBindings.member_pending _ Member)(DUTLoadResultRouteBindings.wire_type choices phase previous inputs states view _ _ Ty)). Qed.
Ltac alias_proof:=apply alias;[member|unfold DUTLoadResultRouteBindings.wires;cbn[List.In];tauto].
Theorem raw_backend:Store.acc 80159%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num store).
Proof.
 have A:Store.acc 8346%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num store) by alias_proof.
 have D:Store.acc 76060%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8346%num store) by alias_proof.
 have I:Store.acc 80159%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 76060%num store) by alias_proof.
 by rewrite I D A !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma mux64 sink condition left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T condition)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))DUTLoadResultRouteBindings.statements ->
 TE.vtyp left(ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(if is_zero(Store.acc condition store)then Store.acc right store else Store.acc left store).
Proof.
 move=>Member Left Right.
 have N:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T condition)(@Eref VarOrder.T left)(@Eref VarOrder.T right)store(ActualFlatEdgeView.view_types view)Left Right)in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma full_word:Store.acc 80517%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num store).
Proof.
 have N:=ActualFlatEdgeView.view_nodes view 80517%num (@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 80159%num))ltac:(apply DUTLoadResultRouteBindings.member_pending;member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 change(Store.acc 80517%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 80159%num store)))in Value.
 have Extract word:extract 63 0 word=low 64 word.
 { symmetry. exact(@low_as_extract 64 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Value;last reflexivity.
 by rewrite Value raw_backend -NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem actual_result_cases:Store.acc 76392%num store=selected_data store.
Proof.
 have Inner:=mux64 80471%num 80519%num 80518%num 80517%num ltac:(member)ltac:(typ)ltac:(typ).
 have Outer:=mux64 80209%num 80213%num 80150%num 80212%num ltac:(member)ltac:(typ)ltac:(typ).
 have N:=ActualFlatEdgeView.view_nodes view 80197%num (@Emux VarOrder.T(@Eref VarOrder.T 80211%num)(@Eref VarOrder.T 80210%num)(@Eref VarOrder.T 80209%num))ltac:(apply DUTLoadResultRouteBindings.member_pending;member).
 have[_ Result]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have Left:TE.vtyp 80210%num(ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.node_type;cbn[DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have Right:TE.vtyp 80209%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Result. cbn[LoFirrtl.type_of_fexpr]in Result.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Result.
 change(Store.acc 80197%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 80211%num store)then zext 63(Store.acc 80210%num store)else zext 0(Store.acc 80209%num store)))in Result.
 rewrite zext0 in Result.
 have I:Store.acc 80212%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 80471%num store) by alias_proof.
 have O:Store.acc 76392%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 80197%num store) by alias_proof.
 rewrite O Result. unfold selected_data.
 case:(is_zero(Store.acc 80211%num store));rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;last reflexivity.
 rewrite Outer. case:(is_zero(Store.acc 80213%num store));rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;last reflexivity.
 rewrite I Inner. case:(is_zero(Store.acc 80519%num store));rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;last reflexivity.
 by rewrite full_word !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Print Assumptions actual_result_cases.
End DUTLoadResultRoute.
