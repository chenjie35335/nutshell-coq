From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts FastLoSegments NutCoreSegmentCertificates.
From NutProof Require IMEventCanonicalORType DUTEventValidBindings ReferenceEventBindings ReferenceEventLocalEffects IMIntrNOObservation ParameterizedRFTransitionCone MscratchWriteOwnerZero UIntBitwiseZero UIntForwardingFacts GPRPhaseOriginalBindings ActualReferenceReset ActualReferenceResetBindings MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues RFInitializationBase.
Module IMEventEnableObservation.












Inductive row:=Instruction6|PC7|Cause8|Valid10.
Definition number k:=match k with Instruction6=>6|PC7=>7|Cause8=>8|Valid10=>10 end.
Definition guard k:VarOrder.T:=match k with Instruction6=>8628%num|PC7=>8631%num|Cause8=>8633%num|Valid10=>8637%num end.
Definition cast_reset k:VarOrder.T:=match k with Instruction6=>8905%num|PC7=>8908%num|Cause8=>8911%num|Valid10=>8917%num end.
Definition predicate k:VarOrder.T:=match k with Instruction6=>8627%num|PC7=>8630%num|Cause8=>8632%num|Valid10=>8636%num end.
Definition enable k:=match k with Instruction6=>lo_assert_6_enable|PC7=>lo_assert_7_enable|Cause8=>lo_assert_8_enable|Valid10=>lo_assert_10_enable end.
Definition original k choices phase states:Prop:=match k with
 |Instruction6=>lo_assert_backend_wbu_checker_assert_91_6 choices phase states
 |PC7=>lo_assert_backend_wbu_checker_assert_90_7 choices phase states
 |Cause8=>lo_assert_backend_wbu_checker_assert_89_8 choices phase states
 |Valid10=>lo_assert_backend_wbu_checker_assert_87_10 choices phase states end.
Lemma enable_shape k:enable k=@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 8629%num))(@Eref VarOrder.T(guard k)))(@Econst VarOrder.T(Fuint 1)[::true]).
Proof. destruct k;reflexivity. Qed.
Lemma original_shape k choices phase states:original k choices phase states=
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states.
Proof. destruct k;reflexivity. Qed.
Lemma canonical_guard k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(guard k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Definition positions := [::55654;55656;55657;55664;55665;55668;55669;55672;55673].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55654;lo_module_0_stmt_55656;lo_module_0_stmt_55657;lo_module_0_stmt_55664;lo_module_0_stmt_55665;lo_module_0_stmt_55668;lo_module_0_stmt_55669;lo_module_0_stmt_55672;lo_module_0_stmt_55673].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter Member).
Qed.
Print Assumptions pending.
Local Opaque lo_module_0_stmts lo_module_0_ports LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoVerification.LoVerification.complete_types.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Ltac dut_member:=apply DUTEventValidBindings.DUTEventValidBindings.pending;cbn[DUTEventValidBindings.DUTEventValidBindings.statements List.In];tauto.
Ltac ref_member:=apply ReferenceEventBindings.ReferenceEventBindings.pending;cbn[ReferenceEventBindings.ReferenceEventBindings.statements List.In];tauto.
Section Generic.
Context(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(phase:LoFormalExpr.LoFormalExpr.formal_phase)(te:TE.env)(store:Store.t).
Context(Nodes:forall sink body,List.In(@Snode VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]te store sink body).
Context(Connections:forall sink body,List.In(@Sfcnct VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::]te store sink body).
Theorem dut_valid_zero:
 Store.acc 41925%num store=[::false] ->is_zero(Store.acc 8462%num store)=true.
Proof.
 move=>Register.
 have Z41925:is_zero(Store.acc 41925%num store)=true by rewrite Register.
 have Z42036:=IMIntrNOObservation.IMIntrNOObservation.ref_zero choices phase te store 42036%num 41925%num Z41925 (Nodes 42036%num(@Eref VarOrder.T 41925%num)ltac:(dut_member)).
 have Z41665:=IMIntrNOObservation.IMIntrNOObservation.connection_zero choices phase te store 41665%num 42036%num Z42036 (Connections 41665%num(@Eref VarOrder.T 42036%num)ltac:(dut_member)).
 have Z8217:=IMIntrNOObservation.IMIntrNOObservation.connection_zero choices phase te store 8217%num 41665%num Z41665 (Connections 8217%num(@Eref VarOrder.T 41665%num)ltac:(dut_member)).
 have Z7769:=IMIntrNOObservation.IMIntrNOObservation.ref_zero choices phase te store 7769%num 8217%num Z8217 (Nodes 7769%num(@Eref VarOrder.T 8217%num)ltac:(dut_member)).
 have Z7770:=IMIntrNOObservation.IMIntrNOObservation.connection_zero choices phase te store 7770%num 7769%num Z7769 (Connections 7770%num(@Eref VarOrder.T 7769%num)ltac:(dut_member)).
 have Z8461:=IMIntrNOObservation.IMIntrNOObservation.ref_zero choices phase te store 8461%num 7770%num Z7770 (Nodes 8461%num(@Eref VarOrder.T 7770%num)ltac:(dut_member)).
 have Z8462:=IMIntrNOObservation.IMIntrNOObservation.connection_zero choices phase te store 8462%num 8461%num Z8461 (Connections 8462%num(@Eref VarOrder.T 8461%num)ltac:(dut_member)).
 exact Z8462.
Qed.
Theorem reference_invalid_zero:
 Store.acc 9772%num store=[::false] ->is_zero(Store.acc 8918%num store)=true.
Proof.
 move=>Invalid.
 have[TC Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 14620%num _ (Nodes 14620%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(ref_member))Logic.eq_refl.
 change(TE.vtyp 14620%num te=Fuint 1)in TC.
 change(Store.acc 14620%num store=[::false])in Constant.
 have[_ Root]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 14511%num _
 (Nodes 14511%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14621%num)(@Eref VarOrder.T 14620%num))ltac:(ref_member))Logic.eq_refl.
 have Z14511:is_zero(Store.acc 14511%num store)=true.
 { rewrite Root. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Invalid.
   cbn[LoFirrtl.type_of_fexpr]. rewrite TC Constant.
   destruct(TE.vtyp 14621%num te);try reflexivity. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext. reflexivity. }
 have Z10168:=IMIntrNOObservation.IMIntrNOObservation.ref_zero choices phase te store 10168%num 14511%num Z14511(Nodes 10168%num(@Eref VarOrder.T 14511%num)ltac:(ref_member)).
 have Z9920:=IMIntrNOObservation.IMIntrNOObservation.connection_zero choices phase te store 9920%num 10168%num Z10168(Connections 9920%num(@Eref VarOrder.T 10168%num)ltac:(ref_member)).
 exact(IMIntrNOObservation.IMIntrNOObservation.connection_zero choices phase te store 8918%num 9920%num Z9920(Connections 8918%num(@Eref VarOrder.T 9920%num)ltac:(ref_member))).
Qed.
Theorem valid_or_zero:
 TE.vtyp 8462%num te=Fuint 1 ->TE.vtyp 8918%num te=Fuint 1 ->
 is_zero(Store.acc 8462%num store)=true ->is_zero(Store.acc 8918%num store)=true ->
 Store.acc 8629%num store=[::false].
Proof.
 move=>TD TR ZD ZR.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 8629%num _
 (Nodes 8629%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 8462%num)(@Eref VarOrder.T 8918%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TD TR in Value.
 rewrite Value. apply(IMIntrNOObservation.IMIntrNOObservation.fit_zero 1).
 cbn[LoFirrtl.ebinop_op]. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0.
 by rewrite UIntBitwiseZero.UIntBitwiseZero.or_zero_test ZD ZR.
Qed.
End Generic.
(* A generic small environment leaf, instantiated below only after both
   actual canonical UInt1 types have been proved. Mixed-type Band is not
   treated as a bitwise conjunction: its exported evaluator returns left. *)
Lemma enable_value_zero k te store:
 TE.vtyp 8629%num te=Fuint 1 ->TE.vtyp(guard k)te=Fuint 1 ->
 (Store.acc 8629%num store=[::false] \/Store.acc(guard k)store=[::false]) ->
 is_zero(LoCircuit.LoCircuit.value(enable k)store te)=true.
Proof.
 move=>ORType GuardType Zero.
 rewrite enable_shape !value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn[LoFirrtl.type_of_fexpr]. rewrite ORType GuardType.
 cbn[LoFirrtl.ebinop_op Nat.max Nat.sub]. rewrite ?maxnn ?subnn ?zext0.
 apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_left.
 destruct Zero as[OR|Guard].
 - apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_left. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. by rewrite OR.
 - apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. by rewrite Guard.
Qed.
Theorem disabled choices phase state k:
 (Store.acc 8629%num(LoCircuit.LoCircuit.current_values state)=[::false] \/Store.acc(guard k)(LoCircuit.LoCircuit.current_values state)=[::false]) ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)state ->False.
Proof.
 move=>Zero[_ Value].
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(enable k)(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(enable k)choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types ltac:(destruct k;reflexivity))in Value.
 have Z:=enable_value_zero k X0TypeEnvironment.X0TypeEnvironment.canonical_types(LoCircuit.LoCircuit.current_values state)IMEventCanonicalORType.IMEventCanonicalORType.canonical_or
 (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(canonical_guard k))Zero.
 have Word:=Some_inj Value. rewrite Word in Z. discriminate Z.
Qed.
Theorem enabled_reference_reset_clear{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Enabled.
 have TSource:=ActualReferenceReset.ActualReferenceReset.type_8604 view.
 have TReset:=ActualReferenceReset.ActualReferenceReset.type_8902 view.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)TReset.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(cast_reset k)(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))ltac:(apply pending;destruct k;cbn[cast_reset statements List.In];tauto).
 have[CastType CastValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite TSource in CastType,CastValue.
 change(TE.vtyp(cast_reset k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in CastType.
 change(Store.acc(cast_reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have Same:Store.acc(cast_reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite CastValue Alias.
 have Width:size(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 destruct(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit[|other rest]]eqn:Word;cbn[size]in Width;try discriminate.
 destruct bit;last reflexivity.
 have Compare:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(guard k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(cast_reset k))(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply pending;destruct k;cbn[guard cast_reset statements List.In];tauto).
 have[_ CompareValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Compare Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in CompareValue. cbn[LoFirrtl.type_of_fexpr]in CompareValue. rewrite CastType Same ?Word in CompareValue.
 have GuardZero:Store.acc(guard k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact CompareValue.
 exfalso. exact(disabled choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)k(or_intror GuardZero)Enabled).
Qed.
Theorem original_if_reset_clear{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc 41925%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 8918%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 original k choices phase states.
Proof.
 move=>DUT Ref. rewrite original_shape.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>Enabled.
 have Reset:=enabled_reference_reset_clear view k Enabled.
 have DUTZero:=dut_valid_zero choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view)(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view)DUT.
 have OR:=valid_or_zero choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view)
 (DUTEventValidBindings.DUTEventValidBindings.field_type view 8462%num(Fuint 1)ltac:(cbn[DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto))
 (DUTEventValidBindings.DUTEventValidBindings.field_type view 8918%num(Fuint 1)ltac:(cbn[DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto))DUTZero(Ref Reset).
 exfalso. exact(disabled choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)k(or_introl OR)Enabled).
Qed.
Lemma initial_field_type{choices inputs states}(view:MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.initial_view choices inputs states)id typ:
 List.In(id,typ)DUTEventValidBindings.DUTEventValidBindings.fields ->TE.vtyp id(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=typ.
Proof.
 move=>Member. have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTEventValidBindings.DUTEventValidBindings.initial_types Member.
 move/eqP:Initial=>Initial. have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTEventValidBindings.DUTEventValidBindings.type_frames Member.
 apply(MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.wire_type view id typ).
 - rewrite type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct. exact Initial.
 - unfold LoCircuit.LoCircuit.pending. exact(@X0TypeEnvironment.X0TypeEnvironment.all_filter_preserve LoCircuit.LoCircuit.stmt(X0ConnectionEquations.X0ConnectionEquations.type_node_outside id)_ lo_module_0_stmts Frame).
Qed.
Theorem original_initial choices inputs states k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->original k choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=>Init. have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Init.
 have[state[Root[Zero Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 41925%num 1 41545%num(DUTEventValidBindings.DUTEventValidBindings.decl_prefix true)(DUTEventValidBindings.DUTEventValidBindings.decl_suffix true)Logic.eq_refl(DUTEventValidBindings.DUTEventValidBindings.decl_split true)(DUTEventValidBindings.DUTEventValidBindings.decl_after true)(DUTEventValidBindings.DUTEventValidBindings.pending_frame true)Init.
 have Same:state=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view by rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root;inversion Root;reflexivity. subst state.
 have DUTZero:=dut_valid_zero choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(LoCircuit.LoCircuit.current_values(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view))(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view)(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view)Zero.
 have Invalid:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.checker_zero view Init.
 have RefZero:=reference_invalid_zero choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(LoCircuit.LoCircuit.current_values(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view))(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view)(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view)Invalid.
 have OR:=valid_or_zero choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(LoCircuit.LoCircuit.current_values(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view))(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view)
 (initial_field_type view 8462%num(Fuint 1)ltac:(cbn[DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto))
 (initial_field_type view 8918%num(Fuint 1)ltac:(cbn[DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto))DUTZero RefZero.
 rewrite original_shape.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices LoFormalExpr.LoFormalExpr.Initial(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view). move=>Enabled. exfalso. exact(disabled choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)k(or_introl OR)Enabled).
Qed.
End IMEventEnableObservation.
Print Assumptions IMEventEnableObservation.original_if_reset_clear.
Print Assumptions IMEventEnableObservation.original_initial.
