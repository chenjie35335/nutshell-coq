From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import LoRootInstances.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates.
From NutProof Require IMIntrNOReportBindings ParameterizedRFTransitionCone MscratchWriteOwnerZero DUTLSUMisalignmentStable UIntNodeEquality LoRootInstances GPRPhaseOriginalBindings MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues RFInitializationBase.
Module IMIntrNOObservation.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.pending;cbn[NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.statements List.In];tauto.
Lemma fit_zero width word:is_zero word=true ->firrtl.LoCircuit.LoCircuit.fit(Fuint width)word=zeros width.
Proof.
 move=>Zero. have Z:=NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint width)word Zero.
 have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint width)word)=width by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Result:=is_zero_zeros Z. by rewrite Width in Result.
Qed.
Section Generic.
Context(choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices)(phase:firrtl.LoFormalExpr.LoFormalExpr.formal_phase)(te:TE.env)(store:Store.t).
Lemma ref_zero sink source:
 is_zero(Store.acc source store)=true ->firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]te store sink(@Eref VarOrder.T source) ->is_zero(Store.acc sink store)=true.
Proof. move=>Zero Node. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl. rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero). Qed.
Lemma connection_zero sink source:
 is_zero(Store.acc source store)=true ->X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::]te store sink(@Eref VarOrder.T source) ->is_zero(Store.acc sink store)=true.
Proof. move=>Zero[word[Value Saved]]. change(Some(Store.acc source store)=Some word)in Value. injection Value as Same. rewrite Saved -Same. exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero). Qed.
Lemma connection_size sink source width:
 TE.vtyp sink te=Fuint width ->X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::]te store sink(@Eref VarOrder.T source) ->size(Store.acc sink store)=width.
Proof. move=>Typ[word[Value Saved]]. rewrite Saved Typ NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Theorem predicate_from_report:
 (forall sink body,List.In(@Snode VarOrder.T sink body)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)->firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]te store sink body) ->
 (forall sink body,List.In(@Sfcnct VarOrder.T sink body)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)->X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::]te store sink body) ->
 TE.vtyp 41922%num te=Fuint 4 ->TE.vtyp 8460%num te=Fuint 64 ->TE.vtyp 8915%num te=Fuint 64 ->
 Store.acc 41922%num store=zeros 4 ->Store.acc 8634%num store=[::true].
Proof.
 move=>Nodes Connections RegisterType DUTType RefType RegisterZero.
 have Node:=Nodes 42035%num(@Eprim_unop VarOrder.T(Upad 64)(@Eref VarOrder.T 41922%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite RegisterType RegisterZero in Value.
 have Z42035:is_zero(Store.acc 42035%num store)=true by rewrite Value;vm_compute;reflexivity.
 have Z41664:=connection_zero 41664%num 42035%num Z42035(Connections 41664%num(@Eref VarOrder.T 42035%num)ltac:(member)).
 have Z8216:=connection_zero 8216%num 41664%num Z41664(Connections 8216%num(@Eref VarOrder.T 41664%num)ltac:(member)).
 have Z7767:=ref_zero 7767%num 8216%num Z8216(Nodes 7767%num(@Eref VarOrder.T 8216%num)ltac:(member)).
 have Z7768:=connection_zero 7768%num 7767%num Z7767(Connections 7768%num(@Eref VarOrder.T 7767%num)ltac:(member)).
 have Z8459:=ref_zero 8459%num 7768%num Z7768(Nodes 8459%num(@Eref VarOrder.T 7768%num)ltac:(member)).
 have Z8460:=connection_zero 8460%num 8459%num Z8459(Connections 8460%num(@Eref VarOrder.T 8459%num)ltac:(member)).
 have DUTWidth:=connection_size 8460%num 8459%num 64 DUTType(Connections 8460%num(@Eref VarOrder.T 8459%num)ltac:(member)).
 have DUTZero:=is_zero_zeros Z8460. rewrite DUTWidth in DUTZero.
 have[_ Constant]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 14510%num _ (Nodes 14510%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
 have Z14510:is_zero(Store.acc 14510%num store)=true.
 { rewrite Constant NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal. exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ (zeros_is_zero 64)). }
 have Z10167:=ref_zero 10167%num 14510%num Z14510(Nodes 10167%num(@Eref VarOrder.T 14510%num)ltac:(member)).
 have Z9919:=connection_zero 9919%num 10167%num Z10167(Connections 9919%num(@Eref VarOrder.T 10167%num)ltac:(member)).
 have Z8915:=connection_zero 8915%num 9919%num Z9919(Connections 8915%num(@Eref VarOrder.T 9919%num)ltac:(member)).
 have RefWidth:=connection_size 8915%num 9919%num 64 RefType(Connections 8915%num(@Eref VarOrder.T 9919%num)ltac:(member)).
 have RefZero:=is_zero_zeros Z8915. rewrite RefWidth in RefZero.
 apply(UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]te store 8634%num 8460%num 8915%num 64 DUTType RefType).
 - by rewrite DUTZero RefZero.
 - exact(Nodes 8634%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 8460%num)(@Eref VarOrder.T 8915%num))ltac:(member)).
Qed.
End Generic.
Theorem original_at_view {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4 ->lo_assert_backend_wbu_checker_assert_88_9 choices phase states.
Proof.
 move=>Zero.
 have Predicate:=predicate_from_report choices phase(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view)
 (NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.field_type view 41922%num(Fuint 4)ltac:(cbn[NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.fields List.In];tauto))
 (NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.field_type view 8460%num(Fuint 64)ltac:(cbn[NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.fields List.In];tauto))
 (NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.field_type view 8915%num(Fuint 64)ltac:(cbn[NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.fields List.In];tauto))Zero.
 change(LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num 9 choices phase lo_assert_9_enable lo_assert_9_predicate states).
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 9 choices phase lo_assert_9_enable lo_assert_9_predicate states x0_top_lookup x0_instance_free)).
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>_. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type 8634%num NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.canonical_predicate).
 - change(Some(Store.acc 8634%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite Predicate.
Qed.
Lemma initial_field_type {choices inputs states}(view:NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.initial_view choices inputs states)id typ:
 List.In(id,typ)NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.fields ->TE.vtyp id(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=typ.
Proof.
 move=>Member. have Initial:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.initial_types Member.
 move/eqP:Initial=>Initial. have Frame:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.type_frames Member.
 apply(MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.wire_type view id typ).
 - rewrite type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct. exact Initial.
 - unfold firrtl.LoCircuit.LoCircuit.pending. exact(@X0TypeEnvironment.X0TypeEnvironment.all_filter_preserve firrtl.LoCircuit.LoCircuit.stmt (X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) _ lo_module_0_stmts Frame).
Qed.
Theorem original_initial choices inputs states:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->lo_assert_backend_wbu_checker_assert_88_9 choices firrtl.LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=>Init. have[view _]:=NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Init.
 have[state[Root[Zero Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 41922%num 4 41545%num(NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.decl_prefix true)(NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.decl_suffix true)Logic.eq_refl(NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.decl_split true)(NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.decl_after true)(NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.pending_frame true)Init.
 have Same:state=NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view by rewrite(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root;inversion Root;reflexivity.
 subst state.
 have Predicate:=predicate_from_report choices firrtl.LoFormalExpr.LoFormalExpr.Initial(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view))(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view)(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view)
 (initial_field_type view 41922%num(Fuint 4)ltac:(cbn[NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.fields List.In];tauto))
 (initial_field_type view 8460%num(Fuint 64)ltac:(cbn[NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.fields List.In];tauto))
 (initial_field_type view 8915%num(Fuint 64)ltac:(cbn[NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.fields List.In];tauto))Zero.
 change(LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num 9 choices firrtl.LoFormalExpr.LoFormalExpr.Initial lo_assert_9_enable lo_assert_9_predicate states).
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 9 choices firrtl.LoFormalExpr.LoFormalExpr.Initial lo_assert_9_enable lo_assert_9_predicate states x0_top_lookup x0_instance_free)).
 rewrite(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view). move=>_. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type 8634%num NutProof.IMIntrNOReportBindings.IMIntrNOReportBindings.canonical_predicate).
 - change(Some(Store.acc 8634%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)))=Some[::true]). by rewrite Predicate.
Qed.
End IMIntrNOObservation.
Print Assumptions IMIntrNOObservation.original_at_view.
Print Assumptions IMIntrNOObservation.original_initial.
