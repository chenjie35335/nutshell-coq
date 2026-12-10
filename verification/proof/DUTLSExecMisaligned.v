From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSExecIncompleteBindings ParameterizedRFTransitionCone BooleanNodeZero DUTLSURequestOwnerBindings DUTLSURequestOwnerTypes DUTMemoryRequestRouting DUTMemoryReportRequestOwner.
Module DUTLSExecMisaligned.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.member_pending;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wire_type;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wires List.In];tauto.
Lemma fit_or_true word : LoCircuit.LoCircuit.fit(Fuint 1)(orB [::true]word)=[::true].
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word as[|b rest];first reflexivity.
 by rewrite orB_cons low_cons low0.
Qed.
Lemma fit_or_true_right word : LoCircuit.LoCircuit.fit(Fuint 1)(orB word[::true])=[::true].
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word as[|b rest];first reflexivity.
 by rewrite orB_cons orbT low_cons low0.
Qed.
Lemma or_one choices phase path te store sink lhs rhs :
 TE.vtyp lhs te=Fuint 1 ->TE.vtyp rhs te=Fuint 1 ->
 (Store.acc lhs store=[::true] \/Store.acc rhs store=[::true]) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=[::true].
Proof.
 move=> LeftType RightType One Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.ebinop_op]in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 destruct One as[Left|Right].
 - rewrite Left fit_or_true in Value. exact Value.
 - rewrite Right fit_or_true_right in Value. exact Value.
Qed.
Theorem misalignment_completes {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 (Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Misaligned.
 have T45243:TE.vtyp 45243%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 by typ.
 have T44943:TE.vtyp 44943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44972:TE.vtyp 44972%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44971:TE.vtyp 44971%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44975:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44946:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have N45249:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45249%num ((@Eref VarOrder.T (44943%num))) ltac:(member).
 have T45249:=proj1 N45249. cbn[LoFirrtl.type_of_fexpr] in T45249.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 in T45249.
 have N45426:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45426%num ((@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))) ltac:(member).
 have T45426:=proj1 N45426. cbn[LoFirrtl.type_of_fexpr] in T45426.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 in T45426.
 have N45425:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45425%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45249%num)) (@Eref VarOrder.T (45426%num)))) ltac:(member).
 have T45425:=proj1 N45425. cbn[LoFirrtl.type_of_fexpr] in T45425.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 in T45425.
 have N45424:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45424%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45425%num)) (@Eref VarOrder.T (44972%num)))) ltac:(member).
 have T45424:=proj1 N45424. cbn[LoFirrtl.type_of_fexpr] in T45424.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 in T45424.
 have N45419:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45419%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45424%num)) (@Eref VarOrder.T (44971%num)))) ltac:(member).
 have T45419:=proj1 N45419. cbn[LoFirrtl.type_of_fexpr] in T45419.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 in T45419.
 have N45421:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45421%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))) ltac:(member).
 have T45421:=proj1 N45421. cbn[LoFirrtl.type_of_fexpr] in T45421.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 in T45421.
 have N45422:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45422%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]))) ltac:(member).
 have T45422:=proj1 N45422. cbn[LoFirrtl.type_of_fexpr] in T45422.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 in T45422.
 have N45423:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45423%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44975%num)) (@Eref VarOrder.T (44946%num)))) ltac:(member).
 have T45423:=proj1 N45423. cbn[LoFirrtl.type_of_fexpr] in T45423.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 in T45423.
 have N45420:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45420%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45423%num)) (@Eref VarOrder.T (45422%num)))) ltac:(member).
 have T45420:=proj1 N45420. cbn[LoFirrtl.type_of_fexpr] in T45420.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 in T45420.
 have N45418:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45418%num ((@Emux VarOrder.T (@Eref VarOrder.T (45304%num)) (@Eref VarOrder.T (45421%num)) (@Eref VarOrder.T (45420%num)))) ltac:(member).
 have T45418:=proj1 N45418. cbn[LoFirrtl.type_of_fexpr] in T45418.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 in T45418.
 have N45257:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45257%num ((@Emux VarOrder.T (@Eref VarOrder.T (45419%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45418%num)))) ltac:(member).
 have T45257:=proj1 N45257. cbn[LoFirrtl.type_of_fexpr] in T45257.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 in T45257.

 have High:Store.acc 45419%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct Misaligned as[Read|Write].
   - have First:=or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45424%num 45425%num 44972%num T45425 T44972(or_intror Read)N45424.
     exact(or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45419%num 45424%num 44971%num T45424 T44971(or_introl First)N45419).
   - exact(or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45419%num 45424%num 44971%num T45424 T44971(or_intror Write)N45419). }
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N45257 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T45418 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal High in Value. exact Value.
Qed.
Lemma eq_false_of_true choices phase path te store sink source :
 TE.vtyp source te=Fuint 1 ->Store.acc source store=[::true] ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint 1)[::false])) ->
 Store.acc sink store=[::false].
Proof.
 move=> SourceType Source Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite SourceType Source in Value. exact Value.
Qed.
Theorem misalignment_disables_request {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 (Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Misaligned.
 have T44972:TE.vtyp 44972%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto. }
 have T44971:TE.vtyp 44971%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto. }
 have T45430:TE.vtyp 45430%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have T45429:TE.vtyp 45429%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have T45428:TE.vtyp 45428%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have T45427:TE.vtyp 45427%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto. }
 have N45429:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45429%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44972%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
 have N45428:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45428%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45430%num)(@Eref VarOrder.T 45429%num))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
 have N45427:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45427%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44971%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
 have N45255:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45255%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45428%num)(@Eref VarOrder.T 45427%num))ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto).
 have Zero:Store.acc 45255%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct Misaligned as[Read|Write].
   - have First:=eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45429%num 44972%num T44972 Read N45429.
     have Second:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45428%num 45430%num 45429%num T45430 T45429(or_intror First)N45428.
     exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45255%num 45428%num 45427%num T45428 T45427(or_introl Second)N45255).
   - have First:=eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45427%num 44971%num T44971 Write N45427.
     exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45255%num 45428%num 45427%num T45428 T45427(or_intror First)N45255). }
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source view)Zero. reflexivity.
Qed.
Theorem misalignment_no_new_report_capture {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 (Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 (negb(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ||negb(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=false.
Proof.
 move=> Misaligned. have Disabled:=misalignment_disables_request view Misaligned.
 case Active:(negb(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ||negb(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))));last reflexivity.
 have Request:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request view Active.
 rewrite Disabled in Request. discriminate Request.
Qed.
Print Assumptions misalignment_completes.
Print Assumptions misalignment_disables_request.
Print Assumptions misalignment_no_new_report_capture.
End DUTLSExecMisaligned.
