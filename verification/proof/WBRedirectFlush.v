From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts FastLoSegments NutCoreSegmentCertificates.
From NutProof Require PipelineEmptyWBNoFlushBindings BooleanNodeZero.
From NutProof Require EffectiveWriteIntent EXWBCheckerTokenStep.
Module WBRedirectFlush.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_pending; cbn[PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_statements List.In];tauto.
Theorem redirected_wb_flush {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 7915%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store view))] /\ Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store view))] /\ Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=> Redirect.
 have T7915:TE.vtyp 7915%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_7915.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_7915. }
 have T7921:TE.vtyp 7921%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_7921.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_7921. }
 have T8159:TE.vtyp 8159%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_8159.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_8159. }
 have T1323:TE.vtyp 1323%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_1323.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_1323. }
 have T1324:TE.vtyp 1324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_1324.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_1324. }
 have T46584:TE.vtyp 46584%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_46584.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_46584. }
 have T46599:TE.vtyp 46599%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_46599.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_46599. }
 have T1861:TE.vtyp 1861%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_1861.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_1861. }
 have T1072:TE.vtyp 1072%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_1072.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_1072. }
 have T7951:TE.vtyp 7951%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_7951.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_7951. }
 have N8609:LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) 8609%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 7915%num)(@Eref VarOrder.T 7921%num)) by apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view);member.
 have E8609:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num true (~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))ltac:(member)T7915 T7921 Redirect(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean view).
 have E8159:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8159%num 8609%num 1 ltac:(member) T8159.
 have E1323:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1323%num 8159%num 1 ltac:(member) T1323.
 have E1324:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1324%num 1323%num 1 ltac:(member) T1324.
 have E46584:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46584%num 1324%num 1 ltac:(member) T46584.
 have E46599:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46599%num 51585%num 4 ltac:(member) T46599.
 have E1861:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1861%num 46599%num 4 ltac:(member) T1861.
 have E1072:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1072%num 1071%num 2 ltac:(member) T1072.
 have E7951:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7951%num 7950%num 1 ltac:(member) T7951.
 have [_ [w51585 [Eval51585 E51585]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51585%num (@Emux VarOrder.T (@Eref VarOrder.T 46584%num)(@Econst VarOrder.T(Fuint 4)[::true;true;true;true])(@Econst VarOrder.T(Fuint 1)[::false])) ltac:(member).
 change (Some (if ~~ is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then [::true;true;true;true] else [::false;false;false;false])=Some w51585) in Eval51585.
 have Equal51585:=Some_inj Eval51585. subst w51585.
 change (Store.acc 51585%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 4)(if ~~ is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then [::true;true;true;true] else [::false;false;false;false])) in E51585.
 have [_ [w1071 [Eval1071 E1071]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1071%num (@Eprim_unop VarOrder.T(Uextr 3 2)(@Eref VarOrder.T 1861%num)) ltac:(member).
 change (Some (extract 3 2(Store.acc 1861%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w1071) in Eval1071.
 have Equal1071:=Some_inj Eval1071. subst w1071.
 change (Store.acc 1071%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(extract 3 2(Store.acc 1861%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E1071.
 have [_ [w7950 [Eval7950 E7950]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7950%num (@Eprim_unop VarOrder.T(Uextr 1 1)(@Eref VarOrder.T 1072%num)) ltac:(member).
 change (Some (extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w7950) in Eval7950.
 have Equal7950:=Some_inj Eval7950. subst w7950.
 change (Store.acc 7950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E7950.
 have [_ [w8381 [Eval8381 E8381]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8381%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 1072%num)) ltac:(member).
 change (Some (extract 0 0(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w8381) in Eval8381.
 have Equal8381:=Some_inj Eval8381. subst w8381.
 change (Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E8381.
 have [_ [w8320 [Eval8320 E8320]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8320%num (@Eprim_unop VarOrder.T(Uextr 1 1)(@Eref VarOrder.T 1072%num)) ltac:(member).
 change (Some (extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w8320) in Eval8320.
 have Equal8320:=Some_inj Eval8320. subst w8320.
 change (Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E8320.
 rewrite E7951 E7950 E8381 E8320 E1072 E1071 E1861 E46599 E51585 E46584 E1324 E1323 E8159 E8609.
 destruct(~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));repeat split;reflexivity.
Qed.
Print Assumptions redirected_wb_flush.
End WBRedirectFlush.
