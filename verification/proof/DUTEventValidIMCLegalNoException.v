From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTEventValidBindings DUTTrapRedirect DUTTrapRedirectBindings EffectiveWriteIntent IMCLegalNoExceptionExecutionDomain IMCLegalNoExceptionTrapClear IMIntrNOObservation RFInitializationBase LoadSynchronizedReceiptExecution ParameterizedRFTransitionCone.
Module DUTEventValidIMCLegalNoException.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTEventValidBindings.DUTEventValidBindings.pending;cbn[DUTEventValidBindings.DUTEventValidBindings.statements List.In];tauto.
Ltac trap_member:=apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Theorem source_is_trap{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 41926%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc 41926%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have EX:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(trap_member).
 have TX:=proj1 EX. change(TE.vtyp 42038%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in TX.
 have EI:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42657%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(trap_member).
 have TI:=proj1 EI. change(TE.vtyp 42657%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in TI.
 have TV:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier List.In];tauto).
 have[x X]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(trap_member)TX.
 have[i I]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 42657%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(trap_member)TI.
 have[v Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41496%num 41495%num ltac:(member)TV.
 have N59:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42659%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 42657%num)(@Eref VarOrder.T 41496%num))ltac:(member).
 have T59:=proj1 N59. cbn[LoFirrtl.type_of_fexpr]in T59. rewrite TI TV in T59.
 have V59:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 42659%num 42657%num 41496%num i v ltac:(member)TI TV I Valid.
 have N58:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42658%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 41496%num))ltac:(member).
 have T58:=proj1 N58. cbn[LoFirrtl.type_of_fexpr]in T58. rewrite TX TV in T58.
 have V58:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 42658%num 42038%num 41496%num x v ltac:(member)TX TV X Valid.
 have VSource:=DUTTrapRedirect.DUTTrapRedirect.bor_value view 41926%num 42659%num 42658%num(i&&v)(x&&v)ltac:(member)T59 T58 V59 V58.
 have NS:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41926%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42659%num)(@Eref VarOrder.T 42658%num))ltac:(member).
 have TS:=proj1 NS. cbn[LoFirrtl.type_of_fexpr]in TS. rewrite T59 T58 in TS.
 have VO:=DUTTrapRedirect.DUTTrapRedirect.bor_value view 43246%num 42038%num 42657%num x i ltac:(trap_member)TX TI X I.
 have NO:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43246%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 42657%num))ltac:(trap_member).
 have TO:=proj1 NO. cbn[LoFirrtl.type_of_fexpr]in TO. rewrite TX TI in TO.
 have VTrap:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 42680%num 43246%num 41496%num(x||i)v ltac:(trap_member)TO TV VO Valid.
 split;first exact TS. rewrite VSource VTrap. destruct x,i,v;reflexivity.
Qed.
Lemma next_value{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)delay:
 Store.acc(DUTEventValidBindings.DUTEventValidBindings.reg delay)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(DUTEventValidBindings.DUTEventValidBindings.source delay)(ActualRegisterLane.ActualRegisterLane.lane_store view))else[::false].
Proof.
 have SourceType:TE.vtyp(DUTEventValidBindings.DUTEventValidBindings.source delay)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { destruct delay;first exact(DUTEventValidBindings.DUTEventValidBindings.field_type view 41924%num(Fuint 1)ltac:(cbn[DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto)). exact(proj1(source_is_trap view)). }
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(DUTEventValidBindings.DUTEventValidBindings.reg delay)1 41545%num(DUTEventValidBindings.DUTEventValidBindings.decl_prefix delay)(DUTEventValidBindings.DUTEventValidBindings.decl_suffix delay)(DUTEventValidBindings.DUTEventValidBindings.drive_prefix delay)(DUTEventValidBindings.DUTEventValidBindings.drive_suffix delay)(DUTEventValidBindings.DUTEventValidBindings.driver delay)(DUTEventValidBindings.DUTEventValidBindings.decl_split delay)(DUTEventValidBindings.DUTEventValidBindings.drive_split delay)(DUTEventValidBindings.DUTEventValidBindings.is_reg delay)(DUTEventValidBindings.DUTEventValidBindings.decl_before delay)(DUTEventValidBindings.DUTEventValidBindings.decl_after delay)(DUTEventValidBindings.DUTEventValidBindings.drive_after delay).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(DUTEventValidBindings.DUTEventValidBindings.driver delay)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(DUTEventValidBindings.DUTEventValidBindings.reg delay))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct delay;reflexivity))in Value.
 have Word:=Some_inj Value. rewrite Next -Word /DUTEventValidBindings.DUTEventValidBindings.driver ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux.
 cbn[LoFirrtl.type_of_fexpr]. rewrite SourceType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?zext0.
 case:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Lemma first_zero choices reset_inputs initial phase inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)delay:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc(DUTEventValidBindings.DUTEventValidBindings.reg delay)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Init.
 have[root[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(DUTEventValidBindings.DUTEventValidBindings.reg delay)1 41545%num(DUTEventValidBindings.DUTEventValidBindings.decl_prefix delay)(DUTEventValidBindings.DUTEventValidBindings.decl_suffix delay)Logic.eq_refl(DUTEventValidBindings.DUTEventValidBindings.decl_split delay)(DUTEventValidBindings.DUTEventValidBindings.decl_after delay)(DUTEventValidBindings.DUTEventValidBindings.pending_frame delay)Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(DUTEventValidBindings.DUTEventValidBindings.reg delay)1 41545%num(DUTEventValidBindings.DUTEventValidBindings.decl_prefix delay)(DUTEventValidBindings.DUTEventValidBindings.decl_suffix delay)root Root(DUTEventValidBindings.DUTEventValidBindings.decl_split delay)(DUTEventValidBindings.DUTEventValidBindings.decl_after delay)(DUTEventValidBindings.DUTEventValidBindings.pending_frame delay).
 by rewrite Carry Next.
Qed.
Theorem report_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall delay,Store.acc(DUTEventValidBindings.DUTEventValidBindings.reg delay)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>delay. exact(first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view delay Init).
 - have Clear:=IMCLegalNoExceptionTrapClear.IMCLegalNoExceptionTrapClear.actual_trap_clear choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in IH,Clear|-*.
   move=>delay.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(DUTEventValidBindings.DUTEventValidBindings.reg delay)1 41545%num(DUTEventValidBindings.DUTEventValidBindings.decl_prefix delay)(DUTEventValidBindings.DUTEventValidBindings.decl_suffix delay)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(DUTEventValidBindings.DUTEventValidBindings.decl_split delay)(DUTEventValidBindings.DUTEventValidBindings.decl_after delay)(DUTEventValidBindings.DUTEventValidBindings.pending_frame delay).
   rewrite Carry(next_value v0 delay). case Reset:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last reflexivity.
   apply(IMIntrNOObservation.IMIntrNOObservation.fit_zero 1).
   destruct delay.
   + change(is_zero(Store.acc 41924%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true). by rewrite(IH false).
   + change(is_zero(Store.acc 41926%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true). rewrite(proj2(source_is_trap v0)). exact(Clear Reset).
Qed.
End DUTEventValidIMCLegalNoException.
