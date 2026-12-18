From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutUpdated Require Import DUTFrontendPipelineFields DUTFrontendPipelineControl TLBExecution FrontendPCBindings.
Import FrontendPCBindings.FrontendPCBindings.
Module DUTFrontendPipelineBits.
Lemma width_one_bit (word:bits) : size word = 1 -> exists bit,word=[::bit].
Proof. destruct word as [|b [|c rest]]; cbn; move=> Width; try discriminate. exists b. reflexivity. Qed.
Ltac field_type := apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type; cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto.
Ltac pending := apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending; cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto.
Lemma reference_bit {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) (LoCircuit.LoCircuit.pending UpdatedNutCoreModel.lo_module_0_stmts) ->
 TE.vtyp sink (ActualFlatEdgeView.view_types view)=Fuint 1 -> exists bit,Store.acc sink (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Member Typ.
 have Value:=ActualRegisterLane.lane_reference_connection view sink source 1 Member Typ.
 apply width_one_bit. rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma node_bit {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending UpdatedNutCoreModel.lo_module_0_stmts) ->
 TE.vtyp sink (ActualFlatEdgeView.view_types view)=Fuint 1 -> exists bit,Store.acc sink (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Member Typ.
 have [NodeType [word [Value Sink]]]:=ActualFlatEdgeView.view_nodes view sink body Member.
 apply width_one_bit. rewrite Sink -NodeType Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem actual_frontier {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) old :
 Store.acc (81517%num) (ActualRegisterLane.lane_store view)=[::old] ->
 exists input_valid input_ready consume flush reset,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) (DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier old input_valid input_ready consume flush) /\
 Store.acc (1343%num) (ActualRegisterLane.lane_store view)=[::reset].
Proof.
 move=> Old.
 have [input_valid InputValid]:=reference_bit view (81429%num) (86751%num) ltac:(pending) ltac:(field_type).
 have [input_ready InputReady]:=reference_bit view (81692%num) (83957%num) ltac:(pending) ltac:(field_type).
 have [reset Reset]:=reference_bit view (1343%num) (2%num) ltac:(pending) ltac:(field_type).
 have [ConsumeType _]:=ActualFlatEdgeView.view_nodes view (82707%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (81607%num)) (@Eref VarOrder.T (81914%num))) ltac:(pending).
 have LeftType:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type view (81607%num) (Fuint 1) ltac:(cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have RightType:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type view (81914%num) (Fuint 1) ltac:(cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 cbn [LoFirrtl.type_of_fexpr] in ConsumeType. rewrite LeftType RightType in ConsumeType.
 have [consume Consume]:=node_bit view (82707%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (81607%num)) (@Eref VarOrder.T (81914%num))) ltac:(pending) ConsumeType.
 have [FlushType _]:=ActualFlatEdgeView.view_nodes view (82704%num)
 (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (81802%num))) ltac:(pending).
 change (TE.vtyp (82704%num) (ActualFlatEdgeView.view_types view)=Fuint 1) in FlushType.
 have [flush Flush]:=node_bit view (82704%num)
 (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (81802%num))) ltac:(pending) FlushType.
 exists input_valid,input_ready,consume,flush,reset. split; last exact Reset.
 unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier.
 apply List.Forall_cons; [split; [field_type|exact Old]|].
 apply List.Forall_cons; [split; [field_type|exact InputValid]|].
 apply List.Forall_cons; [split; [field_type|exact InputReady]|].
 apply List.Forall_cons; [split; [exact ConsumeType|exact Consume]|].
 apply List.Forall_cons; [split; [exact FlushType|exact Flush]|constructor].
Qed.
Print Assumptions actual_frontier.
End DUTFrontendPipelineBits.
