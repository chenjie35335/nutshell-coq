From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTFrontendPipelineFields DUTFrontendPipelineControl ParameterizedRFTransitionCone.
Module DUTFrontendPipelineBits.
Lemma width_one_bit (word:bits) : size word = 1 -> exists bit,word=[::bit].
Proof. destruct word as [|b [|c rest]]; cbn; move=> Width; try discriminate. exists b. reflexivity. Qed.
Ltac field_type := apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type; cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto.
Ltac pending := apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending; cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto.
Lemma reference_bit {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TE.vtyp sink (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 -> exists bit,Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Member Typ.
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 1 Member Typ.
 apply width_one_bit. rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma node_bit {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TE.vtyp sink (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 -> exists bit,Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Member Typ.
 have [NodeType [word [Value Sink]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink body Member.
 apply width_one_bit. rewrite Sink -NodeType Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem actual_frontier {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) old :
 Store.acc (46314%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::old] ->
 exists input_valid input_ready consume flush reset,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier old input_valid input_ready consume flush) /\
 Store.acc (1343%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset].
Proof.
 move=> Old.
 have [input_valid InputValid]:=reference_bit view (46226%num) (51301%num) ltac:(pending) ltac:(field_type).
 have [input_ready InputReady]:=reference_bit view (46489%num) (48507%num) ltac:(pending) ltac:(field_type).
 have [reset Reset]:=reference_bit view (1343%num) (2%num) ltac:(pending) ltac:(field_type).
 have [ConsumeType _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (47257%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46404%num)) (@Eref VarOrder.T (46711%num))) ltac:(pending).
 have LeftType:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type view (46404%num) (Fuint 1) ltac:(cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have RightType:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type view (46711%num) (Fuint 1) ltac:(cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 cbn [LoFirrtl.type_of_fexpr] in ConsumeType. rewrite LeftType RightType in ConsumeType.
 have [consume Consume]:=node_bit view (47257%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46404%num)) (@Eref VarOrder.T (46711%num))) ltac:(pending) ConsumeType.
 have [FlushType _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (47254%num)
 (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (46599%num))) ltac:(pending).
 change (TE.vtyp (47254%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in FlushType.
 have [flush Flush]:=node_bit view (47254%num)
 (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (46599%num))) ltac:(pending) FlushType.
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
