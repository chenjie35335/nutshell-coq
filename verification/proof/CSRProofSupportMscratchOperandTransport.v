From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRProofSupportMscratchOperandBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone EXFunctionHistory EXWBCheckerTokenStep EXIssueOperandOrigin EXFunctionIssueWitness DUTRFForwardedOperands DUTIssueSelectedOperands.
Module CSRProofSupportMscratchOperandTransport.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma extract64_low word : extract 63 0 word=low 64 word.
Proof. unfold extract. change (high 64 (low 64 word)=low 64 word). rewrite -{1}(size_low 64 word). exact (high_size _). Qed.
Theorem actual_csr_source {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 41541%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 7574%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LeftType:=CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.field_type view 7574%num (Fuint 64)
 ltac:(unfold CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.fields;right;left;reflexivity).
 have InputType:=CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.field_type view 41541%num (Fuint 64)
 ltac:(unfold CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.fields;left;reflexivity).
 have AliasType:TE.vtyp 7956%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
   apply (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run 7956%num (Fuint 64)).
   have Found:match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>TE.find 7956%num table=Some(Fuint 64)|None=>False end.
   { vm_compute. reflexivity. }
   rewrite Run in Found. exact Found. }
 have AliasValue:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7956%num 7574%num 64
 (CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.pending lo_module_0_stmt_56527 ltac:(unfold CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.statements;do 2 right;left;reflexivity)) AliasType.
 have ExtractNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41415%num _
 (CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.pending lo_module_0_stmt_21629 ltac:(unfold CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.statements;right;left;reflexivity)).
 have [_ ExtractValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 41415%num _ ExtractNode Logic.eq_refl.
 change (Store.acc 41415%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 64) (extract 63 0 (Store.acc 7956%num (ActualRegisterLane.ActualRegisterLane.lane_store view)))) in ExtractValue.
 have Input:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41541%num 41415%num 64
 (CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.pending lo_module_0_stmt_21970 ltac:(unfold CSRProofSupportMscratchOperandBindings.CSRProofSupportMscratchOperandBindings.statements;left;reflexivity)) InputType.
 rewrite Input ExtractValue AliasValue extract64_low -ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem same_history_csr_operand choices k states tokens stores previous inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) owner :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 exists issue_store ex1 wb1 ex2 wb2,
 stores owner=Some issue_store /\
 EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices owner issue_store /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue_store ex1 wb1 ex2 wb2 /\
 Store.acc 41541%num (ActualRegisterLane.ActualRegisterLane.lane_store current)=
 LoCircuit.LoCircuit.fit (Fuint 64) (DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue_store).
Proof.
 intros History Slot.
 have Origin:=EXIssueOperandOrigin.EXIssueOperandOrigin.same_owner_payload_origin choices k states tokens stores History
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state current) (ActualFlatEdgeView.ActualFlatEdgeView.view_root current) owner Slot.
 destruct Origin as [issue_store [enqueue [second [source_store [ex1 [wb1 [ex2 [wb2 Facts]]]]]]]].
 destruct Facts as [At [Issue [Earlier [Capture [Word [PC [Immediate [Forward [Left Right]]]]]]]]].
 exists issue_store,ex1,wb1,ex2,wb2. split; first exact At. split; first exact Issue. split; first exact Forward.
 rewrite actual_csr_source Left ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_csr_source.
Print Assumptions same_history_csr_operand.
End CSRProofSupportMscratchOperandTransport.
