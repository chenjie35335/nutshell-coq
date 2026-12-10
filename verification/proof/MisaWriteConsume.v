From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaActualWriteBindings MisaWriteOwner CSRFunctionalCompletion DUTIssueCaptureProgress MisaReferenceOwnerLedger MisaReferenceConsumerOrder EXWBCheckerTokenOrder.
From NutProof Require ActualFlatEdgeView MscratchWriteOwnerSignal MscratchWriteOwnerBindings MscratchWriteFuCode DUTIssueControlContract DUTIssueControlTypes ParameterizedRFTransitionCone LoExpressionFacts.
Module MisaWriteConsume.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member := apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;
 cbn [MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In]; tauto.
Theorem write_has_csr_fu {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (43903%num) (C.current_values (V.view_state view)))=false ->
 Store.acc (7967%num) (C.current_values (V.view_state view))=from_nat 3 3.
Proof.
 move=> Active.
 have L43804:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43903%num) (43804%num) (43908%num) ltac:(apply MisaActualWriteBindings.MisaActualWriteBindings.pending;unfold MisaActualWriteBindings.MisaActualWriteBindings.statements;do 16 right;left;reflexivity)) Active.
 have L43314:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43804%num) (43314%num) (44026%num) ltac:(member)) L43804.
 have L44040:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43314%num) (44040%num) (44039%num) ltac:(member)) L43314.
 have L44042:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (44040%num) (44042%num) (44041%num) ltac:(member)) L44040.
 have L41543:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (44042%num) (41543%num) (44045%num) ltac:(member)) L44042.
 have L41542:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view (41543%num) (41542%num) ltac:(member)) L41543.
 have L41788:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view (41542%num) (41788%num) ltac:(member)) L41542.
 have L41813:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (41788%num) (41813%num) (41812%num) ltac:(member)) L41788.
 have L41814:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (41813%num) (41814%num) (8009%num) ltac:(member)) L41813.
 have Width:size (Store.acc (7967%num) (C.current_values (V.view_state view)))=3.
 { by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Typ:=DUTIssueControlContract.DUTIssueControlContract.issue_type view (7967%num) 3
 ltac:(cbn [DUTIssueControlTypes.dut_issue_control_type_frontier List.In]; tauto).
 have [_ Saved] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41814%num) _
 (V.view_nodes view (41814%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [::true;true])) ltac:(member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 cbn [LoFirrtl.type_of_fexpr] in Saved. rewrite Typ in Saved.
 change (Store.acc (41814%num) (C.current_values (V.view_state view))=C.fit (Fuint 1)
 (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (Fuint 2)
 (Store.acc (7967%num) (C.current_values (V.view_state view))) [::true;true])) in Saved.
 rewrite Saved in L41814.
 exact (MscratchWriteFuCode.MscratchWriteFuCode.code3_from_active_comparison _ Width L41814).
Qed.
Theorem actual_write_consumes {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 43903%num(C.current_values(V.view_state view)))=false ->
 is_zero(Store.acc 8256%num(C.current_values(V.view_state view)))=false.
Proof.
 move=>Active. have FU:=write_has_csr_fu view Active.
 have[live Live]:=DUTIssueCaptureProgress.ICP.connection_bit choices phase previous inputs states view 8009%num(@Eref VarOrder.T 7680%num)
 ltac:(cbn[DUTIssueCaptureProgress.ICP.wires List.In];tauto)
 ltac:(cbn[DUTIssueCaptureProgress.ICP.statements List.In];tauto).
 have Nonzero:is_zero(Store.acc 8009%num(C.current_values(V.view_state view)))=false.
 { case Zero:(is_zero(Store.acc 8009%num(C.current_values(V.view_state view))));last reflexivity.
   have Disabled:=MisaWriteOwner.MisaWriteOwner.invalid_ex_disables_write view Zero. rewrite Disabled in Active. discriminate Active. }
 have Valid:Store.acc 8009%num(C.current_values(V.view_state view))=[::true].
 { rewrite Live in Nonzero. destruct live;[exact Live|discriminate Nonzero]. }
 exact(CSRFunctionalCompletion.CSRFunctionalCompletion.csr_fu_completes view FU Valid).
Qed.
Lemma consumed_owner_not_retained k store tokens owner:
 Nat.lt owner k ->
 is_zero(Store.acc 8256%num store)=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)<>Some owner.
Proof.
 move=>Bound Consume.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token].
 rewrite Consume.
 case:(is_zero(Store.acc 1297%num store));last discriminate.
 case:(is_zero(Store.acc 8381%num store));last discriminate.
 case:(is_zero(Store.acc 8324%num store));first discriminate.
 move=>Equal. injection Equal as Same. lia.
Qed.
(* owner<cycle is recovered from the same physical ledger, not supplied.
   A successful misa write cannot leave the old EX owner stalled in place. *)
Theorem history_write_removes_owner choices cycle states tokens origin dut reference previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)owner:
 MisaReferenceOwnerLedger.MisaReferenceOwnerLedger.history choices cycle states tokens origin dut reference ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 43903%num(C.current_values(V.view_state view)))=false ->
 is_zero(Store.acc 8256%num(C.current_values(V.view_state view)))=false /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(C.current_values(V.view_state view))tokens)<>Some owner.
Proof.
 move=>History Slot Active. have Consume:=actual_write_consumes view Active.
 have[last[Order _]]:=MisaReferenceConsumerOrder.MisaReferenceConsumerOrder.history_order choices cycle states tokens origin dut reference History.
 have Bound:=proj1(proj2 Order).
 rewrite Slot in Bound.
 split;first exact Consume. exact(consumed_owner_not_retained cycle _ tokens owner Bound Consume).
Qed.
Print Assumptions write_has_csr_fu.
Print Assumptions actual_write_consumes.
Print Assumptions history_write_removes_owner.
End MisaWriteConsume.
