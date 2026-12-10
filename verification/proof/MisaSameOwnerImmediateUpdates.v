From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaSelectedImmediateControl MisaSelectedImmediateMore MisaActiveImmediateFunction MisaActualWrite MisaReferenceActualChoice MisaActualNoChangeCompatibility MscratchWDataMath MscratchWDataReferenceMath MscratchWDataImmediate CSRCheckerRawPatternTransport CSRResetBubbles WBUInstructionContract GeneralCommitObservation MscratchInstructionFields CSRProofSupportMscratchEncodedZero DUTRawRegisterIndexSemantics.
Module MisaSameOwnerImmediateUpdates.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module N:=MisaActualNoChangeCompatibility.MisaActualNoChangeCompatibility.
Inductive immediate:=Write|SetBits|ClearBits.
Definition code kind:=match kind with Write=>5|SetBits=>6|ClearBits=>7 end.
Definition operation kind:=match kind with Write=>S.RWI|SetBits=>S.RSI|ClearBits=>S.RCI end.
Definition update kind old operand:=match kind with Write=>operand|SetBits=>orB old operand|ClearBits=>andB old(invB operand)end.
Lemma code_class kind:List.In(code kind)D.operations.
Proof. destruct kind;cbn[code D.operations List.In];tauto. Qed.
Lemma selected_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)kind:
 S.choice_10205(A.lane_store view)=Some(operation kind) ->
 D.pattern(code kind)(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 destruct kind.
 - exact(MisaSelectedImmediateControl.MisaSelectedImmediateControl.selected_csrrwi_fields view).
 - exact(MisaSelectedImmediateMore.MisaSelectedImmediateMore.selected_rsi_fields view).
 - exact(MisaSelectedImmediateMore.MisaSelectedImmediateMore.selected_rci_fields view).
Qed.
Lemma active_function choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner kind:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 D.pattern(code kind)(Store.acc 7678%num(A.lane_store view)) ->
 is_zero(Store.acc 43903%num(A.lane_store view))=false ->
 Store.acc 41539%num(A.lane_store view)=from_nat 7(code kind).
Proof.
 move=>History Slot Pattern Active.
 have[enqueue[source[Earlier[Capture[Raw[Function Cause]]]]]]:=CSRCapturedFunctionCause.CSRCapturedFunctionCause.same_owner_function_cause choices k states tokens stores previous inputs view owner(code kind)History Slot(code_class kind)Pattern.
 case Clear:(is_zero(Store.acc 50659%num source))in Function;first exact Function.
 have Disabled:=MisaActiveImmediateFunction.MisaActiveImmediateFunction.default_function_disables_misa_write view Function.
 rewrite Disabled in Active. discriminate Active.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
(* This derives BOTH actual update expressions for the SAME issued immediate.
   Active DUT write is not assumed: its disabled hold branch is retained.
   No equality of old values or CSR read operands is supplied. *)
Theorem actual_pair choices k older i0 s0 i1 s1 i2 s2 tokens stores owner
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)kind:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 S.choice_10205(A.lane_store reference)=Some(operation kind) ->
 exists zimm,size zimm = 5 /\
 Store.acc 21679%num(A.lane_store reference)=zimm /\
 zimm=extract 19 15(Store.acc 7678%num(A.lane_store dut)) /\
 Store.acc 41911%num(C.next_registers(V.view_state dut))=
 (if is_zero(Store.acc 43903%num(A.lane_store dut))
 then C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut))
 else C.fit(Fuint 64)(update kind(Store.acc 42046%num(A.lane_store dut))(zext 59 zimm))) /\
 Store.acc 9848%num(A.lane_store reference)=
 C.fit(Fuint 64)(update kind(N.read_old(A.lane_store reference))(zext 59 zimm)).
Proof.
 move=>History Slot Selected.
 have[Pattern[Valid[Decode[Address Index]]]]:=selected_fields reference kind Selected.
 have Class:=code_class kind.
 have RawPattern:=CSRCheckerRawPatternTransport.CSRCheckerRawPatternTransport.actual_ex_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference(code kind)Class Pattern.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(A.lane_store dut))=false.
 { case Gate:(is_zero(Store.acc 8256%num(A.lane_store dut)));last reflexivity.
   rewrite Formula Gate /= ?andbF in Valid. discriminate Valid. }
 have Reset:is_zero(Store.acc 41544%num(A.lane_store dut))=true.
 { case Gate:(is_zero(Store.acc 41544%num(A.lane_store dut)));first reflexivity.
   rewrite Formula Gate /= ?andbF in Valid. discriminate Valid. }
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 dut middle Consume.
 have Raw:=GeneralCommitObservation.reference_instruction_two_views_general choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)s0 i1 s1 i2 s2 middle reference.
 rewrite WB in Raw.
 have Transport:Store.acc 9773%num(A.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7678%num(A.lane_store dut)).
 { unfold MscratchInstructionFields.MscratchInstructionFields.checker_expression. rewrite !P.fit_idempotent in Raw|-*. exact Raw. }
 have IndexSource:=Index.
 rewrite Decode Transport(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15(erefl true))in IndexSource.
 have Operand:Store.acc 44069%num(A.lane_store dut)=zext 59(Store.acc 21679%num(A.lane_store reference)).
 { rewrite IndexSource(MscratchWDataImmediate.MscratchWDataImmediate.actual_zimm dut)(CSRProofSupportMscratchEncodedZero.CSRProofSupportMscratchEncodedZero.actual_instruction_zimm_field dut).
   by rewrite P.fit_uint_low /extract(low_low _ (erefl true:20<=64)). }
 exists(Store.acc 21679%num(A.lane_store reference)).
 split;first exact(MscratchWDataReferenceMath.MscratchWDataReferenceMath.width_21679 reference).
 split;first reflexivity. split.
 - rewrite IndexSource P.fit_uint_low /extract(low_low _ (erefl true:20<=64)). reflexivity.
 - split.
   + rewrite(MisaActualWrite.MisaActualWrite.actual_update dut Reset).
     case Active:(is_zero(Store.acc 43903%num(A.lane_store dut)));first reflexivity.
     have Operation:=active_function choices k s0 tokens stores older i0 dut owner kind History Slot RawPattern Active.
     have Data:Store.acc 43706%num(A.lane_store dut)=update kind(Store.acc 42046%num(A.lane_store dut))(Store.acc 44069%num(A.lane_store dut)).
     { destruct kind.
       - exact(MscratchWDataMath.MscratchWDataMath.csrrwi dut Operation).
       - exact(MscratchWDataMath.MscratchWDataMath.csrrsi dut Operation).
       - exact(MscratchWDataMath.MscratchWDataMath.csrrci dut Operation). }
     by rewrite Data Operand.
   + rewrite(S.actual_output_payload reference)Selected.
     change(C.fit(Fuint 64)(Store.acc(S.data_id(operation kind))(A.lane_store reference))=C.fit(Fuint 64)(update kind(N.read_old(A.lane_store reference))(zext 59(Store.acc 21679%num(A.lane_store reference))))).
     rewrite(N.actual_operand_payload reference(operation kind)Address).
     by destruct kind.
Qed.
Print Assumptions actual_pair.
End MisaSameOwnerImmediateUpdates.
