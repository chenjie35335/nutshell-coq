From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require PC45ActualEnable DUTFrontendPipelineBits IMPCReferenceWriteFields IMWeakJointRFComponent.
Module PC45ObservedFormatBoundary.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module W:=IMWeakPCFrontier.IMWeakPCFrontier.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Component:=IMWeakJointRFComponent.IMWeakJointRFComponent.
(* Precisely the two nonconstant factors of original assertion 45's enable.
   No output PC equality and no dormant or future observation is constrained. *)
Definition enable_expression : fexpr VarOrder.T := (@Eprim_binop VarOrder.T Band (@Eprim_binop VarOrder.T Band (@Eprim_binop VarOrder.T Band (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (8603%num))) (@Eref VarOrder.T (8707%num))) (@Econst VarOrder.T (Fuint 1) [:: true])).
Definition observation {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):Prop:=
 Store.acc 8603%num(A.lane_store view)=[::true] /\Store.acc 8707%num(A.lane_store view)=[::true].
Lemma enable_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)valid reset_clear:
 Store.acc 8603%num(A.lane_store view)=[::valid] ->Store.acc 8707%num(A.lane_store view)=[::reset_clear] ->
 C.value enable_expression(A.lane_store view)(V.view_types view)=[::valid&&reset_clear].
Proof.
 move=>Valid Reset.
 have TV:=PC45ActualEnable.PC45ActualEnable.field_type view 8603%num(Fuint 1)ltac:(cbn[PC45ActualEnable.PC45ActualEnable.fields List.In];tauto).
 have TR:=proj1(V.view_nodes view 8707%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 9019%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)).
 change(TE.vtyp 8707%num(V.view_types view)=Fuint 1)in TR.
 rewrite /enable_expression !value_binary !P.value_ref !P.value_literal.
 cbn[LoFirrtl.type_of_fexpr]. rewrite TV TR Valid Reset.
 by destruct valid,reset_clear.
Qed.
Lemma enable_exact {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(C.value enable_expression(A.lane_store view)(V.view_types view))=false <->observation view.
Proof.
 have TV:=PC45ActualEnable.PC45ActualEnable.field_type view 8603%num(Fuint 1)ltac:(cbn[PC45ActualEnable.PC45ActualEnable.fields List.In];tauto).
 have[valid Valid]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 8603%num 8388%num ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)TV.
 have Reset:=PC45ActualEnable.PC45ActualEnable.reset_test view.
 rewrite(enable_value view valid _ Valid Reset)/observation Valid Reset.
 destruct valid;destruct(is_zero(Store.acc 1297%num(A.lane_store view)));cbn;split;move=>H;try discriminate;try(solve[split;reflexivity]);try reflexivity;destruct H as[H1 H2];discriminate.
Qed.
Definition local_format {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):Prop:=
 observation view ->W.canonical39(Store.acc 14718%num(A.lane_store view)).
Definition observed_format choices inputs initial:Prop:=forall point records,
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->local_format(E.actual choices point).
Theorem canonical_writes_from_observation {choices}(point:E.point choices):
 local_format(E.actual choices point) ->
 is_zero(Store.acc 1297%num(A.lane_store(E.actual choices point)))=true ->Component.canonical_writes point.
Proof.
 move=>Format Reset op Active Nonzero.
 have[Valid _]:=IMPCReferenceWriteFields.IMPCReferenceWriteFields.selected_fields(E.actual choices point)op Active.
 apply Format. exact(PC45ActualEnable.PC45ActualEnable.actual_enable(E.actual choices point)Valid Reset).
Qed.
Theorem supplies_component_boundary choices inputs initial:
 observed_format choices inputs initial ->Component.observed_canonical choices inputs initial.
Proof.
 move=>Format point records Execution Reset.
 exact(canonical_writes_from_observation point(Format point records Execution)Reset).
Qed.
Print Assumptions enable_exact.
Print Assumptions canonical_writes_from_observation.
Print Assumptions supplies_component_boundary.
End PC45ObservedFormatBoundary.
