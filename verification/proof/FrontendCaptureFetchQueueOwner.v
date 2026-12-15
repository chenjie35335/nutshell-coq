From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTFrontendPipelineBits DUTIBFControlFields DUTIBFInvalidInput DUTFrontendPipelineWitness FetchQueueOriginRead FetchQueueOriginState FetchQueueReadView FetchQueueLaneContracts FetchQueueSelectionBindings IBFHalfwordPCContract ParameterizedRFTransitionCone ActualRegisterLane ActualFlatEdgeView FrontendPCIssueOwnerChain EXFunctionHistory.
Module FrontendCaptureFetchQueueOwner.






(* Even a carried halfword emission requires an occupied input queue in this
   actual IBF implementation.  Do not infer occupancy from a guessed PC. *)
Theorem output_requires_input {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Output.
 have[iv Input]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46570%num 46569%num
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 destruct iv;first by rewrite Input.
 have Empty:=DUTIBFInvalidInput.DUTIBFInvalidInput.no_output view Input.
 rewrite Output in Empty. discriminate Empty.
Qed.
Theorem capture_requires_input choices id store:
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store ->is_zero(Store.acc 46570%num store)=false.
Proof.
 move=>Event. have[Output Reset]:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_input_valid choices id store Event.
 destruct Event as[older[inputs[states[entry[view[History[Same Conditions]]]]]]].
 subst store. exact(output_requires_input view Output).
Qed.
(* A real output/capture therefore has a real occupied ring position and the
   two payload fields from ONE queue capture, not separately chosen PC/word
   witnesses.  Good is the preceding actual finite-ring invariant. *)
Theorem output_queue_owner {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) Predicate origins:
 FetchQueueOriginState.FetchQueueOriginState.good Predicate previous origins ->
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 exists slot capture,slot<4 /\origins slot=Some capture /\Predicate capture /\
 Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 46396%num capture) /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46394%num capture).
Proof.
 move=>Good Output.
 have[slot[capture[Bound[At[Allowed Values]]]]]:=
 FetchQueueOriginRead.FetchQueueOriginRead.actual_input_origin view Predicate origins Good(output_requires_input view Output).
 exists slot,capture. split;first exact Bound. split;first exact At. split;first exact Allowed.
 split;[exact(Values 0(erefl true))|exact(Values 1(erefl true))].
Qed.
(* For the actual idle, unmasked first instruction, this same ring owner is
   the frontend PC owner. Waiting/carry and masked branches remain separate
   actual control cases; no global assumption removes them. *)
Theorem normal_output_pc_owner {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) Predicate origins:
 FetchQueueOriginState.FetchQueueOriginState.good Predicate previous origins ->
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 exists slot capture,slot<4 /\origins slot=Some capture /\Predicate capture /\
 Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 46396%num capture) /\
 Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(Store.acc 46394%num capture).
Proof.
 move=>Good Output Idle Mask.
 have[slot[capture[Bound[At[Allowed[Word PC]]]]]]:=output_queue_owner view Predicate origins Good Output.
 exists slot,capture. split;first exact Bound. split;first exact At. split;first exact Allowed.
 split;first exact Word.
 by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc view Idle Mask)PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(erefl true:39<=39)).
Qed.
(* The source is extracted from the same real recorded issue owner. This
   rules out an empty IBF input at that owner's frontend capture edge without
   requiring a caller-provided source identity. *)
Theorem recorded_issue_live_input choices k states tokens stores owner issue:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 stores owner=Some issue ->
 exists frontend_id frontend_store,
 FrontendPCIssueOwnerChain.FrontendPCIssueOwnerChain.packet_origin choices owner frontend_id frontend_store /\
 is_zero(Store.acc 46570%num frontend_store)=false /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store).
Proof.
 move=>History At.
 have[id[store[Origin PC]]]:=FrontendPCIssueOwnerChain.FrontendPCIssueOwnerChain.recorded_issue_frontend_pc
 choices k states tokens stores History owner issue At.
 have Event:DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store.
 { destruct Origin as[enqueue[source[Earlier[Before[Queue[Capture Rest]]]]]]. exact Capture. }
 exists id,store. split;first exact Origin. split;last exact PC.
 exact(capture_requires_input choices id store Event).
Qed.
Print Assumptions capture_requires_input.
Print Assumptions output_queue_owner.
Print Assumptions normal_output_pc_owner.
Print Assumptions recorded_issue_live_input.
End FrontendCaptureFetchQueueOwner.
