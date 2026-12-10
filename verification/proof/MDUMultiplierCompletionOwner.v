From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXWBCheckerTokenStep MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierProtocolInvariant MDUMultiplierProtocolMath MDUMultiplierBusyControl MDUMultiplierResetControl MDUResetCountdownHistory MDUMultiplierOutputSelection MDUMultiplierAnyStageOwner MDUMultiplierPreviousSelection MDUMultiplierReceiptOwner MDURequestControl.
Module MDUMultiplierCompletionOwner.
Theorem nondiv_request_input {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44402%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Div. have[req Fit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 41550%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Req:Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::req] by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.request_port view)Fit.
 rewrite Req in Active. destruct req;last discriminate Active.
 have Inv:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.inverse_div view false Div.
 have Input:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.band_value view 44401%num 41551%num 44443%num
 ltac:(cbn[MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)
 ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto)
 ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto).
 by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.input_port view)Input Req Inv.
Qed.
Theorem current_completed_route choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>History Request Div Output.
 have[pipe Ghost]:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.from_origin choices k states tokens stores History.
 have[count[Count ViewInvariant]]:=MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.history_protocol choices k states tokens stores pipe Ghost.
 have[busy[Busy Protocol]]:=ViewInvariant previous inputs view.
 have Input:=nondiv_request_input view Request Div.
 have[reset Reset]:=MDUMultiplierResetControl.MDUMultiplierResetControl.actual_reset_bit view.
 have UnitReset:Store.acc 44403%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] by rewrite(MDUMultiplierResetControl.MDUMultiplierResetControl.actual_reset view)Reset.
 have[_[_[_ Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k states tokens stores pipe Ghost _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Complete:Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)].
 { by rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output view)Q3 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit. }
 have[Next Ready]:=MDUMultiplierBusyControl.MDUMultiplierBusyControl.boolean_control view busy true _ reset Busy Input Complete UnitReset.
 destruct busy.
 - have CountZero:count=0.
   { destruct count as[|count];first reflexivity.
     have Off:=MDUResetCountdownHistory.MDUResetCountdownHistory.actual_quiet choices k states tokens stores count.+1 previous inputs view Count Logic.eq_refl.
     rewrite Request in Off. discriminate Off. }
   rewrite CountZero in Protocol.
   have MemberSome:exists req,List.In(Some req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries pipe).
   { destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe)as[r0|]eqn:A0.
     - exists r0. unfold MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. left. exact A0.
     - destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe)as[r1|]eqn:A1.
       + exists r1. unfold MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. right;left. exact A1.
       + destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe)as[r2|]eqn:A2.
         * exists r2. unfold MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. right;right;left. exact A2.
         * destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)as[r3|]eqn:A3.
           -- exists r3. unfold MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. right;right;right;left. exact A3.
           -- unfold MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.pipe_invariant in Protocol. rewrite A0 A1 A2 A3 in Protocol. discriminate Protocol. }
   destruct MemberSome as[req Member].
   have Slot:=MDUMultiplierAnyStageOwner.MDUMultiplierAnyStageOwner.member_same_owner choices k states tokens stores pipe previous inputs view req Ghost Member Request.
   have[Born At]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_sources choices k states tokens stores pipe Ghost req Member.
   have Bound:=MDUMultiplierPreviousSelection.MDUMultiplierPreviousSelection.member_owner_before_previous choices k states tokens stores pipe req Ghost Member.
   have PreviousDiv:=MDUMultiplierPreviousSelection.MDUMultiplierPreviousSelection.recorded_previous_selector_false choices k states tokens stores previous inputs view req History Born At Slot Bound.
   have Route:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.two_false_output_selected view Div PreviousDiv.
   split;last exact Route.
   rewrite Route Complete MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit in Output.
   by rewrite Complete.
 - have FireNode:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.band_value view 44894%num 44422%num 44402%num
   ltac:(cbn[MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)
   ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto)
   ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto).
   have Fire:is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite FireNode Ready Input.
   have[_ Zero]:=MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.actual_accepted_no_old_output choices k states tokens stores previous inputs view History Fire.
   rewrite Zero in Output. discriminate Output.
Qed.
Theorem same_current_receipt choices k states tokens stores pipe previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe=Some req /\
 k=(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_cycle req).+4 /\
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req /\
 stores(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req).
Proof.
 move=>Ghost Request Div Output.
 have History:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.projects choices k states tokens stores pipe Ghost.
 have[MulActive Route]:=current_completed_route choices k states tokens stores previous inputs view History Request Div Output.
 have[_[_[_ Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k states tokens stores pipe Ghost _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output view)Q3 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit in MulActive.
 destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)as[req|]eqn:Stage;last discriminate MulActive.
 have Member:List.In(Some req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries pipe).
 { unfold MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. right;right;right;left. exact Stage. }
 have[Born At]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_sources choices k states tokens stores pipe Ghost req Member.
 have[_[_[_ Age]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_ages choices k states tokens stores pipe Ghost.
 have Owner:=MDUMultiplierReceiptOwner.MDUMultiplierReceiptOwner.stage3_same_owner choices k states tokens stores pipe previous inputs view req Ghost Stage Request.
 exists req. exact(conj Logic.eq_refl(conj(Age req Stage)(conj Born(conj At Owner)))).
Qed.
Print Assumptions nondiv_request_input.
Print Assumptions current_completed_route.
Print Assumptions same_current_receipt.
End MDUMultiplierCompletionOwner.
