From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierFirstCycle MDUMultiplierBusyRegister MDUMultiplierBusyControl MDUMultiplierProtocolMath MDUMultiplierResetControl MDUResetCountdownHistory MDUMultiplierOutputSelection MDURequestControl.
Module MDUMultiplierProtocolInvariant.
Definition pipe_invariant count busy(pipe:MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.pipeline):=
 MDUMultiplierProtocolMath.MDUMultiplierProtocolMath.invariant count busy
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe))
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe))
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe))
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)).
Theorem history_protocol choices k states tokens stores pipe:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 exists count,MDUResetCountdownHistory.MDUResetCountdownHistory.history choices k states tokens stores count /\
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),
 exists busy,Store.acc 44889%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::busy] /\pipe_invariant count busy pipe=true.
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores pipe entry v0 v1 Past IH Entry Eval].
 - exists 0. split;first exact(MDUResetCountdownHistory.MDUResetCountdownHistory.first choices ii initial k inputs states view Init Eval).
   move=>previous nextinputs current. exists false. split.
   + rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store view current).
     have Zero:=MDUMultiplierFirstCycle.MDUMultiplierFirstCycle.control_zero choices ii initial _ inputs states view Init. tauto.
   + reflexivity.
 - destruct IH as[count[Count ViewInvariant]]. have[busy[Busy Protocol]]:=ViewInvariant older i0 v0.
   have[valid ValidFit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 44401%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   have Valid:Store.acc 44402%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::valid] by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.input_port v0)ValidFit.
   have[reset Reset]:=MDUMultiplierResetControl.MDUMultiplierResetControl.actual_reset_bit v0.
   have UnitReset:Store.acc 44403%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::reset] by rewrite(MDUMultiplierResetControl.MDUMultiplierResetControl.actual_reset v0)Reset.
   have[_[_[_ Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k s0 tokens stores pipe Past _(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have Complete:Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)].
   { by rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output v0)Q3 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit. }
   have[Next Ready]:=MDUMultiplierBusyControl.MDUMultiplierBusyControl.boolean_control v0 busy valid _ reset Busy Valid Complete UnitReset.
   have FireNode:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.band_value v0 44894%num 44422%num 44402%num
   ltac:(cbn[MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)
   ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto)
   ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto).
   have Fire:Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::valid&& ~~busy].
   { rewrite FireNode Ready Valid. by destruct busy,valid. }
   have EntryWord:=proj1 Entry. rewrite Fire MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit in EntryWord.
   have FireBit:=f_equal(fun word:bits=>head false word)EntryWord. cbn in FireBit.
   have Quiet:0<count ->valid=false.
   { move=>Positive. have RequestOff:=MDUResetCountdownHistory.MDUResetCountdownHistory.actual_quiet choices k s0 tokens stores count older i0 v0 Count Positive.
     have Off:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.request_off_input_off v0 RequestOff.
     rewrite Valid in Off. destruct valid;[discriminate Off|reflexivity]. }
   have Counter:MDUResetCountdownHistory.MDUResetCountdownHistory.next_counter(ActualRegisterLane.ActualRegisterLane.lane_store v0)count=MDUMultiplierProtocolMath.MDUMultiplierProtocolMath.next_cooldown reset count.
   { unfold MDUResetCountdownHistory.MDUResetCountdownHistory.next_counter,MDUMultiplierProtocolMath.MDUMultiplierProtocolMath.next_cooldown. rewrite Reset. by destruct reset. }
   have Math:=MDUMultiplierProtocolMath.MDUMultiplierProtocolMath.transition_preserves count busy
   (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe))
   (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe))
   (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe))
   (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe))valid reset Protocol Quiet.
   exists(MDUResetCountdownHistory.MDUResetCountdownHistory.next_counter(ActualRegisterLane.ActualRegisterLane.lane_store v0)count).
   split;first exact(MDUResetCountdownHistory.MDUResetCountdownHistory.next choices k older i0 s0 i1 s1 tokens stores count v0 v1 Count Eval).
   move=>previous nextinputs current.
   exists(~~reset&& ~~MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)&&(valid||busy)). split.
   + rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 current)
     (MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
     -(MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.actual_next v0). exact Next.
   + unfold pipe_invariant. cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3].
     rewrite Counter -FireBit. exact Math.
Qed.
Theorem accepted_starts_empty choices k states tokens stores pipe previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe=None /\
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe=None /\
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe=None /\
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe=None.
Proof.
 move=>History Active. have[count[Count ViewInvariant]]:=history_protocol choices k states tokens stores pipe History.
 have[busy[Busy Protocol]]:=ViewInvariant previous inputs view.
 have[valid ValidFit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 44401%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Valid:Store.acc 44402%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::valid] by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.input_port view)ValidFit.
 have[reset Reset]:=MDUMultiplierResetControl.MDUMultiplierResetControl.actual_reset_bit view.
 have UnitReset:Store.acc 44403%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] by rewrite(MDUMultiplierResetControl.MDUMultiplierResetControl.actual_reset view)Reset.
 have[_[_[_ Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k states tokens stores pipe History _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Complete:Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)].
 { by rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output view)Q3 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit. }
 have[Next Ready]:=MDUMultiplierBusyControl.MDUMultiplierBusyControl.boolean_control view busy valid _ reset Busy Valid Complete UnitReset.
 have FireNode:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.band_value view 44894%num 44422%num 44402%num
 ltac:(cbn[MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)
 ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto)
 ltac:(cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto).
 have Fire:valid&& ~~busy=true.
 { rewrite FireNode Ready Valid in Active. destruct valid,busy;try discriminate Active;reflexivity. }
 have Quiet:0<count ->valid=false.
 { move=>Positive. have RequestOff:=MDUResetCountdownHistory.MDUResetCountdownHistory.actual_quiet choices k states tokens stores count previous inputs view Count Positive.
   have Off:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.request_off_input_off view RequestOff.
   rewrite Valid in Off. destruct valid;[discriminate Off|reflexivity]. }
 have[Z0[Z1[Z2 Z3]]]:=MDUMultiplierProtocolMath.MDUMultiplierProtocolMath.accepted_excludes_pending count busy
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe))
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe))
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe))
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.occupied(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe))valid Protocol Quiet Fire.
 have E0:MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe=None by destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe);[discriminate Z0|reflexivity].
 have E1:MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe=None by destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe);[discriminate Z1|reflexivity].
 have E2:MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe=None by destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe);[discriminate Z2|reflexivity].
 have E3:MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe=None by destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe);[discriminate Z3|reflexivity].
 exact(conj E0(conj E1(conj E2 E3))).
Qed.
Theorem actual_accepted_no_old_output choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>History Active. have[pipe Ghost]:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.from_origin choices k states tokens stores History.
 have[E0[E1[E2 E3]]]:=accepted_starts_empty choices k states tokens stores pipe previous inputs view Ghost Active.
 have[_[_[_ Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k states tokens stores pipe Ghost _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Zero:Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { by rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output view)Q3 E3. }
 split;first exact Zero.
 by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.accepted_output_selected view Active)Zero.
Qed.
Print Assumptions accepted_starts_empty.
Print Assumptions actual_accepted_no_old_output.
Print Assumptions history_protocol.
End MDUMultiplierProtocolInvariant.
