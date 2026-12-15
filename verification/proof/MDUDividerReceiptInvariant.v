From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerReceiptInitializeStep MDUDividerSkipInitialization MDUDividerZeroStep MDUDividerRequestValidity.
Module MDUDividerReceiptInvariant.









Definition phase_facts req store:Prop:=
 (Store.acc 44509%num store=from_nat 3 2 ->to_Zpos(Store.acc 44497%num store)=MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req) /\
 (Store.acc 44509%num store=from_nat 3 3 ->exists quotient,
  MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.invariant(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)
   (to_Zpos(Store.acc 44497%num store))(to_Zpos(Store.acc 44507%num store))quotient) /\
 (Store.acc 44509%num store=from_nat 3 4 ->exists quotient,
  MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.invariant(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)64(to_Zpos(Store.acc 44507%num store))quotient).
Lemma phase_one req store:Store.acc 44509%num store=from_nat 3 1 ->phase_facts req store.
Proof. move=>State. unfold phase_facts. repeat split;move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_two req store:Store.acc 44509%num store=from_nat 3 2 ->
 to_Zpos(Store.acc 44497%num store)=MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req ->phase_facts req store.
Proof. move=>State Counter. split;first by move=>_. split;move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_three req store:Store.acc 44509%num store=from_nat 3 3 ->
 (exists quotient,MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.invariant(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)(to_Zpos(Store.acc 44497%num store))(to_Zpos(Store.acc 44507%num store))quotient) ->phase_facts req store.
Proof. move=>State Inv. split;first by move=>Other;rewrite State in Other;discriminate Other.
 split;first by move=>_. move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_four req store:Store.acc 44509%num store=from_nat 3 4 ->
 (exists quotient,MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.invariant(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)64(to_Zpos(Store.acc 44507%num store))quotient) ->phase_facts req store.
Proof. move=>State Inv. split;first by move=>Other;rewrite State in Other;discriminate Other.
 split;first by move=>Other;rewrite State in Other;discriminate Other. by move=>_. Qed.
(* The single History induction below supplies every numerical phase fact.
   No caller invariant, owner equality, no-reset/no-flush run restriction, or
   independently chosen past execution is used. Zero is handled separately. *)
Theorem history_nonzero_invariant choices k states tokens stores current:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req,
 current=Some req ->(0<MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z ->phase_facts req(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>previous nextinputs now req At Positive.
 - discriminate At.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 now).
   have Original:=MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k s0 tokens stores current Past.
   have[s[Bound[State Occupied]]]:=MDUDividerRequestValidity.MDUDividerRequestValidity.history_phase choices k s0 tokens stores current Past older i0 v0.
   have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control v0 s Bound State.
   have GlobalReset:Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::reset]by rewrite -(MDUDividerResetControl.MDUDividerResetControl.actual_reset v0)Reset.
   have Survival:=At.
   unfold MDUDividerRequestGhost.MDUDividerRequestGhost.advance in At. rewrite GlobalReset New Out in At.
   destruct reset;first discriminate At.
   have StateNext:Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=from_nat 3(MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal).
   { by rewrite(MDUDividerStateRegister.MDUDividerStateRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
     -(MDUDividerStateRegister.MDUDividerStateRegister.actual_next v0)Next. }
   destruct s as[|[|[|[|[|s]]]]];try discriminate Bound.
   + destruct valid.
     * exact(phase_one _ _ StateNext).
     * change(current=Some req)in At. rewrite At in Occupied. discriminate Occupied.
   + change(current=Some req)in At.
     have PortBit:(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)==zeros 64)=false.
     { case E:(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)==zeros 64);last reflexivity.
       have PortZero:Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=zeros 64 by apply/eqP;exact E.
       have Zero:=(proj2(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor_zero_port choices k s0 tokens stores current older i0 v0 req Past At))PortZero. lia. }
     have[reset0[R0 Counter]]:=MDUDividerSkipInitialization.MDUDividerSkipInitialization.state1_next_value choices k s0 tokens stores older i0 v0 Original State.
     have Same:[::reset0]=[::false]by rewrite -R0 Reset.
     have Off:reset0=false by exact(f_equal(fun word:bits=>head false word)Same).
     rewrite Off PortBit in Counter.
     have CounterNext:to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req.
     { rewrite(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
       -(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_next v0)Counter.
       have[LA LB]:=MDUDividerReceiptSkip.MDUDividerReceiptSkip.current_logs choices k s0 tokens stores current older i0 v0 req Past At.
       by rewrite LA LB. }
     exact(phase_two _ _ StateNext CounterNext).
   + change(current=Some req)in At.
     have[OldCounter Rest]:=IH older i0 v0 req At Positive.
     have Counter:=OldCounter State.
     apply(phase_three _ _ StateNext). exists 0%Z.
     exact(MDUDividerReceiptInitializeStep.MDUDividerReceiptInitializeStep.initialize choices k older i0 s0 i1 s1 tokens stores current entry v0 v1 req Past At State Survival Positive Counter).
   + change(current=Some req)in At.
     have[_[OldInv Rest]]:=IH older i0 v0 req At Positive.
     have[quotient Inv]:=OldInv State.
     have CW:=MDUDividerCounterWidth.MDUDividerCounterWidth.history_width choices k s0 tokens stores Original older i0 v0.
     have More:=to_Zpos_bounded(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)). rewrite CW in More.
     change(to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))<64)%Z in More.
     have NextInv:=MDUDividerReceiptComputeStep.MDUDividerReceiptComputeStep.preserve choices k older i0 s0 i1 s1 tokens stores current v0 v1 req _ quotient Past At State Inv More.
     set count:=to_nat(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
     have CountBound:count<64 by exact(MDUDividerCounterWidth.MDUDividerCounterWidth.count_bound choices k s0 tokens stores older i0 v0 Original).
     have Saved:=from_nat_to_nat(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)). rewrite CW in Saved.
     have Word:Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=from_nat 6 count by exact(Logic.eq_sym Saved).
     have CounterValue:to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=Z.of_nat count by rewrite to_Zpos_nat.
     have Terminal:=MDUDividerZeroStep.MDUDividerZeroStep.terminal_from_nat v0 count CountBound Word.
     rewrite Terminal in Term.
     have TerminalEqual:(count==63)=terminal by exact(f_equal(fun word:bits=>head false word)Term).
     destruct terminal.
     * have CountEqual:count=63 by apply/eqP;exact TerminalEqual.
       rewrite CounterValue CountEqual in NextInv.
       apply(phase_four _ _ StateNext).
       exists(MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.next_quotient(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(to_Zpos(Store.acc 44507%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))quotient).
       exact NextInv.
     * have NotLast:count<>63.
       { move=>Same. rewrite Same eqxx in TerminalEqual. discriminate TerminalEqual. }
       have Small:Nat.lt count 64 by exact(elimT ltP CountBound).
       have NextBound:count.+1<64 by apply/ltP;lia.
       have ResetOff:is_zero(Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true by rewrite Reset.
       have CounterNext:=MDUDividerZeroStep.MDUDividerZeroStep.counter_step choices _ _ _ _ _ _ _ v0 v1 count State ResetOff CountBound Word.
       have CounterZ:to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=(to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))+1)%Z.
       { rewrite CounterNext !to_Zpos_nat(@to_nat_from_nat_bounded 6 count.+1 NextBound).
         change(Z.of_nat count.+1=(Z.of_nat count+1)%Z). by rewrite Nat2Z.inj_succ. }
       apply(phase_three _ _ StateNext).
       exists(MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.next_quotient(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(to_Zpos(Store.acc 44507%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))quotient).
       by rewrite CounterZ.
   + discriminate At.
Qed.
Theorem output_magnitudes choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->(0<MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 to_Zpos(Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req/MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z /\
 to_Zpos(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req mod MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z.
Proof.
 move=>Ghost Current Positive Output.
 have History:=MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k states tokens stores current Ghost.
 have[_[_ Finish]]:=history_nonzero_invariant choices k states tokens stores current Ghost previous inputs view req Current Positive.
 have State:=MDUDividerStateHistory.MDUDividerStateHistory.output_active_finish choices k states tokens stores previous inputs view History Output.
 have[quotient Inv]:=Finish State.
 have[Quotient[Remainder Low]]:=MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.finish _ _ _ _ _ Inv.
 have[HighValue[LowValue Packed]]:=MDUDividerPackedObservation.MDUDividerPackedObservation.actual_parts choices k states tokens stores previous inputs view History.
 split.
 - by rewrite LowValue Low Quotient.
 - rewrite(MDUDividerPackedObservation.MDUDividerPackedObservation.remainder_value view)HighValue. exact Remainder.
Qed.
Print Assumptions history_nonzero_invariant.
Print Assumptions output_magnitudes.
End MDUDividerReceiptInvariant.
