From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerZeroStep MDUDividerRequestMagnitudes MDUDividerCounterHold MDUDividerRequestValidity MDUDividerResetControl.
Module MDUDividerZeroQuotientHistory.





Definition phase_facts store:Prop:=
 (Store.acc 44509%num store=from_nat 3 2 ->Store.acc 44497%num store=zeros 6) /\
 (Store.acc 44509%num store=from_nat 3 3 ->
 low(to_nat(Store.acc 44497%num store))(Store.acc 44518%num store)=ones(to_nat(Store.acc 44497%num store))) /\
 (Store.acc 44509%num store=from_nat 3 4 ->Store.acc 44518%num store=ones 64).
Lemma phase_one store:Store.acc 44509%num store=from_nat 3 1 ->phase_facts store.
Proof. move=>State. unfold phase_facts. repeat split;move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_two store:Store.acc 44509%num store=from_nat 3 2 ->Store.acc 44497%num store=zeros 6 ->phase_facts store.
Proof. move=>State Counter. split;first by move=>_. split;move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_three store:Store.acc 44509%num store=from_nat 3 3 ->
 low(to_nat(Store.acc 44497%num store))(Store.acc 44518%num store)=ones(to_nat(Store.acc 44497%num store)) ->phase_facts store.
Proof. move=>State Prefix. split;first by move=>Other;rewrite State in Other;discriminate Other.
 split;first by move=>_. move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_four store:Store.acc 44509%num store=from_nat 3 4 ->Store.acc 44518%num store=ones 64 ->phase_facts store.
Proof. move=>State Quotient. split;first by move=>Other;rewrite State in Other;discriminate Other.
 split;first by move=>Other;rewrite State in Other;discriminate Other. by move=>_. Qed.
Theorem history_zero_quotient choices k states tokens stores current:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req,
 current=Some req ->MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=0%Z ->phase_facts(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>previous nextinputs now req At Zero.
 - discriminate At.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 now).
   have Original:=MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k s0 tokens stores current Past.
   have[s[Bound[State Occupied]]]:=MDUDividerRequestValidity.MDUDividerRequestValidity.history_phase choices k s0 tokens stores current Past older i0 v0.
   have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control v0 s Bound State.
   have GlobalReset:Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::reset] by rewrite -(MDUDividerResetControl.MDUDividerResetControl.actual_reset v0)Reset.
   unfold MDUDividerRequestGhost.MDUDividerRequestGhost.advance in At. rewrite GlobalReset New Out in At.
   destruct reset;first discriminate At.
   have StateNext:Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=from_nat 3(MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal).
   { by rewrite(MDUDividerStateRegister.MDUDividerStateRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
     -(MDUDividerStateRegister.MDUDividerStateRegister.actual_next v0)Next. }
   destruct s as[|[|[|[|[|s]]]]];try discriminate Bound.
   + destruct valid.
     * apply phase_one. exact StateNext.
     * change(current=Some req)in At. rewrite At in Occupied. discriminate Occupied.
   + change(current=Some req)in At.
     have PortZero:Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=zeros 64.
     { exact(proj1(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor_zero_port choices k s0 tokens stores current older i0 v0 req Past At)Zero). }
     have CounterNext:Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=zeros 6.
     { by rewrite(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
       -(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_next v0)
       (MDUDividerCounterDriver.MDUDividerCounterDriver.zero_divisor_next v0 State PortZero). }
     exact(phase_two _ StateNext CounterNext).
   + change(current=Some req)in At.
     have[OldCounter Rest]:=IH older i0 v0 req At Zero.
     have CounterZero:=OldCounter State.
     have CounterNext:=MDUDividerCounterHold.MDUDividerCounterHold.shift_transition choices k older i0 s0 i1 s1 tokens stores v0 v1 Original State.
     rewrite Reset CounterZero in CounterNext.
     apply(phase_three _ StateNext). by rewrite CounterNext to_nat_zeros low0.
   + change(current=Some req)in At.
     have[_[OldPrefix Rest]]:=IH older i0 v0 req At Zero.
     have Prefix:=OldPrefix State.
     set count:=to_nat(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
     have CountBound:count<64 by exact(MDUDividerCounterWidth.MDUDividerCounterWidth.count_bound choices k s0 tokens stores older i0 v0 Original).
     have Width:=MDUDividerCounterWidth.MDUDividerCounterWidth.history_width choices k s0 tokens stores Original older i0 v0.
     have Saved:=from_nat_to_nat(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)). rewrite Width in Saved.
     have Word:Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=from_nat 6 count by exact(Logic.eq_sym Saved).
     have PortZero:=proj1(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor_zero_port choices k s0 tokens stores current older i0 v0 req Past At)Zero.
     have DivisorZero:=proj2(MDUDividerRequestZero.MDUDividerRequestZero.divisor_zero_iff choices k s0 tokens stores current older i0 v0 req Past At)PortZero.
     have NextPrefix:=MDUDividerZeroStep.MDUDividerZeroStep.actual_prefix_step choices k older i0 s0 i1 s1 tokens stores v0 v1 count Original State DivisorZero CountBound Prefix.
     have Terminal:=MDUDividerZeroStep.MDUDividerZeroStep.terminal_from_nat v0 count CountBound Word.
     rewrite Terminal in Term.
     have TerminalEqual:(count==63)=terminal by exact(f_equal(fun word:bits=>head false word)Term).
     destruct terminal.
     * have CountEqual:count=63 by apply/eqP;exact TerminalEqual.
       rewrite CountEqual in NextPrefix.
       apply(phase_four _ StateNext).
       have LowWidth:size(Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))= 64 by rewrite(proj2(MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts v1))size_extract.
       by rewrite -{1}LowWidth low_size in NextPrefix.
     * have NotLast:count<>63.
       { move=>Same. rewrite Same eqxx in TerminalEqual. discriminate TerminalEqual. }
       have Small:Nat.lt count 64 by exact(elimT ltP CountBound).
       have NextBound:count.+1<64 by apply/ltP;lia.
       have ResetOff:is_zero(Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true by rewrite Reset.
       have CounterNext:=MDUDividerZeroStep.MDUDividerZeroStep.counter_step choices _ _ _ _ _ _ _ v0 v1 count State ResetOff CountBound Word.
       apply(phase_three _ StateNext).
       by rewrite CounterNext(@to_nat_from_nat_bounded 6 count.+1 NextBound).
   + discriminate At.
Qed.
Theorem zero_output_quotient choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=0%Z ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ones 64.
Proof.
 move=>Ghost Current Zero Output.
 have[_[_ Finish]]:=history_zero_quotient choices k states tokens stores current Ghost previous inputs view req Current Zero.
 apply Finish. exact(MDUDividerStateHistory.MDUDividerStateHistory.output_active_finish choices k states tokens stores previous inputs view(MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k states tokens stores current Ghost)Output).
Qed.
Print Assumptions history_zero_quotient.
Print Assumptions zero_output_quotient.
End MDUDividerZeroQuotientHistory.
