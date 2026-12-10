From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerReceiptInitializeStep MDUDividerSkipInitialization MDUDividerZeroStep MDUDividerRequestValidity.
Module MDUDividerReceiptInvariant.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module S:=MDUDividerReceiptSkip.MDUDividerReceiptSkip.
Module I:=MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.
Module C:=MDUDividerReceiptComputeStep.MDUDividerReceiptComputeStep.
Module O:=MDUDividerPackedObservation.MDUDividerPackedObservation.
Module ZS:=MDUDividerZeroStep.MDUDividerZeroStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition phase_facts req store:Prop:=
 (Store.acc 44509%num store=from_nat 3 2 ->to_Zpos(Store.acc 44497%num store)=S.skip req) /\
 (Store.acc 44509%num store=from_nat 3 3 ->exists quotient,
  I.invariant(A.dividend req)(A.divisor req)(S.skip req)
   (to_Zpos(Store.acc 44497%num store))(to_Zpos(Store.acc 44507%num store))quotient) /\
 (Store.acc 44509%num store=from_nat 3 4 ->exists quotient,
  I.invariant(A.dividend req)(A.divisor req)(S.skip req)64(to_Zpos(Store.acc 44507%num store))quotient).
Lemma phase_one req store:Store.acc 44509%num store=from_nat 3 1 ->phase_facts req store.
Proof. move=>State. unfold phase_facts. repeat split;move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_two req store:Store.acc 44509%num store=from_nat 3 2 ->
 to_Zpos(Store.acc 44497%num store)=S.skip req ->phase_facts req store.
Proof. move=>State Counter. split;first by move=>_. split;move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_three req store:Store.acc 44509%num store=from_nat 3 3 ->
 (exists quotient,I.invariant(A.dividend req)(A.divisor req)(S.skip req)(to_Zpos(Store.acc 44497%num store))(to_Zpos(Store.acc 44507%num store))quotient) ->phase_facts req store.
Proof. move=>State Inv. split;first by move=>Other;rewrite State in Other;discriminate Other.
 split;first by move=>_. move=>Other;rewrite State in Other;discriminate Other. Qed.
Lemma phase_four req store:Store.acc 44509%num store=from_nat 3 4 ->
 (exists quotient,I.invariant(A.dividend req)(A.divisor req)(S.skip req)64(to_Zpos(Store.acc 44507%num store))quotient) ->phase_facts req store.
Proof. move=>State Inv. split;first by move=>Other;rewrite State in Other;discriminate Other.
 split;first by move=>Other;rewrite State in Other;discriminate Other. by move=>_. Qed.
(* The single History induction below supplies every numerical phase fact.
   No caller invariant, owner equality, no-reset/no-flush run restriction, or
   independently chosen past execution is used. Zero is handled separately. *)
Theorem history_nonzero_invariant choices k states tokens stores current:
 G.history choices k states tokens stores current ->
 forall previous inputs(view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req,
 current=Some req ->(0<A.divisor req)%Z ->phase_facts req(L.lane_store view).
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>previous nextinputs now req At Positive.
 - discriminate At.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 now).
   have Original:=G.projects choices k s0 tokens stores current Past.
   have[s[Bound[State Occupied]]]:=MDUDividerRequestValidity.MDUDividerRequestValidity.history_phase choices k s0 tokens stores current Past older i0 v0.
   have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control v0 s Bound State.
   have GlobalReset:Store.acc 1297%num(L.lane_store v0)=[::reset]by rewrite -(MDUDividerResetControl.MDUDividerResetControl.actual_reset v0)Reset.
   have Survival:=At.
   unfold G.advance in At. rewrite GlobalReset New Out in At.
   destruct reset;first discriminate At.
   have StateNext:Store.acc 44509%num(L.lane_store v1)=from_nat 3(MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal).
   { by rewrite(MDUDividerStateRegister.MDUDividerStateRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
     -(MDUDividerStateRegister.MDUDividerStateRegister.actual_next v0)Next. }
   destruct s as[|[|[|[|[|s]]]]];try discriminate Bound.
   + destruct valid.
     * exact(phase_one _ _ StateNext).
     * change(current=Some req)in At. rewrite At in Occupied. discriminate Occupied.
   + change(current=Some req)in At.
     have PortBit:(Store.acc 44388%num(L.lane_store v0)==zeros 64)=false.
     { case E:(Store.acc 44388%num(L.lane_store v0)==zeros 64);last reflexivity.
       have PortZero:Store.acc 44388%num(L.lane_store v0)=zeros 64 by apply/eqP;exact E.
       have Zero:=(proj2(A.divisor_zero_port choices k s0 tokens stores current older i0 v0 req Past At))PortZero. lia. }
     have[reset0[R0 Counter]]:=MDUDividerSkipInitialization.MDUDividerSkipInitialization.state1_next_value choices k s0 tokens stores older i0 v0 Original State.
     have Same:[::reset0]=[::false]by rewrite -R0 Reset.
     have Off:reset0=false by exact(f_equal(fun word:bits=>head false word)Same).
     rewrite Off PortBit in Counter.
     have CounterNext:to_Zpos(Store.acc 44497%num(L.lane_store v1))=S.skip req.
     { rewrite(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
       -(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_next v0)Counter.
       have[LA LB]:=S.current_logs choices k s0 tokens stores current older i0 v0 req Past At.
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
     have More:=to_Zpos_bounded(Store.acc 44497%num(L.lane_store v0)). rewrite CW in More.
     change(to_Zpos(Store.acc 44497%num(L.lane_store v0))<64)%Z in More.
     have NextInv:=C.preserve choices k older i0 s0 i1 s1 tokens stores current v0 v1 req _ quotient Past At State Inv More.
     set count:=to_nat(Store.acc 44497%num(L.lane_store v0)).
     have CountBound:count<64 by exact(MDUDividerCounterWidth.MDUDividerCounterWidth.count_bound choices k s0 tokens stores older i0 v0 Original).
     have Saved:=from_nat_to_nat(Store.acc 44497%num(L.lane_store v0)). rewrite CW in Saved.
     have Word:Store.acc 44497%num(L.lane_store v0)=from_nat 6 count by exact(Logic.eq_sym Saved).
     have CounterValue:to_Zpos(Store.acc 44497%num(L.lane_store v0))=Z.of_nat count by rewrite to_Zpos_nat.
     have Terminal:=ZS.terminal_from_nat v0 count CountBound Word.
     rewrite Terminal in Term.
     have TerminalEqual:(count==63)=terminal by exact(f_equal(fun word:bits=>head false word)Term).
     destruct terminal.
     * have CountEqual:count=63 by apply/eqP;exact TerminalEqual.
       rewrite CounterValue CountEqual in NextInv.
       apply(phase_four _ _ StateNext).
       exists(I.next_quotient(A.divisor req)(to_Zpos(Store.acc 44507%num(L.lane_store v0)))quotient).
       exact NextInv.
     * have NotLast:count<>63.
       { move=>Same. rewrite Same eqxx in TerminalEqual. discriminate TerminalEqual. }
       have Small:Nat.lt count 64 by exact(elimT ltP CountBound).
       have NextBound:count.+1<64 by apply/ltP;lia.
       have ResetOff:is_zero(Store.acc 44393%num(L.lane_store v0))=true by rewrite Reset.
       have CounterNext:=ZS.counter_step choices _ _ _ _ _ _ _ v0 v1 count State ResetOff CountBound Word.
       have CounterZ:to_Zpos(Store.acc 44497%num(L.lane_store v1))=(to_Zpos(Store.acc 44497%num(L.lane_store v0))+1)%Z.
       { rewrite CounterNext !to_Zpos_nat(@to_nat_from_nat_bounded 6 count.+1 NextBound).
         change(Z.of_nat count.+1=(Z.of_nat count+1)%Z). by rewrite Nat2Z.inj_succ. }
       apply(phase_three _ _ StateNext).
       exists(I.next_quotient(A.divisor req)(to_Zpos(Store.acc 44507%num(L.lane_store v0)))quotient).
       by rewrite CounterZ.
   + discriminate At.
Qed.
Theorem output_magnitudes choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->(0<A.divisor req)%Z ->
 is_zero(Store.acc 44420%num(L.lane_store view))=false ->
 to_Zpos(Store.acc 44518%num(L.lane_store view))=(A.dividend req/A.divisor req)%Z /\
 to_Zpos(Store.acc 44515%num(L.lane_store view))=(A.dividend req mod A.divisor req)%Z.
Proof.
 move=>Ghost Current Positive Output.
 have History:=G.projects choices k states tokens stores current Ghost.
 have[_[_ Finish]]:=history_nonzero_invariant choices k states tokens stores current Ghost previous inputs view req Current Positive.
 have State:=MDUDividerStateHistory.MDUDividerStateHistory.output_active_finish choices k states tokens stores previous inputs view History Output.
 have[quotient Inv]:=Finish State.
 have[Quotient[Remainder Low]]:=I.finish _ _ _ _ _ Inv.
 have[HighValue[LowValue Packed]]:=O.actual_parts choices k states tokens stores previous inputs view History.
 split.
 - by rewrite LowValue Low Quotient.
 - rewrite(O.remainder_value view)HighValue. exact Remainder.
Qed.
Print Assumptions history_nonzero_invariant.
Print Assumptions output_magnitudes.
End MDUDividerReceiptInvariant.
