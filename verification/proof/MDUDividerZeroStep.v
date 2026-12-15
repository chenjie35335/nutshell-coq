From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerActualTransitions MDUDividerCounterDriver MDUDividerControlBindings ParameterizedRFTransitionCone.
Module MDUDividerZeroStep.




Lemma zero_enough high:size high= 65 ->leB(zeros 65)high=true.
Proof.
 move=>Width. have Same:size(zeros 65)=size high by rewrite size_zeros Width.
 rewrite(to_Zpos_leB_eqn Same)to_Zpos_zeros. apply Z.leb_le. exact(@to_Zpos_ge0 high).
Qed.
Lemma compute_zero_prefix high low_word count:
 size high= 65 ->size low_word= 64 ->count<64 ->low count low_word=ones count ->
 low count.+1(NutProof.MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word 64 high low_word(zeros 65))=ones count.+1.
Proof.
 move=>High Low Count Prefix.
 have Within:count<=64 by exact(leqW Count).
 have CatPrefix:forall tail,low count(low_word++tail)=low count low_word.
 { move=>tail. have Keep:=@low_size_cat 64 low_word tail Low.
   have Equal:=f_equal(low count)Keep. by rewrite(low_low _ Within)in Equal. }
 rewrite /NutProof.MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word /NutProof.MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.reduced_word(zero_enough high High).
 change(true::low count(low_word++low 64(subB high(zeros 65)))=true::ones count).
 by rewrite CatPrefix Prefix.
Qed.
Lemma increment_from_nat count:count<64 ->
 MDUDividerCounterDriver.MDUDividerCounterDriver.increment(from_nat 6 count)=from_nat 6 count.+1.
Proof.
 move=>Bound.
 do 64 (destruct count as[|count];[vm_compute;reflexivity|]).
 discriminate Bound.
Qed.
Theorem actual_prefix_step choices k older i0 s0 i1 s1 tokens stores
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)count:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=zeros 64 ->
 count<64 ->low count(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=ones count ->
 low count.+1(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=ones count.+1.
Proof.
 move=>History State Divisor Count Prefix.
 rewrite(proj2(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts after)) -(@low_as_extract 64 _ Logic.eq_refl)
 (MDUDividerActualTransitions.MDUDividerActualTransitions.compute_transition choices k older i0 s0 i1 s1 tokens stores before after History State)
 (low_low _ Count)Divisor zext_zero.
 apply compute_zero_prefix.
 - by rewrite(proj1(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts before))size_extract.
 - by rewrite(proj2(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts before))size_extract.
 - exact Count.
 - exact Prefix.
Qed.
Theorem terminal_from_nat {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)count:
 count<64 ->Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 6 count ->
 Store.acc 44542%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::count==63].
Proof.
 move=>Bound Word.
 have Typ:=MDUDividerCounterDriver.MDUDividerCounterDriver.field_type view 44497%num(Fuint 6)ltac:(cbn[MDUDividerCounterDriver.MDUDividerCounterDriver.fields List.In];tauto).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44542%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44497%num)(@Econst VarOrder.T(Fuint 6)(ones 6)))
 ltac:(apply MDUDividerControlBindings.MDUDividerControlBindings.pending;cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value.
 rewrite Word ?size_from_nat ?size_ones ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc 44542%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::from_nat 6 count==from_nat 6 63])in Value.
 have Compare:=@from_nat_bounded_eq count 63 6 Bound Logic.eq_refl.
 rewrite Value -Compare. by case(count==63).
Qed.
Theorem counter_step choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)count:
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 is_zero(Store.acc 44393%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 count<64 ->Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 6 count ->
 Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 6 count.+1.
Proof.
 move=>State Reset Bound Word.
 by rewrite(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_current choices _ _ _ _ _ _ _ before after)
 -(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_next before)
 (MDUDividerCounterDriver.MDUDividerCounterDriver.compute_increment_next before State)Reset Word(increment_from_nat count Bound).
Qed.
Print Assumptions terminal_from_nat.
Print Assumptions counter_step.
Print Assumptions zero_enough.
Print Assumptions compute_zero_prefix.
Print Assumptions increment_from_nat.
Print Assumptions actual_prefix_step.
End MDUDividerZeroStep.
