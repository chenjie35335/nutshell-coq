From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceMSetPCFlagType ReferencePCSequentialCandidate ReferencePCInstructionLength ReferenceArchitecturalPCSelection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferencePCSequentialControl.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.statements List.In];tauto.
Inductive branch:=ResetPC|IdlePC|ExceptionPC|ExplicitSetPC|Sequential32|OtherLength.
Definition classify store:=
 if is_zero(Store.acc 8902%num store)then
 if is_zero(Store.acc 9772%num store)then IdlePC else
 if is_zero(Store.acc 14810%num store)then
 if is_zero(Store.acc 15246%num store)then
 if low 2(Store.acc 14936%num store)==ones 2 then Sequential32 else OtherLength
 else ExplicitSetPC else ExceptionPC else ResetPC.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_setpc_zero:
 is_zero(Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Zero.
 have Typ:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have [Q E]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 15246%num _ ltac:(member))Logic.eq_refl.
 rewrite <-Q in E. rewrite Typ in E.
 have Width:size(Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 case Word:(Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=>[|bit tail]in Zero Width |- *;first discriminate Width.
 destruct tail as[|x xs];last discriminate Width.
 destruct bit;first discriminate Zero;reflexivity.
Qed.
Theorem actual_sequential_selection:
 is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 low 64(Store.acc 14719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Clear FalseFlag.
 have TFlag:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have [_ Flag]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 15241%num _ ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Flag.
 cbn[LoFirrtl.type_of_fexpr]in Flag. rewrite TFlag FalseFlag in Flag.
 have FlagTrue:Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Flag.
 have T15240:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 15240%num ltac:(by left).
 have T15239:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 15239%num ltac:(right;left;reflexivity).
 have T14811:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 14811%num ltac:(right;right;left;reflexivity).
 have T14812:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow66 view 14812%num ltac:(by left).
 have Width:size(Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64.
 { rewrite ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_sequential_candidate size_low. reflexivity. }
 have [_ Candidate]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 14811%num _ ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Candidate. cbn[LoFirrtl.type_of_fexpr]in Candidate.
 rewrite T15240 T15239 FlagTrue in Candidate.
 rewrite zext0 in Candidate.
 change(Store.acc 14811%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Candidate.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Candidate.
 have [_ Root]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 14719%num _ ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Root. cbn[LoFirrtl.type_of_fexpr]in Root.
 rewrite T14812 T14811 Clear in Root.
 change(Store.acc 14719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 66)(zext 2(Store.acc 14811%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Root.
 rewrite Root Candidate NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (Logic.eq_refl true:64<=66)).
 by rewrite -{1}Width low_zext.
Qed.
Theorem sequential_facts:classify(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Sequential32 ->
 is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 2.
Proof.
 unfold classify. move=>Mode.
 case Reset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Mode;last discriminate Mode.
 case Idle:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Mode;first discriminate Mode.
 case Clear:(is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Mode;last discriminate Mode.
 case SetZero:(is_zero(Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Mode;last discriminate Mode.
 case Encoding:(low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==ones 2)in Mode;last discriminate Mode.
 exact(conj Reset(conj Idle(conj Clear(conj(actual_setpc_zero SetZero)(eqP Encoding))))).
Qed.
End Actual.
Theorem sequential_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 classify(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=Sequential32 ->
 Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))(from_nat 3 4)).
Proof.
 move=>Mode. have[Reset[Valid[Clear[Flag Encoding]]]]:=sequential_facts before Mode.
 rewrite(ReferenceArchitecturalPCSelection.ReferenceArchitecturalPCSelection.actual_pc_step choices p0 p1 older i0 s0 i1 s1 before after)Reset Valid
 (actual_sequential_selection before Clear Flag).
 exact(ReferencePCInstructionLength.ReferencePCInstructionLength.ordinary_encoding_candidate before Encoding).
Qed.
Print Assumptions sequential_two_views.
End ReferencePCSequentialControl.
