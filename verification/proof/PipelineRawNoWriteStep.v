From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTPhysicalWriteOrigin EffectiveWriteIntent EffectiveWriteIntentBindings WBUControlFields ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane ScoreboardCoverageBase.
Module PipelineRawNoWriteStep.
Theorem next_no_physical_write choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Raw.
 have Word:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write after.
 case Active:(~~is_zero(Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store after))&&~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))in Word;last exact Word.
 have Dest:=WBUControlFields.WBUControlFields.observed_dest after.
 have Size:size(Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=5.
 { rewrite Dest ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Encoding:Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5(to_nat(Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
 { symmetry. rewrite -Size. exact(from_nat_to_nat _). }
 have Resident:=DUTPhysicalWriteOrigin.DUTPhysicalWriteOrigin.next_write_resident choices p0 p1 older i0 s0 i1 s1 before after _ Word Encoding.
 destruct Resident as[Live[Wen RD]].
 have Typ:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type before 7963%num(Fuint 1)ltac:(cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto).
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection before 7963%num 7588%num 1 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)Typ.
 change(is_zero(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7588%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))=false)in Wen.
 rewrite -Alias Raw in Wen. discriminate Wen.
Qed.
Print Assumptions next_no_physical_write.
End PipelineRawNoWriteStep.
