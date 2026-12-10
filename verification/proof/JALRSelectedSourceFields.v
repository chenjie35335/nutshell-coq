From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseImmediateI JALRInstructionClasses JALRCaptureFunctionFields JALRPatternBits DUTDecodedInstructionSources DUTRawDecodedImmediate.
Module JALRSelectedSourceFields.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module D:=JALRInstructionClasses.JALRInstructionClasses.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_source_fields:
 D.pattern(Store.acc 3388%num(A.lane_store view)) ->
 C.fit(Fuint 3)(Store.acc 3347%num(A.lane_store view))=from_nat 3 0 ->
 S.selected1 false(A.lane_store view)=C.fit(Fuint 5)(extract 19 15(R.instruction_word false(A.lane_store view))) /\
 S.selected2 false(A.lane_store view)=zeros 5.
Proof.
 move=>Pattern Unit.
 have[Clear _]:=JALRCaptureFunctionFields.JALRCaptureFunctionFields.fitted_input_fu_zero_branch_bit view Pattern Unit.
 have Class:=D.actual_class view false Pattern Clear.
 have Plain:=JALRPatternBits.JALRPatternBits.noncompressed false _ Pattern.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(S.class_tag false(A.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(S.class_tag false(A.lane_store view))=true by rewrite Class.
 unfold S.selected1,S.selected2. rewrite PC Imm Plain. split;first reflexivity. reflexivity.
Qed.
Theorem actual_immediate:
 D.pattern(Store.acc 3388%num(A.lane_store view)) ->
 C.fit(Fuint 3)(Store.acc 3347%num(A.lane_store view))=from_nat 3 0 ->
 Store.acc 3333%num(A.lane_store view)=sext 52(extract 31 20(R.instruction_word false(A.lane_store view))).
Proof.
 move=>Pattern Unit.
 have[Clear _]:=JALRCaptureFunctionFields.JALRCaptureFunctionFields.fitted_input_fu_zero_branch_bit view Pattern Unit.
 have Class:=D.actual_class view false Pattern Clear.
 have Plain:=JALRPatternBits.JALRPatternBits.noncompressed false _ Pattern.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 apply DUTBitwiseImmediateI.DUTBitwiseImmediateI.normal_i_lookup;[exact Class|exact Plain].
Qed.
End Actual.
Print Assumptions actual_immediate.
End JALRSelectedSourceFields.
