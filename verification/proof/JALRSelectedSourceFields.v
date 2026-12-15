From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseImmediateI JALRInstructionClasses JALRCaptureFunctionFields JALRPatternBits DUTDecodedInstructionSources DUTRawDecodedImmediate.
Module JALRSelectedSourceFields.






Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_source_fields:
 NutProof.JALRInstructionClasses.JALRInstructionClasses.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 19 15(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Pattern Unit.
 have[Clear _]:=JALRCaptureFunctionFields.JALRCaptureFunctionFields.fitted_input_fu_zero_branch_bit view Pattern Unit.
 have Class:=NutProof.JALRInstructionClasses.JALRInstructionClasses.actual_class view false Pattern Clear.
 have Plain:=JALRPatternBits.JALRPatternBits.noncompressed false _ Pattern.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Class.
 unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1,NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2. rewrite PC Imm Plain. split;first reflexivity. reflexivity.
Qed.
Theorem actual_immediate:
 NutProof.JALRInstructionClasses.JALRInstructionClasses.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 Store.acc 3333%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(extract 31 20(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Pattern Unit.
 have[Clear _]:=JALRCaptureFunctionFields.JALRCaptureFunctionFields.fitted_input_fu_zero_branch_bit view Pattern Unit.
 have Class:=NutProof.JALRInstructionClasses.JALRInstructionClasses.actual_class view false Pattern Clear.
 have Plain:=JALRPatternBits.JALRPatternBits.noncompressed false _ Pattern.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 apply DUTBitwiseImmediateI.DUTBitwiseImmediateI.normal_i_lookup;[exact Class|exact Plain].
Qed.
End Actual.
Print Assumptions actual_immediate.
End JALRSelectedSourceFields.
