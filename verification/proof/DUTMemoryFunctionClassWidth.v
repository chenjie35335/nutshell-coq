From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require DUTMemoryInstructionRowsBindings ReferenceMemoryInstructionRowsBindings DUTMemoryReportWidthMap.
Module DUTMemoryFunctionClassWidth.




Definition agrees d a b :=
 if firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(from_nat 7(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag d)))) == [::a;b]
 then NutProof.DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b == NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d else true.
Lemma table : all(fun d=>all(fun a=>all(fun b=>agrees d a b) [::false;true]) [::false;true]) NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bool_member (a:bool):List.In a [::false;true].
Proof. destruct a;cbn;tauto. Qed.
Lemma selected_function_width d a b : List.In d NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(from_nat 7(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag d))))=[::a;b] ->
 NutProof.DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b=NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d.
Proof.
 intros Member Packed.
 have Row:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ table Member.
 have First:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row (bool_member a).
 have Match:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ First (bool_member b).
 unfold agrees in Match. rewrite Packed eqxx in Match. exact/eqP.
Qed.
Print Assumptions selected_function_width.
End DUTMemoryFunctionClassWidth.
