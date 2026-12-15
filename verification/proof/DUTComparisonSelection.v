From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Mux.
From NutProof Require DUTComparisonMuxHelpers DUTAdd64SelectionTypes.
Module DUTComparisonSelection.

Definition statements:seq DAC.stmt:=[::lo_module_0_stmt_17028;lo_module_0_stmt_17031;lo_module_0_stmt_17032;lo_module_0_stmt_17041;lo_module_0_stmt_17042;lo_module_0_stmt_17043;lo_module_0_stmt_17044;lo_module_0_stmt_17045;lo_module_0_stmt_17046;lo_module_0_stmt_17047;lo_module_0_stmt_17048;lo_module_0_stmt_17049;lo_module_0_stmt_17050;lo_module_0_stmt_17051;lo_module_0_stmt_17052;lo_module_0_stmt_17053;lo_module_0_stmt_17054;lo_module_0_stmt_17055;lo_module_0_stmt_17061;lo_module_0_stmt_17066;lo_module_0_stmt_17139].
Definition positions:seq nat:=[::17028;17031;17032;17041;17042;17043;17044;17045;17046;17047;17048;17049;17050;17051;17052;17053;17054;17055;17061;17066;17139].
Lemma actual_ast_slice:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Definition equations choices phase path te store:=List.Forall(dut_add64_node_equation choices phase path te store)statements.
Local Opaque lo_module_0_stmts DAC.pending DAC.type_env Store.acc.
Theorem selected_mux choices phase path te store opcode signed unsigned:
 List.In opcode[::2;3] ->TE.vtyp 41617%num te=Fuint 7 ->
 DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_required_types te ->
 TE.vtyp 45803%num te=Fuint 1 ->TE.vtyp 45801%num te=Fuint 1 ->
 Store.acc 41617%num store=from_nat 7 opcode ->
 Store.acc 45803%num store=[::signed] ->Store.acc 45801%num store=[::unsigned] ->
 equations choices phase path te store ->
 Store.acc 45568%num store=zext 1(zext 63[::if Nat.eqb opcode 2 then signed else unsigned]).
Proof.
 move=>Class FuncType Types SignedType UnsignedType Function Signed Unsigned Equations.
 destruct Types as[L0 [L1 [L2 [L3 [L4 [L5 [L6 [L7 [L8 [L9 [R0 [R1 [R2 [R3 [R4 [R5 [R6 [R7 [R8 [R9 OpcodeType]]]]]]]]]]]]]]]]]]]].
 have E17028:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17028.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17031:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17031.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17032:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17032.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17041:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17041.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17042:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17042.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17043:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17043.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17044:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17044.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17045:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17045.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17046:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17046.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17047:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17047.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17048:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17048.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17049:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17049.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17050:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17050.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17051:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17051.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17052:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17052.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17053:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17053.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17054:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17054.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17055:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17055.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17061:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17061.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17066:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17066.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17139:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17139.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have SignedData:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.cat_bit choices phase path te store 45837%num 45803%num signed E17031 SignedType Signed.
 have UnsignedData:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.cat_bit choices phase path te store 45834%num 45801%num unsigned E17032 UnsignedType Unsigned.
 have SignedSize:size(zext 63[::signed])=64 by rewrite size_zext.
 have UnsignedSize:size(zext 63[::unsigned])=64 by rewrite size_zext.
 have SignedWide:size(zext 1(zext 63[::signed]))=65 by rewrite size_zext SignedSize.
 have UnsignedWide:size(zext 1(zext 63[::unsigned]))=65 by rewrite size_zext UnsignedSize.
 destruct Class as[Is2|[Is3|Impossible]].
 - subst opcode. change(Store.acc 45568%num store=zext 1(zext 63[::signed])).
   have Opcode:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.function_slice choices phase path te store 45821%num 41617%num 3 0 2(from_nat 4 2)E17028 FuncType Function ltac:(vm_compute;reflexivity).
   have Word:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.function_slice choices phase path te store 45813%num 41617%num 5 5 2[::false]E17055 FuncType Function ltac:(vm_compute;reflexivity).
   have Branch:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.function_slice choices phase path te store 45637%num 41617%num 4 4 2[::false]E17066 FuncType Function ltac:(vm_compute;reflexivity).
   have C2:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45838%num 45821%num 2(from_nat 2 2)2 true E17041 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C3:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45835%num 45821%num 2(from_nat 2 3)2 false E17043 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C4:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45832%num 45821%num 3(from_nat 3 4)2 false E17045 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C5:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45830%num 45821%num 3(from_nat 3 5)2 false E17047 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C6:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45827%num 45821%num 3(from_nat 3 6)2 false E17049 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C7:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45824%num 45821%num 3(from_nat 3 7)2 false E17051 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C13:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45820%num 45821%num 4(from_nat 4 13)2 false E17053 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have Start:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.mux_true_64_65 choices phase path te store 45833%num 45838%num 45837%num 45836%num E17042 L1 R1 C2 ltac:(rewrite SignedData;exact SignedSize).
   rewrite SignedData in Start.
   have Step0:=add64_mux_false_64_65 choices phase path te store 45831%num 45835%num 45834%num 45833%num E17044 L2 R2 C3 ltac:(rewrite Start;exact SignedWide).
   rewrite Start in Step0.
   have Step1:=add64_mux_false_64_65 choices phase path te store 45828%num 45832%num 45810%num 45831%num E17046 L3 R3 C4 ltac:(rewrite Step0;exact SignedWide).
   rewrite Step0 in Step1.
   have Step2:=add64_mux_false_64_65 choices phase path te store 45825%num 45830%num 45829%num 45828%num E17048 L4 R4 C5 ltac:(rewrite Step1;exact SignedWide).
   rewrite Step1 in Step2.
   have Step3:=add64_mux_false_64_65 choices phase path te store 45822%num 45827%num 45826%num 45825%num E17050 L5 R5 C6 ltac:(rewrite Step2;exact SignedWide).
   rewrite Step2 in Step3.
   have Step4:=add64_mux_false_64_65 choices phase path te store 45818%num 45824%num 45823%num 45822%num E17052 L6 R6 C7 ltac:(rewrite Step3;exact SignedWide).
   rewrite Step3 in Step4.
   have Step5:=add64_mux_false_64_65 choices phase path te store 45811%num 45820%num 45819%num 45818%num E17054 L7 R7 C13 ltac:(rewrite Step4;exact SignedWide).
   rewrite Step4 in Step5.
   have Step6:=add64_mux_false_64_65 choices phase path te store 45741%num 45813%num 45812%num 45811%num E17061 L8 R8 Word ltac:(rewrite Step5;exact SignedWide).
   rewrite Step5 in Step6.
   have Step7:=add64_mux_false_64_65 choices phase path te store 45568%num 45637%num 45742%num 45741%num E17139 L9 R9 Branch ltac:(rewrite Step6;exact SignedWide).
   rewrite Step6 in Step7.
   exact Step7.
 - subst opcode. change(Store.acc 45568%num store=zext 1(zext 63[::unsigned])).
   have Opcode:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.function_slice choices phase path te store 45821%num 41617%num 3 0 3(from_nat 4 3)E17028 FuncType Function ltac:(vm_compute;reflexivity).
   have Word:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.function_slice choices phase path te store 45813%num 41617%num 5 5 3[::false]E17055 FuncType Function ltac:(vm_compute;reflexivity).
   have Branch:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.function_slice choices phase path te store 45637%num 41617%num 4 4 3[::false]E17066 FuncType Function ltac:(vm_compute;reflexivity).
   have C2:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45838%num 45821%num 2(from_nat 2 2)3 false E17041 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C3:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45835%num 45821%num 2(from_nat 2 3)3 true E17043 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C4:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45832%num 45821%num 3(from_nat 3 4)3 false E17045 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C5:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45830%num 45821%num 3(from_nat 3 5)3 false E17047 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C6:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45827%num 45821%num 3(from_nat 3 6)3 false E17049 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C7:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45824%num 45821%num 3(from_nat 3 7)3 false E17051 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C13:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.literal_eq choices phase path te store 45820%num 45821%num 4(from_nat 4 13)3 false E17053 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have Start:=NutProof.DUTComparisonMuxHelpers.DUTComparisonMuxHelpers.mux_true_64_65 choices phase path te store 45831%num 45835%num 45834%num 45833%num E17044 L2 R2 C3 ltac:(rewrite UnsignedData;exact UnsignedSize).
   rewrite UnsignedData in Start.
   have Step0:=add64_mux_false_64_65 choices phase path te store 45828%num 45832%num 45810%num 45831%num E17046 L3 R3 C4 ltac:(rewrite Start;exact UnsignedWide).
   rewrite Start in Step0.
   have Step1:=add64_mux_false_64_65 choices phase path te store 45825%num 45830%num 45829%num 45828%num E17048 L4 R4 C5 ltac:(rewrite Step0;exact UnsignedWide).
   rewrite Step0 in Step1.
   have Step2:=add64_mux_false_64_65 choices phase path te store 45822%num 45827%num 45826%num 45825%num E17050 L5 R5 C6 ltac:(rewrite Step1;exact UnsignedWide).
   rewrite Step1 in Step2.
   have Step3:=add64_mux_false_64_65 choices phase path te store 45818%num 45824%num 45823%num 45822%num E17052 L6 R6 C7 ltac:(rewrite Step2;exact UnsignedWide).
   rewrite Step2 in Step3.
   have Step4:=add64_mux_false_64_65 choices phase path te store 45811%num 45820%num 45819%num 45818%num E17054 L7 R7 C13 ltac:(rewrite Step3;exact UnsignedWide).
   rewrite Step3 in Step4.
   have Step5:=add64_mux_false_64_65 choices phase path te store 45741%num 45813%num 45812%num 45811%num E17061 L8 R8 Word ltac:(rewrite Step4;exact UnsignedWide).
   rewrite Step4 in Step5.
   have Step6:=add64_mux_false_64_65 choices phase path te store 45568%num 45637%num 45742%num 45741%num E17139 L9 R9 Branch ltac:(rewrite Step5;exact UnsignedWide).
   rewrite Step5 in Step6.
   exact Step6.
 - contradiction Impossible.
Qed.
End DUTComparisonSelection.
