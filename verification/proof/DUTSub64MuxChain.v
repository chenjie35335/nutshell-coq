From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Mux DUTAdd64MuxChain DUTSub64Selection DUTSub64Comparisons.
Lemma sub64_selected_actual_mux_chain choices phase path te store :
 TE.vtyp (41617%num) te = Fuint 7 ->
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (41617%num) store = from_nat 7 8 ->
 size (Store.acc (45791%num) store) = 65%nat ->
 TE.vtyp (45839%num) te = Fuint 64 ->
 TE.vtyp (45791%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17040 ->
 TE.vtyp (45837%num) te = Fuint 64 ->
 TE.vtyp (45836%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17042 ->
 TE.vtyp (45834%num) te = Fuint 64 ->
 TE.vtyp (45833%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17044 ->
 TE.vtyp (45810%num) te = Fuint 64 ->
 TE.vtyp (45831%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17046 ->
 TE.vtyp (45829%num) te = Fuint 64 ->
 TE.vtyp (45828%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17048 ->
 TE.vtyp (45826%num) te = Fuint 64 ->
 TE.vtyp (45825%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17050 ->
 TE.vtyp (45823%num) te = Fuint 64 ->
 TE.vtyp (45822%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17052 ->
 TE.vtyp (45819%num) te = Fuint 64 ->
 TE.vtyp (45818%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17054 ->
 TE.vtyp (45812%num) te = Fuint 64 ->
 TE.vtyp (45811%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17061 ->
 TE.vtyp (45742%num) te = Fuint 64 ->
 TE.vtyp (45741%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17139 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17028 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17055 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17066 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17039 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17041 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17043 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17045 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17047 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17049 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17051 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17053 ->
 Store.acc (45568%num) store = Store.acc (45791%num) store.
Proof.
 move=> FuncType OpcodeType Selected Width L0 R0 E0 L1 R1 E1 L2 R2 E2 L3 R3 E3 L4 R4 E4 L5 R5 E5 L6 R6 E6 L7 R7 E7 L8 R8 E8 L9 R9 E9 OpEq WordEq BranchEq Comp0 Comp1 Comp2 Comp3 Comp4 Comp5 Comp6 Comp7.
 have Opcode := sub64_select_opcode choices phase path te store FuncType Selected OpEq.
 have C0 := sub64_compare_1 choices phase path te store OpcodeType Opcode Comp0.
 have C1 := sub64_compare_2 choices phase path te store OpcodeType Opcode Comp1.
 have C2 := sub64_compare_3 choices phase path te store OpcodeType Opcode Comp2.
 have C3 := sub64_compare_4 choices phase path te store OpcodeType Opcode Comp3.
 have C4 := sub64_compare_5 choices phase path te store OpcodeType Opcode Comp4.
 have C5 := sub64_compare_6 choices phase path te store OpcodeType Opcode Comp5.
 have C6 := sub64_compare_7 choices phase path te store OpcodeType Opcode Comp6.
 have C7 := sub64_compare_13 choices phase path te store OpcodeType Opcode Comp7.
 have C8 := sub64_select_word choices phase path te store FuncType Selected WordEq.
 have C9 := sub64_select_branch choices phase path te store FuncType Selected BranchEq.
 exact (add64_actual_mux_chain choices phase path te store Width L0 R0 C0 E0 L1 R1 C1 E1 L2 R2 C2 E2 L3 R3 C3 E3 L4 R4 C4 E4 L5 R5 C5 E5 L6 R6 C6 E6 L7 R7 C7 E7 L8 R8 C8 E8 L9 R9 C9 E9).
Qed.
Print Assumptions sub64_selected_actual_mux_chain.
