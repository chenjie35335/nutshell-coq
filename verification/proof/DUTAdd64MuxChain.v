From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Mux DUTAdd64Selection DUTAdd64Comparisons.
(* Actual ADD output selection path. Frontier types and control values remain
   explicit obligations until connected to the successful evaluator snapshot. *)
Lemma add64_actual_mux_chain choices phase path te store :
 size (Store.acc (45791%num) store) = 65%nat ->
 TE.vtyp (45839%num) te = Fuint 64 ->
 TE.vtyp (45791%num) te = Fuint 65 ->
 Store.acc (45840%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17040 ->
 TE.vtyp (45837%num) te = Fuint 64 ->
 TE.vtyp (45836%num) te = Fuint 65 ->
 Store.acc (45838%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17042 ->
 TE.vtyp (45834%num) te = Fuint 64 ->
 TE.vtyp (45833%num) te = Fuint 65 ->
 Store.acc (45835%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17044 ->
 TE.vtyp (45810%num) te = Fuint 64 ->
 TE.vtyp (45831%num) te = Fuint 65 ->
 Store.acc (45832%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17046 ->
 TE.vtyp (45829%num) te = Fuint 64 ->
 TE.vtyp (45828%num) te = Fuint 65 ->
 Store.acc (45830%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17048 ->
 TE.vtyp (45826%num) te = Fuint 64 ->
 TE.vtyp (45825%num) te = Fuint 65 ->
 Store.acc (45827%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17050 ->
 TE.vtyp (45823%num) te = Fuint 64 ->
 TE.vtyp (45822%num) te = Fuint 65 ->
 Store.acc (45824%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17052 ->
 TE.vtyp (45819%num) te = Fuint 64 ->
 TE.vtyp (45818%num) te = Fuint 65 ->
 Store.acc (45820%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17054 ->
 TE.vtyp (45812%num) te = Fuint 64 ->
 TE.vtyp (45811%num) te = Fuint 65 ->
 Store.acc (45813%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17061 ->
 TE.vtyp (45742%num) te = Fuint 64 ->
 TE.vtyp (45741%num) te = Fuint 65 ->
 Store.acc (45637%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17139 ->
 Store.acc (45568%num) store = Store.acc (45791%num) store.
Proof.
 move=> Width L0 R0 C0 E0 L1 R1 C1 E1 L2 R2 C2 E2 L3 R3 C3 E3 L4 R4 C4 E4 L5 R5 C5 E5 L6 R6 C6 E6 L7 R7 C7 E7 L8 R8 C8 E8 L9 R9 C9 E9.
 have W0 : size (Store.acc (45791%num) store) = 65%nat.
  exact Width.
 have H0 := add64_mux_false_64_65 choices phase path te store (45836%num) (45840%num) (45839%num) (45791%num) E0 L0 R0 C0 W0.
 have W1 : size (Store.acc (45836%num) store) = 65%nat.
  rewrite H0. exact Width.
 have H1 := add64_mux_false_64_65 choices phase path te store (45833%num) (45838%num) (45837%num) (45836%num) E1 L1 R1 C1 W1.
 have W2 : size (Store.acc (45833%num) store) = 65%nat.
  rewrite H1 H0. exact Width.
 have H2 := add64_mux_false_64_65 choices phase path te store (45831%num) (45835%num) (45834%num) (45833%num) E2 L2 R2 C2 W2.
 have W3 : size (Store.acc (45831%num) store) = 65%nat.
  rewrite H2 H1 H0. exact Width.
 have H3 := add64_mux_false_64_65 choices phase path te store (45828%num) (45832%num) (45810%num) (45831%num) E3 L3 R3 C3 W3.
 have W4 : size (Store.acc (45828%num) store) = 65%nat.
  rewrite H3 H2 H1 H0. exact Width.
 have H4 := add64_mux_false_64_65 choices phase path te store (45825%num) (45830%num) (45829%num) (45828%num) E4 L4 R4 C4 W4.
 have W5 : size (Store.acc (45825%num) store) = 65%nat.
  rewrite H4 H3 H2 H1 H0. exact Width.
 have H5 := add64_mux_false_64_65 choices phase path te store (45822%num) (45827%num) (45826%num) (45825%num) E5 L5 R5 C5 W5.
 have W6 : size (Store.acc (45822%num) store) = 65%nat.
  rewrite H5 H4 H3 H2 H1 H0. exact Width.
 have H6 := add64_mux_false_64_65 choices phase path te store (45818%num) (45824%num) (45823%num) (45822%num) E6 L6 R6 C6 W6.
 have W7 : size (Store.acc (45818%num) store) = 65%nat.
  rewrite H6 H5 H4 H3 H2 H1 H0. exact Width.
 have H7 := add64_mux_false_64_65 choices phase path te store (45811%num) (45820%num) (45819%num) (45818%num) E7 L7 R7 C7 W7.
 have W8 : size (Store.acc (45811%num) store) = 65%nat.
  rewrite H7 H6 H5 H4 H3 H2 H1 H0. exact Width.
 have H8 := add64_mux_false_64_65 choices phase path te store (45741%num) (45813%num) (45812%num) (45811%num) E8 L8 R8 C8 W8.
 have W9 : size (Store.acc (45741%num) store) = 65%nat.
  rewrite H8 H7 H6 H5 H4 H3 H2 H1 H0. exact Width.
 have H9 := add64_mux_false_64_65 choices phase path te store (45568%num) (45637%num) (45742%num) (45741%num) E9 L9 R9 C9 W9.
 rewrite H9 H8 H7 H6 H5 H4 H3 H2 H1 H0. reflexivity.
Qed.
Print Assumptions add64_actual_mux_chain.

Lemma add64_selected_actual_mux_chain choices phase path te store :
 TE.vtyp (41617%num) te = Fuint 7 ->
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (41617%num) store = from_nat 7 64 ->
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
 have Opcode := add64_select_opcode choices phase path te store FuncType Selected OpEq.
 have C0 := add64_compare_1 choices phase path te store OpcodeType Opcode Comp0.
 have C1 := add64_compare_2 choices phase path te store OpcodeType Opcode Comp1.
 have C2 := add64_compare_3 choices phase path te store OpcodeType Opcode Comp2.
 have C3 := add64_compare_4 choices phase path te store OpcodeType Opcode Comp3.
 have C4 := add64_compare_5 choices phase path te store OpcodeType Opcode Comp4.
 have C5 := add64_compare_6 choices phase path te store OpcodeType Opcode Comp5.
 have C6 := add64_compare_7 choices phase path te store OpcodeType Opcode Comp6.
 have C7 := add64_compare_13 choices phase path te store OpcodeType Opcode Comp7.
 have C8 := add64_select_word choices phase path te store FuncType Selected WordEq.
 have C9 := add64_select_branch choices phase path te store FuncType Selected BranchEq.
 exact (add64_actual_mux_chain choices phase path te store Width L0 R0 C0 E0 L1 R1 C1 E1 L2 R2 C2 E2 L3 R3 C3 E3 L4 R4 C4 E4 L5 R5 C5 E5 L6 R6 C6 E6 L7 R7 C7 E7 L8 R8 C8 E8 L9 R9 C9 E9).
Qed.
Print Assumptions add64_selected_actual_mux_chain.
