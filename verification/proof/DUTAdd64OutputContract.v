From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Types DUTAdd64CombinedEvaluation DUTAdd64MuxChain DUTAdd64Output DUTAdd64SelectionEvaluation DUTAdd64TypeSelectionBridge DUTAdd64SelectionTypes LoRunObservation.


Definition add64_output_observation (states : firrtl.LoCircuit.LoCircuit.circuit_state) : Prop :=
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 (Store.acc (41617%num) (firrtl.LoCircuit.LoCircuit.current_values state) = from_nat 7 64 ->
 to_Zpos (Store.acc (41695%num) (firrtl.LoCircuit.LoCircuit.current_values state)) =
 ((to_Zpos (Store.acc (41619%num) (firrtl.LoCircuit.LoCircuit.current_values state)) +
   to_Zpos (Store.acc (41618%num) (firrtl.LoCircuit.LoCircuit.current_values state))) mod 2 ^ 64)%Z).
Theorem add64_output_successful_evaluation choices phase previous sample resetting states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 add64_output_observation states.
Proof.
 move=> Run.
 have [state [types [Root [Output [OutputType [Required [Selection [Equations [Types [LeftSize RightSize]]]]]]]]]] :=
 add64_evaluation_with_selection choices phase previous sample resetting states Run.
 exists state. split; first exact Root. move=> Selected.
 have FuncType : TE.vtyp (41617%num) types = Fuint 7.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have LeftType : TE.vtyp (41619%num) types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have RightType : TE.vtyp (41618%num) types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have [_ [Adder Sum]] := dut_add64_adder_contract choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state)
 _ _ Equations FuncType LeftType RightType Selected (Logic.eq_refl _) (Logic.eq_refl _) LeftSize RightSize.

 have AdderSize : size (Store.acc (45791%num) (firrtl.LoCircuit.LoCircuit.current_values state)) = 65%nat.
 { by rewrite Adder firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_addB_ext LeftSize RightSize. }
 destruct Required as [L0 [L1 [L2 [L3 [L4 [L5 [L6 [L7 [L8 [L9 [R0 [R1 [R2 [R3 [R4 [R5 [R6 [R7 [R8 [R9 OpcodeType]]]]]]]]]]]]]]]]]]]].
 have E17040 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17040.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17042 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17042.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17044 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17044.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17046 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17046.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17048 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17048.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17050 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17050.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17052 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17052.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17054 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17054.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17061 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17061.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17139 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17139.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17028 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17028.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17055 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17055.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17066 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17066.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17039 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17039.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17041 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17041.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17043 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17043.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17045 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17045.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17047 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17047.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17049 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17049.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17051 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17051.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17053 : dut_add64_node_equation choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) lo_module_0_stmt_17053.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have Mux := add64_selected_actual_mux_chain choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) FuncType OpcodeType Selected AdderSize
 L0 R0 E17040 L1 R1 E17042 L2 R2 E17044 L3 R3 E17046 L4 R4 E17048 L5 R5 E17050 L6 R6 E17052 L7 R7 E17054 L8 R8 E17061 L9 R9 E17139
 E17028 E17055 E17066 E17039 E17041 E17043 E17045 E17047 E17049 E17051 E17053.
 have Out := add64_output_low choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) Output OutputType.
 rewrite Out Mux. exact Sum.
Qed.
Print Assumptions add64_output_successful_evaluation.
