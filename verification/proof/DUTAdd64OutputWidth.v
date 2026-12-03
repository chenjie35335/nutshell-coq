From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64CombinedEvaluation DUTAdd64Connections.
Theorem actual_alu_output_width choices phase previous inputs resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs resetting = Some states ->
 exists state, OX_C.state_at [::] states = Some state /\
 size (Store.acc (41695%num) (OX_C.current_values state)) = 64%nat.
Proof.
 move=> Run.
 have [state [types [Root [Output [Typ Rest]]]]]:=
 add64_evaluation_with_selection choices phase previous inputs resetting states Run.
 exists state. split; first exact Root.
 exact (add64_connection_width choices phase [::] types (OX_C.current_values state) _ _ _ Output Typ).
Qed.
Print Assumptions actual_alu_output_width.
