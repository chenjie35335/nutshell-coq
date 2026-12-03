From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Types DUTAdd64TypedEvaluation LoRunObservation.
Module ARC := LoCircuit.LoCircuit.
Module ARR := LoFormalCircuit.LoFormalCircuit.
Definition add64_observation (states : ARC.circuit_state) : Prop :=
 exists state, ARC.state_at [::] states = Some state /\
 (Store.acc (41617%num) (ARC.current_values state) = from_nat 7 64 ->
 to_Zpos (low 64 (Store.acc (45791%num) (ARC.current_values state))) =
 ((to_Zpos (Store.acc (41619%num) (ARC.current_values state)) +
   to_Zpos (Store.acc (41618%num) (ARC.current_values state))) mod 2 ^ 64)%Z).
Theorem add64_successful_evaluation choices phase previous sample resetting states :
 ARR.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 add64_observation states.
Proof.
 move=> Run.
 have [state [types [Root [Equations [Types [LeftSize RightSize]]]]]] :=
 add64_evaluation_typed_equations choices phase previous sample resetting states Run.
 exists state. split; first exact Root. move=> Selected.
 have FuncType : TE.vtyp (41617%num) types = Fuint 7.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have LeftType : TE.vtyp (41619%num) types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have RightType : TE.vtyp (41618%num) types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have [_ [_ Sum]] := dut_add64_adder_contract choices phase [::] types (ARC.current_values state)
 _ _ Equations FuncType LeftType RightType Selected (Logic.eq_refl _) (Logic.eq_refl _) LeftSize RightSize.
 exact Sum.
Qed.
Theorem add64_successful_run choices inputs result :
 generated_lo_run choices inputs = Some result -> add64_observation (ARC.final_state result).
Proof.
 move=> Run. eapply (successful_run_observation choices (0%num) [::lo_module_0] inputs result
 (fun _ states => add64_observation states)); [|exact Run].
 move=> phase previous sample resetting states Evaluation.
 exact (add64_successful_evaluation choices phase previous sample resetting states Evaluation).
Qed.
Print Assumptions add64_successful_run.
