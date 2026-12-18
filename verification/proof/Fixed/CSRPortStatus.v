From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import CSRPortIRQPolicy CSRPortStatusShape CSRPortStatusPacked CSRPortStatusPorts CSRPortStatusTrace CSRPortStatusMasks CSRPortStatusPolicy CSRPortStatusIntent.
Module CSRPortStatusRelaxed.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow
 CSRPortStatusHistory CSRPortStatusPolicy CSRPortStatusLocal CSRPortStatusInstructions CSRIdPredicates.CSRIdPredicates.
Lemma port_type_9982 : abstract_node_types (9982%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_10014 : abstract_node_types (10014%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Definition wide s := facts s /\ CSRPortStatusPacked.shape s.
Definition layout old cmd := 
 match cmd with
 | Supervisor _ => high_clear old
 | ReturnS b => b = false /\ nth false old 17 = false
 | _ => True
 end.
Definition unchanged old cmd := layout old cmd /\ consistent old /\
 match cmd with
 | Machine req | Supervisor req => CSRPortIRQPolicy.unchanged (norm old) req
 | _ => False
 end.
Definition paired q v f wr :=
 (previous q f = wr /\
 match q,wr with Some x,Some cmd => layout (Store.acc v x) cmd | _,_ => True end) \/
 exists (prior:Store.t) cmd, q = Some prior /\ f prior = Some cmd /\
    unchanged (Store.acc v prior) cmd /\ wr = None.
Lemma correspondence q wr : CSRPortStatusPolicy.valid wide q ->
 paired q (76599%num) status_issue wr -> corresponds q (76599%num) status_issue wr.
Proof.
 move=> W [[Same K]|[prior [cmd [E [At [[L Rest] Unselected]]]]]].
 - left. split; first exact Same. destruct q,wr; try exact I.
   exact (conj (proj1 (proj2 W)) K).
 - subst q. right. exists prior,cmd.
   exact (conj Logic.eq_refl (conj At (conj (conj (conj (proj1 (proj2 W)) L) Rest) Unselected))).
Qed.
Definition corresponding q p s :=
 (control q p s /\ (selected s -> cold p = false)) /\
 paired q (76599%num) status_issue (status_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortStatusTrace.values older) (CSRPortStatusTrace.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Local Notation valid := (CSRPortStatusPolicy.valid wide).
Lemma project q p s :
 valid q -> wide s -> corresponding q p s -> CSRPortStatusTrace.matched q p s.
Proof.
 move=> A [[Operands Body] Width] [Reset P].
 split; first exact Reset.
 have L := correspondence q _ A P.
 have [_ R] := status_projection s Operands (Body Width).
 have M := effect wide q (76599%num) status_issue (status_reference s)
   CSRPortStatusPorts.sstatus_port (CSRPortStatusPorts.sstatus_write s) (Store.acc (21061%num) s) A L
   (fun x hx => proj1 (status_projection x (proj1 (proj1 hx)) (proj2 (proj1 hx) (proj2 hx)))) R.
 exact (conj M M).
Qed.

Definition checked states := good states /\ CSRPortStatusShape.sized states.
Lemma bridge older prev current :
 valid (CSRPortStatusTrace.values older) -> checked current -> source_gates older prev current ->
 CSRPortStatusTrace.gates older prev current.
Proof.
 unfold checked,good,CSRPortStatusShape.sized,source_gates,CSRPortStatusTrace.gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 move=> Previous [Now [Width _]] Gates. exact (project _ _ _ Previous (conj Now Width) Gates).
Qed.
Lemma good_values current : checked current -> valid (CSRPortStatusTrace.values (Some current)).
Proof.
 unfold checked,good,CSRPortStatusShape.sized,CSRPortStatusTrace.values.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 move=> [Now [Width _]]. exact (conj Now Width).
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortStatusTrace.values older) -> checked prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortStatusTrace.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good : checked next := conj (evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval)
     (CSRPortStatusShape.evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval (proj2 Before)).
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortStatusTrace.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good : checked state := conj (evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init)
     (CSRPortStatusShape.evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init I).
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_64_23_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_64_23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortStatusTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_64_23.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_23_enable lo_assert_23_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. left. exact Enabled. }
 have [H0 H1] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9982%num)
    port_type_9982).
 - change (Some (Store.acc (9982%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_64_23_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_48_39_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_48_39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortStatusTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_48_39.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_39_enable lo_assert_39_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. right. exact Enabled. }
 have [H0 H1] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10014%num)
    port_type_10014).
 - change (Some (Store.acc (10014%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_48_39_operands.

End CSRPortStatusRelaxed.
