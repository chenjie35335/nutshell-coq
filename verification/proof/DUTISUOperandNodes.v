From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.



Strategy -100 [nut_initial_known nut_pending].
Definition dut_isu_operand_positions : seq nat := [::16298;16299;16300;16301;16302;16345;16227;16228;16229;16223;16230;16224;16225;16226;16243;16244;16346;16349;16235;16236;16237;16238;16247;16248;16249;16303;16304;16347;16350;16305;16306;16307;16308;16309;16310;16311;16312;16313;16314;16315;16316;16317;16318;16319;16320;16321;16322;16323;16324;16325;16326;16327;16328;16329;16330;16331;16332;16333;16334;16335;16336;16337;16338;16339;16340;16341;16342;16343;16344;16348;16351;16576;16352;16395;16231;16232;16233;16234;16245;16246;16396;16399;16239;16240;16241;16242;16250;16251;16252;16353;16354;16397;16400;16355;16356;16357;16358;16359;16360;16361;16362;16363;16364;16365;16366;16367;16368;16369;16370;16371;16372;16373;16374;16375;16376;16377;16378;16379;16380;16381;16382;16383;16384;16385;16386;16387;16388;16389;16390;16391;16392;16393;16394;16398;16401;16577].
Definition dut_isu_operand_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16298;lo_module_0_stmt_16299;lo_module_0_stmt_16300;lo_module_0_stmt_16301;lo_module_0_stmt_16302;lo_module_0_stmt_16345;lo_module_0_stmt_16227;lo_module_0_stmt_16228;lo_module_0_stmt_16229;lo_module_0_stmt_16223;lo_module_0_stmt_16230;lo_module_0_stmt_16224;lo_module_0_stmt_16225;lo_module_0_stmt_16226;lo_module_0_stmt_16243;lo_module_0_stmt_16244;lo_module_0_stmt_16346;lo_module_0_stmt_16349;lo_module_0_stmt_16235;lo_module_0_stmt_16236;lo_module_0_stmt_16237;lo_module_0_stmt_16238;lo_module_0_stmt_16247;lo_module_0_stmt_16248;lo_module_0_stmt_16249;lo_module_0_stmt_16303;lo_module_0_stmt_16304;lo_module_0_stmt_16347;lo_module_0_stmt_16350;lo_module_0_stmt_16305;lo_module_0_stmt_16306;lo_module_0_stmt_16307;lo_module_0_stmt_16308;lo_module_0_stmt_16309;lo_module_0_stmt_16310;lo_module_0_stmt_16311;lo_module_0_stmt_16312;lo_module_0_stmt_16313;lo_module_0_stmt_16314;lo_module_0_stmt_16315;lo_module_0_stmt_16316;lo_module_0_stmt_16317;lo_module_0_stmt_16318;lo_module_0_stmt_16319;lo_module_0_stmt_16320;lo_module_0_stmt_16321;lo_module_0_stmt_16322;lo_module_0_stmt_16323;lo_module_0_stmt_16324;lo_module_0_stmt_16325;lo_module_0_stmt_16326;lo_module_0_stmt_16327;lo_module_0_stmt_16328;lo_module_0_stmt_16329;lo_module_0_stmt_16330;lo_module_0_stmt_16331;lo_module_0_stmt_16332;lo_module_0_stmt_16333;lo_module_0_stmt_16334;lo_module_0_stmt_16335;lo_module_0_stmt_16336;lo_module_0_stmt_16337;lo_module_0_stmt_16338;lo_module_0_stmt_16339;lo_module_0_stmt_16340;lo_module_0_stmt_16341;lo_module_0_stmt_16342;lo_module_0_stmt_16343;lo_module_0_stmt_16344;lo_module_0_stmt_16348;lo_module_0_stmt_16351;lo_module_0_stmt_16576;lo_module_0_stmt_16352;lo_module_0_stmt_16395;lo_module_0_stmt_16231;lo_module_0_stmt_16232;lo_module_0_stmt_16233;lo_module_0_stmt_16234;lo_module_0_stmt_16245;lo_module_0_stmt_16246;lo_module_0_stmt_16396;lo_module_0_stmt_16399;lo_module_0_stmt_16239;lo_module_0_stmt_16240;lo_module_0_stmt_16241;lo_module_0_stmt_16242;lo_module_0_stmt_16250;lo_module_0_stmt_16251;lo_module_0_stmt_16252;lo_module_0_stmt_16353;lo_module_0_stmt_16354;lo_module_0_stmt_16397;lo_module_0_stmt_16400;lo_module_0_stmt_16355;lo_module_0_stmt_16356;lo_module_0_stmt_16357;lo_module_0_stmt_16358;lo_module_0_stmt_16359;lo_module_0_stmt_16360;lo_module_0_stmt_16361;lo_module_0_stmt_16362;lo_module_0_stmt_16363;lo_module_0_stmt_16364;lo_module_0_stmt_16365;lo_module_0_stmt_16366;lo_module_0_stmt_16367;lo_module_0_stmt_16368;lo_module_0_stmt_16369;lo_module_0_stmt_16370;lo_module_0_stmt_16371;lo_module_0_stmt_16372;lo_module_0_stmt_16373;lo_module_0_stmt_16374;lo_module_0_stmt_16375;lo_module_0_stmt_16376;lo_module_0_stmt_16377;lo_module_0_stmt_16378;lo_module_0_stmt_16379;lo_module_0_stmt_16380;lo_module_0_stmt_16381;lo_module_0_stmt_16382;lo_module_0_stmt_16383;lo_module_0_stmt_16384;lo_module_0_stmt_16385;lo_module_0_stmt_16386;lo_module_0_stmt_16387;lo_module_0_stmt_16388;lo_module_0_stmt_16389;lo_module_0_stmt_16390;lo_module_0_stmt_16391;lo_module_0_stmt_16392;lo_module_0_stmt_16393;lo_module_0_stmt_16394;lo_module_0_stmt_16398;lo_module_0_stmt_16401;lo_module_0_stmt_16577].
Lemma dut_isu_operand_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) dut_isu_operand_positions = dut_isu_operand_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_isu_operand_bounds :
 all (fun i => i < size lo_module_0_stmts) dut_isu_operand_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_isu_operand_member statement :
 List.In statement dut_isu_operand_statements -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- dut_isu_operand_slice. apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat
 (fun i => i < size lo_module_0_stmts) dut_isu_operand_positions i dut_isu_operand_bounds Member).
Qed.
Lemma dut_isu_operand_node statement :
 List.In statement dut_isu_operand_statements -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [dut_isu_operand_statements].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Definition dut_isu_operand_equations choices phase types store :=
 List.Forall (dut_add64_node_equation choices phase [::] types store) dut_isu_operand_statements.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids.
Theorem dut_isu_operand_evaluation choices phase previous sample resetting states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 dut_isu_operand_equations choices phase types (firrtl.LoCircuit.LoCircuit.current_values state).
Proof.
 move=> Run.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
 nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [state [types [Root Equations]]] :=
 firrtl.LoFormalSnapshots.LoFormalSnapshots.eval_module_node_equations choices phase 1 [::lo_module_0] (N.of_nat 0)
 [::] previous sample resetting states lo_module_0_ports lo_module_0_stmts
 nutcore_top_lookup Run nut_pending_targets_nodup Disjoint.
 exists state,types. split; first exact Root.
 unfold dut_isu_operand_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := dut_isu_operand_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (dut_isu_operand_member _ Member).
Qed.
Print Assumptions dut_isu_operand_evaluation.
