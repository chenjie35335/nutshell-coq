From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.
Module AMC := LoCircuit.LoCircuit.
Module AMR := LoFormalCircuit.LoFormalCircuit.
Module AMS := LoFormalSnapshots.LoFormalSnapshots.
Strategy -100 [nut_initial_known nut_pending].
Definition reference_decode_positions : seq nat := [::22947;22948;22949;22950;22951;23159;23160;23161;23162;23163;23368;23369;23574;23575;23576;23577;23578;23783;23784;23790;23791;23794;23795;23798;23799;23802;23803;23806;23807;23810;23811;23830;23831;23835;23836;23840;23841;23845;23846;23850;23851;23855;23856;23860;23861;23865;23866;23870;23871;23875;23876;23880;23881;23885;23886;23890;23891;23895;23896;23897;23898;23899;23914;23915;23916;23917;23918;23919;23920;23921;23925;23926;23927;23928;23929;23930;23931;23932;23936;23937;23938;23939;23940;23941;23942;23943;23944;23945;23946;23962;23963;23964;23965;23966;23967;23968;23969;23970;23971;23976;23977;23978;23979;23980;23981;23982;23983;23984;23985;23986;23987;23988;23993;23994;23995;23996;23997;24002;24003;24004;24005;24006;24029;24030;24033;24034;24038;24039;24043;24044;24048;24049;24053;24054;24058;24059;24063;24064;24068;24069;24073;24074;24077;24078;24081;24082;24085;24086;24089;24090;24093;24094;24097;24098;24128;24129;24132;24133;24136;24137;24140;24141;24144;24145;24184;24185;24188;24189;24193;24194;24198;24199;24203;24204;24208;24209;24213;24214;24218;24219;24223;24224;24228;24229;24233;24234;24622;24623;24639;24640;24641;24642;24643;24644;24645;24646;24658;24659;24660;24661;24662;24663;24664;24665;24747;24748;24749;25010;25011;28926;28927;28928;28929;28930;28931;28932;28933;28934;28935;28936;28937;28938;28939;28940;28941;28942].
Definition reference_decode_statements : seq AMC.stmt := [::lo_module_0_stmt_22947;lo_module_0_stmt_22948;lo_module_0_stmt_22949;lo_module_0_stmt_22950;lo_module_0_stmt_22951;lo_module_0_stmt_23159;lo_module_0_stmt_23160;lo_module_0_stmt_23161;lo_module_0_stmt_23162;lo_module_0_stmt_23163;lo_module_0_stmt_23368;lo_module_0_stmt_23369;lo_module_0_stmt_23574;lo_module_0_stmt_23575;lo_module_0_stmt_23576;lo_module_0_stmt_23577;lo_module_0_stmt_23578;lo_module_0_stmt_23783;lo_module_0_stmt_23784;lo_module_0_stmt_23790;lo_module_0_stmt_23791;lo_module_0_stmt_23794;lo_module_0_stmt_23795;lo_module_0_stmt_23798;lo_module_0_stmt_23799;lo_module_0_stmt_23802;lo_module_0_stmt_23803;lo_module_0_stmt_23806;lo_module_0_stmt_23807;lo_module_0_stmt_23810;lo_module_0_stmt_23811;lo_module_0_stmt_23830;lo_module_0_stmt_23831;lo_module_0_stmt_23835;lo_module_0_stmt_23836;lo_module_0_stmt_23840;lo_module_0_stmt_23841;lo_module_0_stmt_23845;lo_module_0_stmt_23846;lo_module_0_stmt_23850;lo_module_0_stmt_23851;lo_module_0_stmt_23855;lo_module_0_stmt_23856;lo_module_0_stmt_23860;lo_module_0_stmt_23861;lo_module_0_stmt_23865;lo_module_0_stmt_23866;lo_module_0_stmt_23870;lo_module_0_stmt_23871;lo_module_0_stmt_23875;lo_module_0_stmt_23876;lo_module_0_stmt_23880;lo_module_0_stmt_23881;lo_module_0_stmt_23885;lo_module_0_stmt_23886;lo_module_0_stmt_23890;lo_module_0_stmt_23891;lo_module_0_stmt_23895;lo_module_0_stmt_23896;lo_module_0_stmt_23897;lo_module_0_stmt_23898;lo_module_0_stmt_23899;lo_module_0_stmt_23914;lo_module_0_stmt_23915;lo_module_0_stmt_23916;lo_module_0_stmt_23917;lo_module_0_stmt_23918;lo_module_0_stmt_23919;lo_module_0_stmt_23920;lo_module_0_stmt_23921;lo_module_0_stmt_23925;lo_module_0_stmt_23926;lo_module_0_stmt_23927;lo_module_0_stmt_23928;lo_module_0_stmt_23929;lo_module_0_stmt_23930;lo_module_0_stmt_23931;lo_module_0_stmt_23932;lo_module_0_stmt_23936;lo_module_0_stmt_23937;lo_module_0_stmt_23938;lo_module_0_stmt_23939;lo_module_0_stmt_23940;lo_module_0_stmt_23941;lo_module_0_stmt_23942;lo_module_0_stmt_23943;lo_module_0_stmt_23944;lo_module_0_stmt_23945;lo_module_0_stmt_23946;lo_module_0_stmt_23962;lo_module_0_stmt_23963;lo_module_0_stmt_23964;lo_module_0_stmt_23965;lo_module_0_stmt_23966;lo_module_0_stmt_23967;lo_module_0_stmt_23968;lo_module_0_stmt_23969;lo_module_0_stmt_23970;lo_module_0_stmt_23971;lo_module_0_stmt_23976;lo_module_0_stmt_23977;lo_module_0_stmt_23978;lo_module_0_stmt_23979;lo_module_0_stmt_23980;lo_module_0_stmt_23981;lo_module_0_stmt_23982;lo_module_0_stmt_23983;lo_module_0_stmt_23984;lo_module_0_stmt_23985;lo_module_0_stmt_23986;lo_module_0_stmt_23987;lo_module_0_stmt_23988;lo_module_0_stmt_23993;lo_module_0_stmt_23994;lo_module_0_stmt_23995;lo_module_0_stmt_23996;lo_module_0_stmt_23997;lo_module_0_stmt_24002;lo_module_0_stmt_24003;lo_module_0_stmt_24004;lo_module_0_stmt_24005;lo_module_0_stmt_24006;lo_module_0_stmt_24029;lo_module_0_stmt_24030;lo_module_0_stmt_24033;lo_module_0_stmt_24034;lo_module_0_stmt_24038;lo_module_0_stmt_24039;lo_module_0_stmt_24043;lo_module_0_stmt_24044;lo_module_0_stmt_24048;lo_module_0_stmt_24049;lo_module_0_stmt_24053;lo_module_0_stmt_24054;lo_module_0_stmt_24058;lo_module_0_stmt_24059;lo_module_0_stmt_24063;lo_module_0_stmt_24064;lo_module_0_stmt_24068;lo_module_0_stmt_24069;lo_module_0_stmt_24073;lo_module_0_stmt_24074;lo_module_0_stmt_24077;lo_module_0_stmt_24078;lo_module_0_stmt_24081;lo_module_0_stmt_24082;lo_module_0_stmt_24085;lo_module_0_stmt_24086;lo_module_0_stmt_24089;lo_module_0_stmt_24090;lo_module_0_stmt_24093;lo_module_0_stmt_24094;lo_module_0_stmt_24097;lo_module_0_stmt_24098;lo_module_0_stmt_24128;lo_module_0_stmt_24129;lo_module_0_stmt_24132;lo_module_0_stmt_24133;lo_module_0_stmt_24136;lo_module_0_stmt_24137;lo_module_0_stmt_24140;lo_module_0_stmt_24141;lo_module_0_stmt_24144;lo_module_0_stmt_24145;lo_module_0_stmt_24184;lo_module_0_stmt_24185;lo_module_0_stmt_24188;lo_module_0_stmt_24189;lo_module_0_stmt_24193;lo_module_0_stmt_24194;lo_module_0_stmt_24198;lo_module_0_stmt_24199;lo_module_0_stmt_24203;lo_module_0_stmt_24204;lo_module_0_stmt_24208;lo_module_0_stmt_24209;lo_module_0_stmt_24213;lo_module_0_stmt_24214;lo_module_0_stmt_24218;lo_module_0_stmt_24219;lo_module_0_stmt_24223;lo_module_0_stmt_24224;lo_module_0_stmt_24228;lo_module_0_stmt_24229;lo_module_0_stmt_24233;lo_module_0_stmt_24234;lo_module_0_stmt_24622;lo_module_0_stmt_24623;lo_module_0_stmt_24639;lo_module_0_stmt_24640;lo_module_0_stmt_24641;lo_module_0_stmt_24642;lo_module_0_stmt_24643;lo_module_0_stmt_24644;lo_module_0_stmt_24645;lo_module_0_stmt_24646;lo_module_0_stmt_24658;lo_module_0_stmt_24659;lo_module_0_stmt_24660;lo_module_0_stmt_24661;lo_module_0_stmt_24662;lo_module_0_stmt_24663;lo_module_0_stmt_24664;lo_module_0_stmt_24665;lo_module_0_stmt_24747;lo_module_0_stmt_24748;lo_module_0_stmt_24749;lo_module_0_stmt_25010;lo_module_0_stmt_25011;lo_module_0_stmt_28926;lo_module_0_stmt_28927;lo_module_0_stmt_28928;lo_module_0_stmt_28929;lo_module_0_stmt_28930;lo_module_0_stmt_28931;lo_module_0_stmt_28932;lo_module_0_stmt_28933;lo_module_0_stmt_28934;lo_module_0_stmt_28935;lo_module_0_stmt_28936;lo_module_0_stmt_28937;lo_module_0_stmt_28938;lo_module_0_stmt_28939;lo_module_0_stmt_28940;lo_module_0_stmt_28941;lo_module_0_stmt_28942].
Lemma reference_decode_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_decode_positions = reference_decode_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_decode_bounds :
 all (fun i => i < size lo_module_0_stmts) reference_decode_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_decode_member statement :
 List.In statement reference_decode_statements -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- reference_decode_slice. apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat
 (fun i => i < size lo_module_0_stmts) reference_decode_positions i reference_decode_bounds Member).
Qed.
Lemma reference_decode_node statement :
 List.In statement reference_decode_statements -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [reference_decode_statements].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Definition reference_decode_equations choices phase types store :=
 List.Forall (dut_add64_node_equation choices phase [::] types store) reference_decode_statements.
Local Opaque lo_module_0_stmts AMC.pending AMC.reg_ids.
Theorem reference_decode_evaluation choices phase previous sample resetting states :
 AMR.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, AMC.state_at [::] states = Some state /\
 reference_decode_equations choices phase types (AMC.current_values state).
Proof.
 move=> Run.
 have Valid : AMC.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
 nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [state [types [Root Equations]]] :=
 AMS.eval_module_node_equations choices phase 1 [::lo_module_0] (N.of_nat 0)
 [::] previous sample resetting states lo_module_0_ports lo_module_0_stmts
 nutcore_top_lookup Run nut_pending_targets_nodup Disjoint.
 exists state,types. split; first exact Root.
 unfold reference_decode_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := reference_decode_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (AMC.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (reference_decode_member _ Member).
Qed.
Print Assumptions reference_decode_evaluation.
