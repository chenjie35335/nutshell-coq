From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
  NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers
 TypeFlowCertificates X0ConnectionEquations OriginalX0Assertion
 ParameterizedRFTransitionCone.
From NutProof Require NutCoreValidIfTypeTable.
Module DUTTrapRedirectBindings.
Definition control_equation_positions := [::20190;19683;20191;20192;21394;21678;21681;21624;20189;19682;19309;19310;19311;19301;19307;19308;19312;19313;19314;19315;20154;20091;20187;20188].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20190;lo_module_0_stmt_19683;lo_module_0_stmt_20191;lo_module_0_stmt_20192;lo_module_0_stmt_21394;lo_module_0_stmt_21678;lo_module_0_stmt_21681;lo_module_0_stmt_21624;lo_module_0_stmt_20189;lo_module_0_stmt_19682;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_20154;lo_module_0_stmt_20091;lo_module_0_stmt_20187;lo_module_0_stmt_20188].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Definition targets : seq VarOrder.T := [::43244%num;43136%num;42680%num;43243%num;42044%num;41764%num;41762%num;41765%num;41775%num].
Definition frontier : seq(VarOrder.T*fgtyp) := [::(41543%num,Fuint 1);(41496%num,Fuint 1);(41764%num,Fuint 1);(41762%num,Fuint 1);(41765%num,Fuint 1)].
Definition checked_types := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)frontier|None=>false end.
Lemma canonical_types : checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20189;lo_module_0_stmt_20190;lo_module_0_stmt_19682;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_19683;lo_module_0_stmt_20154;lo_module_0_stmt_20091;lo_module_0_stmt_20187;lo_module_0_stmt_20188;lo_module_0_stmt_20191;lo_module_0_stmt_20192;lo_module_0_stmt_21678].
Lemma type_tags : all(fun st=>match st with Snode _ _=>true|_=>false end)type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included st : List.In st type_nodes -> List.In st control_equation_statements.
Proof. unfold type_nodes,control_equation_statements. cbn[List.In]. tauto. Qed.
Lemma type_flow : check_type_targets targets(Fuint 1)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions type_flow.
End DUTTrapRedirectBindings.
