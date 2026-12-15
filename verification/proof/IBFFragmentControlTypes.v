From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ActualSelectedNodeEquations ActualFlatEdgeView ActualRegisterLane.
Module IBFFragmentControlTypes.



Definition control_equation_positions := [::9805;9806;9807;9773;9774;9775;9777;9778;9779;9780;9781;9782;9783;9808;9809;9810;9784;9811;9961;9962;9736;9737;9738;9739;9740;9741;9742;9743;9744;9745;9746;9747;9735;9748;9749;9750;9751;9752;9753;9754;9819;9820;9821;9823;9824;9826;9827;9831;9874;9913;9917;9921;9930;9939;9963;9964;9965;9966;9866;9848;9897;9891;9829;9851;9828;9978;15766;15596].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_9805;lo_module_0_stmt_9806;lo_module_0_stmt_9807;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9779;lo_module_0_stmt_9780;lo_module_0_stmt_9781;lo_module_0_stmt_9782;lo_module_0_stmt_9783;lo_module_0_stmt_9808;lo_module_0_stmt_9809;lo_module_0_stmt_9810;lo_module_0_stmt_9784;lo_module_0_stmt_9811;lo_module_0_stmt_9961;lo_module_0_stmt_9962;lo_module_0_stmt_9736;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9735;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754;lo_module_0_stmt_9819;lo_module_0_stmt_9820;lo_module_0_stmt_9821;lo_module_0_stmt_9823;lo_module_0_stmt_9824;lo_module_0_stmt_9826;lo_module_0_stmt_9827;lo_module_0_stmt_9831;lo_module_0_stmt_9874;lo_module_0_stmt_9913;lo_module_0_stmt_9917;lo_module_0_stmt_9921;lo_module_0_stmt_9930;lo_module_0_stmt_9939;lo_module_0_stmt_9963;lo_module_0_stmt_9964;lo_module_0_stmt_9965;lo_module_0_stmt_9966;lo_module_0_stmt_9866;lo_module_0_stmt_9848;lo_module_0_stmt_9897;lo_module_0_stmt_9891;lo_module_0_stmt_9829;lo_module_0_stmt_9851;lo_module_0_stmt_9828;lo_module_0_stmt_9978;lo_module_0_stmt_15766;lo_module_0_stmt_15596].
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
Definition frontier:seq(VarOrder.T*fgtyp):=[::(46226%num,Fuint 1);(46317%num,Fuint 1);(46318%num,Fuint 1);(46490%num,Fuint 1);(46570%num,Fuint 1)].
Definition checked_frontier:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)frontier|None=>false end.
Lemma canonical_frontier:checked_frontier=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma frontier_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)frontier ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=canonical_frontier. unfold checked_frontier in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9805;lo_module_0_stmt_9806;lo_module_0_stmt_9807;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9779;lo_module_0_stmt_9780;lo_module_0_stmt_9781;lo_module_0_stmt_9782;lo_module_0_stmt_9783;lo_module_0_stmt_9808;lo_module_0_stmt_9809;lo_module_0_stmt_9810;lo_module_0_stmt_9784;lo_module_0_stmt_9811;lo_module_0_stmt_9961;lo_module_0_stmt_9962;lo_module_0_stmt_9736;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9735;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754;lo_module_0_stmt_9819;lo_module_0_stmt_9820;lo_module_0_stmt_9821;lo_module_0_stmt_9823;lo_module_0_stmt_9824;lo_module_0_stmt_9826;lo_module_0_stmt_9827;lo_module_0_stmt_9831;lo_module_0_stmt_9874;lo_module_0_stmt_9913;lo_module_0_stmt_9917;lo_module_0_stmt_9921;lo_module_0_stmt_9930;lo_module_0_stmt_9939;lo_module_0_stmt_9963;lo_module_0_stmt_9964;lo_module_0_stmt_9965;lo_module_0_stmt_9966;lo_module_0_stmt_9866;lo_module_0_stmt_9848;lo_module_0_stmt_9897;lo_module_0_stmt_9891;lo_module_0_stmt_9829;lo_module_0_stmt_9851;lo_module_0_stmt_9828].
Definition targets:seq VarOrder.T:=[::51312%num;51302%num;51419%num;51424%num;51391%num;51397%num;51345%num;51363%num;51466%num;51465%num;51460%num;51334%num;51400%num;51396%num;51313%num;51464%num;51463%num;51462%num;51461%num;46570%num;46317%num;46318%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 1)
 (TypeFlowCertificates.propagate_node_types nodes(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node nodes=true.
Proof. reflexivity. Qed.
Lemma nodes_pending st:List.In st nodes ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. apply control_equation_pending. cbn[nodes List.In]in Member. cbn[control_equation_statements List.In]. tauto. Qed.
Theorem field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member.
 have Front:TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { apply List.Forall_forall. move=>[key typ]InFront. exact(frontier_type view key typ InFront). }
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes node_tags nodes_pending.
 have Types:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)nodes Facts.
 exact(TypeFlowCertificates.checked_type_targets_sound frontier nodes targets(Fuint 1) _ Front Types certificate id Member).
Qed.
Print Assumptions field_type.
End IBFFragmentControlTypes.
