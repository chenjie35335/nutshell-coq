From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ReferenceMscratchReadBindings ReferenceMscratchTypes TypeFlowCertificates.
Module ReferenceMscratchReadTypes.



Definition declarations : seq (VarOrder.T*fgtyp) := [::(9632%num,Fuint 8);(9634%num,Fuint 64);(9636%num,Fuint 64);(9638%num,Fuint 64);(9640%num,Fuint 64);(9642%num,Fuint 64);(9644%num,Fuint 64);(9646%num,Fuint 64);(9648%num,Fuint 64);(9650%num,Fuint 64);(9652%num,Fuint 64);(9654%num,Fuint 64);(9656%num,Fuint 64);(9658%num,Fuint 64);(9660%num,Fuint 64);(9662%num,Fuint 64);(9666%num,Fuint 64);(9668%num,Fuint 64);(9670%num,Fuint 64);(9672%num,Fuint 64);(9674%num,Fuint 64);(9676%num,Fuint 64);(9678%num,Fuint 64);(9680%num,Fuint 64);(9682%num,Fuint 64);(9688%num,Fuint 64);(9690%num,Fuint 64);(9692%num,Fuint 64);(9694%num,Fuint 64);(9696%num,Fuint 64);(9698%num,Fuint 64)].
Definition frontier : seq (VarOrder.T*fgtyp) := [::(9632%num,Fuint 8);(9634%num,Fuint 64);(9636%num,Fuint 64);(9638%num,Fuint 64);(9640%num,Fuint 64);(9642%num,Fuint 64);(9644%num,Fuint 64);(9646%num,Fuint 64);(9648%num,Fuint 64);(9650%num,Fuint 64);(9652%num,Fuint 64);(9654%num,Fuint 64);(9656%num,Fuint 64);(9658%num,Fuint 64);(9660%num,Fuint 64);(9662%num,Fuint 64);(9666%num,Fuint 64);(9668%num,Fuint 64);(9670%num,Fuint 64);(9672%num,Fuint 64);(9674%num,Fuint 64);(9676%num,Fuint 64);(9678%num,Fuint 64);(9680%num,Fuint 64);(9682%num,Fuint 64);(9688%num,Fuint 64);(9690%num,Fuint 64);(9692%num,Fuint 64);(9694%num,Fuint 64);(9696%num,Fuint 64);(9698%num,Fuint 64);(14660%num,Fuint 64)].
Definition checked_declarations := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>all (fun field=>TE.find field.1 table == Some field.2) declarations | None=>false end.
Lemma canonical_declarations : checked_declarations=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma declaration_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) declarations -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=canonical_declarations. unfold checked_declarations in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma frontier_facts {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 NutProof.TypeFlowCertificates.frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) frontier.
Proof. unfold NutProof.TypeFlowCertificates.frontier_type_facts,frontier.
 apply List.Forall_cons.
 - exact (declaration_type view (9632%num) (Fuint 8) ltac:(unfold declarations;do 0 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9634%num) (Fuint 64) ltac:(unfold declarations;do 1 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9636%num) (Fuint 64) ltac:(unfold declarations;do 2 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9638%num) (Fuint 64) ltac:(unfold declarations;do 3 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9640%num) (Fuint 64) ltac:(unfold declarations;do 4 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9642%num) (Fuint 64) ltac:(unfold declarations;do 5 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9644%num) (Fuint 64) ltac:(unfold declarations;do 6 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9646%num) (Fuint 64) ltac:(unfold declarations;do 7 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9648%num) (Fuint 64) ltac:(unfold declarations;do 8 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9650%num) (Fuint 64) ltac:(unfold declarations;do 9 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9652%num) (Fuint 64) ltac:(unfold declarations;do 10 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9654%num) (Fuint 64) ltac:(unfold declarations;do 11 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9656%num) (Fuint 64) ltac:(unfold declarations;do 12 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9658%num) (Fuint 64) ltac:(unfold declarations;do 13 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9660%num) (Fuint 64) ltac:(unfold declarations;do 14 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9662%num) (Fuint 64) ltac:(unfold declarations;do 15 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9666%num) (Fuint 64) ltac:(unfold declarations;do 16 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9668%num) (Fuint 64) ltac:(unfold declarations;do 17 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9670%num) (Fuint 64) ltac:(unfold declarations;do 18 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9672%num) (Fuint 64) ltac:(unfold declarations;do 19 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9674%num) (Fuint 64) ltac:(unfold declarations;do 20 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9676%num) (Fuint 64) ltac:(unfold declarations;do 21 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9678%num) (Fuint 64) ltac:(unfold declarations;do 22 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9680%num) (Fuint 64) ltac:(unfold declarations;do 23 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9682%num) (Fuint 64) ltac:(unfold declarations;do 24 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9688%num) (Fuint 64) ltac:(unfold declarations;do 25 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9690%num) (Fuint 64) ltac:(unfold declarations;do 26 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9692%num) (Fuint 64) ltac:(unfold declarations;do 27 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9694%num) (Fuint 64) ltac:(unfold declarations;do 28 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9696%num) (Fuint 64) ltac:(unfold declarations;do 29 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (declaration_type view (9698%num) (Fuint 64) ltac:(unfold declarations;do 30 right;left;reflexivity)).
 apply List.Forall_cons.
 - exact (ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (14660%num) ltac:(unfold ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 67 right;left;reflexivity)).
 constructor.
Qed.
Lemma equations {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (NutProof.TypeFlowCertificates.type_node_equation (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements.
Proof. unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements.
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14638%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 0 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14665%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 1 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14662%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 2 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35937%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 3 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35939%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 4 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35941%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 5 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35943%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 6 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35945%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 7 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35946%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 8 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35944%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 9 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35942%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 10 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35940%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 11 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35938%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 12 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35936%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 13 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35935%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 14 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35934%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 15 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15513%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 16 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14716%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 17 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14650%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 18 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14551%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 19 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16097%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 20 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21962%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 21 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21980%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 22 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22220%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 23 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22219%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 24 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15952%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 25 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22218%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 26 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21981%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 27 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22152%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 28 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22154%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 29 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22156%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 30 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22158%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 31 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22160%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 32 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22162%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 33 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22164%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 34 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22166%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 35 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22168%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 36 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22170%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 37 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22172%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 38 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22174%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 39 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22176%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 40 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22178%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 41 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22180%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 42 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22182%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 43 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22184%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 44 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22186%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 45 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22188%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 46 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22190%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 47 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22192%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 48 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22194%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 49 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22196%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 50 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22198%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 51 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22200%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 52 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22202%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 53 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22204%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 54 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22206%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 55 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22215%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 56 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22213%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 57 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22211%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 58 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22209%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 59 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22207%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 60 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22205%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 61 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22203%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 62 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22201%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 63 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22199%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 64 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22197%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 65 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22195%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 66 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22193%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 67 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22191%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 68 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22189%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 69 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22187%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 70 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22185%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 71 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22183%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 72 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22181%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 73 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22179%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 74 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22177%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 75 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22175%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 76 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22173%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 77 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22171%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 78 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22169%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 79 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22167%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 80 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22165%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 81 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22163%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 82 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22161%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 83 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22159%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 84 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22157%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 85 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22155%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 86 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22153%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 87 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22151%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 88 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21971%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 89 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22085%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 90 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14622%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 91 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22087%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 92 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14624%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 93 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22089%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 94 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14626%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 95 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22091%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 96 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14628%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 97 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22093%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 98 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14630%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 99 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22095%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 100 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14632%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 101 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22097%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 102 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14634%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 103 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22099%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 104 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14636%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 105 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22101%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 106 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22103%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 107 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14640%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 108 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22105%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 109 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14654%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 110 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22107%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 111 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14652%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 112 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22109%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 113 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22111%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 114 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14642%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 115 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22113%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 116 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22115%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 117 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14644%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 118 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22117%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 119 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14888%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 120 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22119%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 121 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14646%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 122 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22121%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 123 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14648%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 124 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22123%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 125 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22125%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 126 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22127%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 127 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14882%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 128 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22129%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 129 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22131%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 130 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22133%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 131 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22135%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 132 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14656%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 133 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22137%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 134 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14658%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 135 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22139%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 136 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14576%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 137 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14577%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 138 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14578%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 139 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14579%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 140 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22148%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 141 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22146%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 142 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22144%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 143 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22142%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 144 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22140%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 145 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22138%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 146 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22136%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 147 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22134%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 148 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22132%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 149 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22130%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 150 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22128%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 151 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22126%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 152 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22124%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 153 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22122%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 154 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22120%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 155 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22118%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 156 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22116%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 157 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22114%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 158 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22112%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 159 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22110%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 160 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22108%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 161 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22106%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 162 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22104%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 163 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22102%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 164 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22100%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 165 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22098%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 166 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22096%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 167 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22094%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 168 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22092%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 169 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22090%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 170 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22088%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 171 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22086%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 172 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22084%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 173 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21974%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 174 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21984%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 175 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21987%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 176 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21986%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 177 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21990%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 178 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21989%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 179 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21993%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 180 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21992%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 181 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21996%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 182 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21995%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 183 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21999%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 184 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21998%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 185 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22002%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 186 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22001%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 187 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22005%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 188 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22004%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 189 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22008%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 190 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22007%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 191 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22011%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 192 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22010%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 193 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22014%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 194 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22013%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 195 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22016%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 196 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22018%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 197 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22021%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 198 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22020%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 199 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22024%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 200 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22023%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 201 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22027%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 202 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22026%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 203 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22030%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 204 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22029%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 205 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22033%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 206 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22032%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 207 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22036%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 208 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22035%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 209 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22039%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 210 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22038%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 211 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22042%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 212 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22041%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 213 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22045%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 214 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22044%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 215 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22048%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 216 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22047%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 217 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22051%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 218 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22050%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 219 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22054%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 220 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22053%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 221 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22057%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 222 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22056%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 223 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22060%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 224 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22059%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 225 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22063%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 226 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22062%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 227 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22066%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 228 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22065%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 229 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22068%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 230 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22071%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 231 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22074%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 232 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22077%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 233 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22080%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 234 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22082%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 235 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22079%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 236 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22076%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 237 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22073%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 238 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22070%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 239 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22067%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 240 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22064%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 241 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22061%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 242 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22058%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 243 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22055%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 244 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22052%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 245 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22049%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 246 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22046%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 247 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22043%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 248 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22040%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 249 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22037%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 250 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22034%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 251 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22031%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 252 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22028%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 253 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22025%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 254 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22022%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 255 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22019%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 256 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22017%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 257 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22015%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 258 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22012%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 259 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22009%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 260 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22006%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 261 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22003%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 262 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22000%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 263 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21997%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 264 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21994%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 265 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21991%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 266 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21988%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 267 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21985%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 268 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21972%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 269 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21983%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 270 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21978%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 271 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21979%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 272 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21961%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 273 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21964%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 274 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21967%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 275 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21977%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 276 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21976%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 277 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21975%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 278 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21968%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 279 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21973%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 280 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21970%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 281 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21965%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 282 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21966%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 283 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21963%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 284 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21960%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 285 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21959%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 286 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21958%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 287 right;left;reflexivity))).
 apply List.Forall_cons.
 - exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21956%num) _ ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 288 right;left;reflexivity))).
 constructor.
Qed.
Definition targets1 : seq VarOrder.T := [::(21962%num);(21980%num);(22152%num);(22154%num);(22156%num);(22158%num);(22160%num);(22162%num);(22164%num);(22166%num);(22168%num);(22170%num);(22172%num);(22174%num);(22176%num);(22178%num);(22180%num);(22182%num);(22184%num);(22186%num);(22188%num);(22190%num);(22192%num);(22194%num);(22196%num);(22198%num);(22200%num);(22202%num);(22204%num);(22206%num);(22215%num);(22213%num);(22211%num);(22209%num);(22207%num);(22205%num);(22203%num);(22201%num);(22199%num);(22197%num);(22195%num);(22193%num);(22191%num);(22189%num);(22187%num);(22185%num);(22183%num);(22181%num);(22179%num);(22177%num);(22175%num);(22173%num);(22171%num);(22169%num);(22167%num);(22165%num);(22163%num);(22161%num);(22159%num);(22157%num);(22155%num);(22153%num);(22151%num);(21971%num);(22085%num);(22087%num);(22089%num);(22091%num);(22093%num);(22095%num);(22097%num);(22099%num);(22101%num);(22103%num);(22105%num);(22107%num);(22109%num);(22111%num);(22113%num);(22115%num);(22117%num);(22119%num);(22121%num);(22123%num);(22125%num);(22127%num);(22129%num);(22131%num);(22133%num);(22135%num);(22137%num);(22139%num);(21987%num);(21990%num);(21993%num);(21996%num);(21999%num);(22002%num);(22005%num);(22008%num);(22011%num);(22014%num);(22016%num);(22018%num);(22021%num);(22024%num);(22027%num);(22030%num);(22033%num);(22036%num);(22039%num);(22042%num);(22045%num);(22048%num);(22051%num);(22054%num);(22057%num);(22060%num);(22063%num);(22066%num);(21964%num);(21967%num)].
Lemma cert1 : NutProof.TypeFlowCertificates.check_type_targets targets1 (Fuint 1)
 (NutProof.TypeFlowCertificates.propagate_node_types ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements (NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem typed1 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets1 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 exact (NutProof.TypeFlowCertificates.checked_type_targets_sound frontier ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements targets1 (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (frontier_facts view) (equations view) cert1 id).
Qed.
Definition targets8 : seq VarOrder.T := [::(14551%num);(9632%num)].
Lemma cert8 : NutProof.TypeFlowCertificates.check_type_targets targets8 (Fuint 8)
 (NutProof.TypeFlowCertificates.propagate_node_types ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements (NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem typed8 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets8 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8.
Proof.
 exact (NutProof.TypeFlowCertificates.checked_type_targets_sound frontier ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements targets8 (Fuint 8) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (frontier_facts view) (equations view) cert8 id).
Qed.
Definition targets12 : seq VarOrder.T := [::(35937%num);(35939%num);(35941%num);(35943%num);(35945%num);(35946%num);(35944%num);(35942%num);(35940%num);(35938%num);(35936%num);(35935%num);(35934%num);(15513%num)].
Lemma cert12 : NutProof.TypeFlowCertificates.check_type_targets targets12 (Fuint 12)
 (NutProof.TypeFlowCertificates.propagate_node_types ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements (NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem typed12 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets12 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof.
 exact (NutProof.TypeFlowCertificates.checked_type_targets_sound frontier ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements targets12 (Fuint 12) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (frontier_facts view) (equations view) cert12 id).
Qed.
Definition targets30 : seq VarOrder.T := [::(22220%num)].
Lemma cert30 : NutProof.TypeFlowCertificates.check_type_targets targets30 (Fuint 30)
 (NutProof.TypeFlowCertificates.propagate_node_types ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements (NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem typed30 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets30 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 30.
Proof.
 exact (NutProof.TypeFlowCertificates.checked_type_targets_sound frontier ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements targets30 (Fuint 30) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (frontier_facts view) (equations view) cert30 id).
Qed.
Definition targets32 : seq VarOrder.T := [::(22219%num);(22218%num);(21981%num);(21984%num)].
Lemma cert32 : NutProof.TypeFlowCertificates.check_type_targets targets32 (Fuint 32)
 (NutProof.TypeFlowCertificates.propagate_node_types ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements (NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem typed32 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets32 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 exact (NutProof.TypeFlowCertificates.checked_type_targets_sound frontier ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements targets32 (Fuint 32) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (frontier_facts view) (equations view) cert32 id).
Qed.
Definition targets62 : seq VarOrder.T := [::(21977%num)].
Lemma cert62 : NutProof.TypeFlowCertificates.check_type_targets targets62 (Fuint 62)
 (NutProof.TypeFlowCertificates.propagate_node_types ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements (NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem typed62 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets62 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 62.
Proof.
 exact (NutProof.TypeFlowCertificates.checked_type_targets_sound frontier ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements targets62 (Fuint 62) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (frontier_facts view) (equations view) cert62 id).
Qed.
Definition targets64 : seq VarOrder.T := [::(14638%num);(14665%num);(14662%num);(14716%num);(14650%num);(16097%num);(15952%num);(14622%num);(14624%num);(14626%num);(14628%num);(14630%num);(14632%num);(14634%num);(14636%num);(14640%num);(14654%num);(14652%num);(14642%num);(14644%num);(14888%num);(14646%num);(14648%num);(14882%num);(14656%num);(14658%num);(14576%num);(14577%num);(14578%num);(14579%num);(22148%num);(22146%num);(22144%num);(22142%num);(22140%num);(22138%num);(22136%num);(22134%num);(22132%num);(22130%num);(22128%num);(22126%num);(22124%num);(22122%num);(22120%num);(22118%num);(22116%num);(22114%num);(22112%num);(22110%num);(22108%num);(22106%num);(22104%num);(22102%num);(22100%num);(22098%num);(22096%num);(22094%num);(22092%num);(22090%num);(22088%num);(22086%num);(22084%num);(21974%num);(21986%num);(21989%num);(21992%num);(21995%num);(21998%num);(22001%num);(22004%num);(22007%num);(22010%num);(22013%num);(22020%num);(22023%num);(22026%num);(22029%num);(22032%num);(22035%num);(22038%num);(22041%num);(22044%num);(22047%num);(22050%num);(22053%num);(22056%num);(22059%num);(22062%num);(22065%num);(22068%num);(22071%num);(22074%num);(22077%num);(22080%num);(22082%num);(22079%num);(22076%num);(22073%num);(22070%num);(22067%num);(22064%num);(22061%num);(22058%num);(22055%num);(22052%num);(22049%num);(22046%num);(22043%num);(22040%num);(22037%num);(22034%num);(22031%num);(22028%num);(22025%num);(22022%num);(22019%num);(22017%num);(22015%num);(22012%num);(22009%num);(22006%num);(22003%num);(22000%num);(21997%num);(21994%num);(21991%num);(21988%num);(21985%num);(21972%num);(21983%num);(21978%num);(21979%num);(21961%num);(21976%num);(21975%num);(21968%num);(21973%num);(21970%num);(21965%num);(21966%num);(21963%num);(21960%num);(21959%num);(21958%num);(21956%num);(9634%num);(9636%num);(9638%num);(9640%num);(9642%num);(9644%num);(9646%num);(9648%num);(9650%num);(9652%num);(9654%num);(9656%num);(9658%num);(9660%num);(9662%num);(9666%num);(9668%num);(9670%num);(9672%num);(9674%num);(9676%num);(9678%num);(9680%num);(9682%num);(9688%num);(9690%num);(9692%num);(9694%num);(9696%num);(9698%num);(14660%num)].
Lemma cert64 : NutProof.TypeFlowCertificates.check_type_targets targets64 (Fuint 64)
 (NutProof.TypeFlowCertificates.propagate_node_types ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements (NutProof.TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem typed64 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets64 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 exact (NutProof.TypeFlowCertificates.checked_type_targets_sound frontier ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements targets64 (Fuint 64) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (frontier_facts view) (equations view) cert64 id).
Qed.
Print Assumptions typed64.
End ReferenceMscratchReadTypes.
