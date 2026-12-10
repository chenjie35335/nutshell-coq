From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes.
Module CSRRegisterSourceKindRouteBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_15499;lo_module_0_stmt_13366;lo_module_0_stmt_11757;lo_module_0_stmt_15555;lo_module_0_stmt_13422;lo_module_0_stmt_13304].
Definition positions : seq nat := [::15499;13366;11757;15555;13422;13304].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Definition fields : seq (VarOrder.T*fgtyp) := [::(3346%num,Fuint 7);(46668%num,Fuint 7);(48462%num,Fuint 7);(2915%num,Fuint 7);(46612%num,Fuint 7);(48406%num,Fuint 7)].
Definition checked_fields := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all (fun field=>TE.find field.1 table==Some field.2) fields|None=>false end.
Lemma canonical_fields : checked_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ : List.In (id,typ) fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intros Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run]. have Check:=canonical_fields. unfold checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found. exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Print Assumptions field_type.
End CSRRegisterSourceKindRouteBindings.
