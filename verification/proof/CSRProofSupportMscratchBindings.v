From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualFlatEdgeView NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes.
Module CSRProofSupportMscratchBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition positions : seq nat := [::29073;50636;49717;48823;47871;46952;46032;44280;54650;54260;54261].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_29073;lo_module_0_stmt_50636;lo_module_0_stmt_49717;lo_module_0_stmt_48823;lo_module_0_stmt_47871;lo_module_0_stmt_46952;lo_module_0_stmt_46032;lo_module_0_stmt_44280;lo_module_0_stmt_54650;lo_module_0_stmt_54260;lo_module_0_stmt_54261].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intros Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member). Qed.
Definition fields : seq (VarOrder.T*fgtyp) := [::(9683%num,Fuint 64);(9684%num,Fuint 64);(9834%num,Fuint 64)].
Definition checked_fields := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all (fun field=>TE.find field.1 table==Some field.2) fields|None=>false end.
Lemma canonical_fields : checked_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ : List.In (id,typ) fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intros Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run]. have Check:=canonical_fields. unfold checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found. exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Print Assumptions pending.
Print Assumptions field_type.
End CSRProofSupportMscratchBindings.
