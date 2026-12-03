From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel LoInputKeys X0ConnectionEquations.
Module TY_C := LoCircuit.LoCircuit.
Module TY_R := LoFormalCircuit.LoFormalCircuit.
Module TY_X := X0ConnectionEquations.X0ConnectionEquations.
Definition tlb_cycle_fields : seq (VarOrder.T * fgtyp) :=
 [::((4298%num),Fuint 3);((3644%num),Fuint 1);((3607%num),Fuint 1);((3623%num),Fuint 1);((4227%num),Fuint 1);((4281%num),Fuint 1)].
Lemma tlb_cycle_fields_initial_certificate :
 all (fun field => TE.vtyp field.1 (TY_C.type_env lo_module_0_ports lo_module_0_stmts) == field.2) tlb_cycle_fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_cycle_fields_no_node_certificate :
 all (fun field => all (TY_X.type_node_outside field.1) lo_module_0_stmts) tlb_cycle_fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_types_all_filter {A} (p q : A -> bool) xs :
 all p xs = true -> all p (filter q xs) = true.
Proof.
 induction xs as [|head rest IH]; [reflexivity|].
 move/andP => [Head Rest]. cbn [filter]. case: (q head); [cbn [all]; rewrite Head (IH Rest)|exact (IH Rest)]. reflexivity.
Qed.
Lemma tlb_types_pending identifier statements :
 all (TY_X.type_node_outside identifier) statements = true ->
 all (TY_X.type_node_outside identifier) (TY_C.pending statements) = true.
Proof. unfold TY_C.pending. apply tlb_types_all_filter. Qed.
Lemma tlb_types_from_find identifier first second :
 TE.find identifier first = TE.find identifier second -> TE.vtyp identifier first = TE.vtyp identifier second.
Proof. unfold TE.vtyp. move=> Equal. rewrite Equal. reflexivity. Qed.
Local Opaque lo_module_0_stmts TY_C.pending TY_C.type_env TE.vtyp.
Theorem tlb_successful_settle_field_types choices phase path modules memories reads child fuel
 known initial_store children final_store final_types final_known final_children :
 TY_R.settle choices phase path modules memories reads child fuel (TY_C.pending lo_module_0_stmts)
 known initial_store (TY_C.type_env lo_module_0_ports lo_module_0_stmts) children =
 Some (final_store,final_types,final_known,final_children) ->
 forall identifier typ, List.In (identifier,typ) tlb_cycle_fields -> TE.vtyp identifier final_types = typ.
Proof.
 move=> Run identifier typ Member.
 have Initial := input_all_member _ _ tlb_cycle_fields_initial_certificate (identifier,typ) Member.
 have Outside := input_all_member _ _ tlb_cycle_fields_no_node_certificate (identifier,typ) Member.
 change (TE.vtyp identifier (TY_C.type_env lo_module_0_ports lo_module_0_stmts) == typ = true) in Initial.
 change (all (TY_X.type_node_outside identifier) lo_module_0_stmts = true) in Outside.
 have Pending : all (TY_X.type_node_outside identifier) (TY_C.pending lo_module_0_stmts) = true.
 { apply tlb_types_pending. exact Outside. }
 have Frame : TE.find identifier final_types = TE.find identifier (TY_C.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply TY_X.x0_settle_type_frame; eassumption. }
 rewrite (tlb_types_from_find _ _ _ Frame). exact (eqP Initial).
Qed.
Print Assumptions tlb_successful_settle_field_types.
