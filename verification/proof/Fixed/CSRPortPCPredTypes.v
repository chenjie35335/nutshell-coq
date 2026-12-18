From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot.
Module CSRPortPCPredTypes.
Import CheckerRows.CheckerRows.
(* TypeFlowCertificates checks the original type_of_fexpr transfer
   function. The slice includes all four dispatch PC entries. *)
Definition positions := [::
 100404; 99844; 99907; 99908; 100180; 100405; 100677; 100899; 99909; 100181; 100406; 100678;
 100900; 99910; 100182; 100407; 100679; 100901; 99911; 100183; 100408; 100680; 100902; 101727;
 101947; 101782; 102002; 101837; 102057; 101892; 102112; 101324; 101325; 101326; 101327; 102217].
Definition registers : seq VarOrder.T := [::
 2995%num; 3386%num; 968%num; 803%num; 638%num; 473%num].
Definition targets : seq VarOrder.T := [::
 2994%num; 3328%num; 3327%num; 3213%num; 2871%num; 2872%num; 2437%num; 966%num;
 3212%num; 2869%num; 2870%num; 2436%num; 801%num; 3211%num; 2867%num; 2868%num;
 2435%num; 636%num; 3210%num; 2865%num; 2866%num; 2434%num; 471%num; 1738%num;
 967%num; 1683%num; 802%num; 1628%num; 637%num; 1573%num; 472%num; 2062%num;
 2061%num; 2060%num; 1468%num; 1289%num; 2995%num; 3386%num; 968%num; 803%num;
 638%num; 473%num].
Definition fields := map (fun v=>(v,Fuint 39)) registers.
Definition nodes := map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma wires : let a:=S.table in let b:=S.base in all (fun i=>check_wire a b i 39) registers.
Proof. vm_compute. reflexivity. Qed.
Lemma checked : check_type_targets targets (Fuint 39)
 (propagate_node_types nodes (frontier_type_table fields)) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp positions.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Theorem typed : forall id, List.In id targets -> TE.vtyp id te = Fuint 39.
Proof.
 apply (checked_type_targets_sound fields nodes targets (Fuint 39) te); last exact checked.
 - apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i [Eq M]]. subst p.
   exact (wire snap i 39 (N.all_list_member _ _ _ _ wires M)).
 - apply List.Forall_forall. move=> st H. have Ok:= N.all_list_member _ _ _ _ tags H.
   have Present:=member st H. destruct st; try discriminate Ok.
   exact (proj1 (S.nodes snap _ _ Present)).
Qed.
End Runtime.
End CSRPortPCPredTypes.
