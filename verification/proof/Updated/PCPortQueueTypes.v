From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel TypeFlowCertificates.
From NutUpdated Require Import UpdatedStatic CheckerRows CheckerSnapshot.
Module PCPortQueueTypes.
Import CheckerRows.CheckerRows.
(* TypeFlowCertificates checks the original type_of_fexpr transfer
   function. The slice includes all four dispatch PC entries. *)
Definition positions := [::
 100381; 99825; 99884; 99885; 100158; 100382; 100655; 100877; 99886; 100159; 100383; 100656;
 100878; 99887; 100160; 100384; 100657; 100879; 99888; 100161; 100385; 100658; 100880; 101708;
 101928; 101763; 101983; 101818; 102038; 101873; 102093; 101310; 101311; 101312; 101313; 102200].
Definition registers : seq VarOrder.T := [::
 2997%num; 3387%num; 971%num; 806%num; 641%num; 476%num].
Definition targets : seq VarOrder.T := [::
 2996%num; 3330%num; 3329%num; 3217%num; 2879%num; 2880%num; 2441%num; 969%num;
 3216%num; 2877%num; 2878%num; 2440%num; 804%num; 3215%num; 2875%num; 2876%num;
 2439%num; 639%num; 3214%num; 2873%num; 2874%num; 2438%num; 474%num; 1739%num;
 970%num; 1684%num; 805%num; 1629%num; 640%num; 1574%num; 475%num; 2059%num;
 2058%num; 2057%num; 1467%num; 1291%num; 2997%num; 3387%num; 971%num; 806%num;
 641%num; 476%num].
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
End PCPortQueueTypes.
