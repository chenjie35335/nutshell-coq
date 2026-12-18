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
Module CSRPortPCBrIdxTypes.
Import CheckerRows.CheckerRows.
(* TypeFlowCertificates checks the original type_of_fexpr transfer
   function. The slice includes all four dispatch PC entries. *)
Definition positions := [::
 100564; 99876; 100067; 100068; 100308; 100565; 100805; 101027; 100069; 100309; 100566; 100806;
 101028; 100070; 100310; 100567; 100807; 101029; 100071; 100311; 100568; 100808; 101030; 101759;
 101979; 101814; 102034; 101869; 102089; 101924; 102144; 101196; 101197; 101198; 101199; 102185].
Definition registers : seq VarOrder.T := [::
 2931%num; 3354%num; 872%num; 707%num; 542%num; 377%num].
Definition targets : seq VarOrder.T := [::
 2930%num; 3264%num; 3263%num; 3085%num; 2615%num; 2616%num; 2309%num; 870%num;
 3084%num; 2613%num; 2614%num; 2308%num; 705%num; 3083%num; 2611%num; 2612%num;
 2307%num; 540%num; 3082%num; 2609%num; 2610%num; 2306%num; 375%num; 1706%num;
 871%num; 1651%num; 706%num; 1596%num; 541%num; 1541%num; 376%num; 2158%num;
 2157%num; 2156%num; 1500%num; 1225%num; 2931%num; 3354%num; 872%num; 707%num;
 542%num; 377%num].
Definition fields := map (fun v=>(v,Fuint 4)) registers.
Definition nodes := map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma wires : let a:=S.table in let b:=S.base in all (fun i=>check_wire a b i 4) registers.
Proof. vm_compute. reflexivity. Qed.
Lemma checked : check_type_targets targets (Fuint 4)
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
Theorem typed : forall id, List.In id targets -> TE.vtyp id te = Fuint 4.
Proof.
 apply (checked_type_targets_sound fields nodes targets (Fuint 4) te); last exact checked.
 - apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i [Eq M]]. subst p.
   exact (wire snap i 4 (N.all_list_member _ _ _ _ wires M)).
 - apply List.Forall_forall. move=> st H. have Ok:= N.all_list_member _ _ _ _ tags H.
   have Present:=member st H. destruct st; try discriminate Ok.
   exact (proj1 (S.nodes snap _ _ Present)).
Qed.
End Runtime.
End CSRPortPCBrIdxTypes.
