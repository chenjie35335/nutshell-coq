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
Module MemoryQueueControlTypes.
Import CheckerRows.CheckerRows.
Definition registers (read:bool) : seq VarOrder.T := if read then
 [::10996%num;11036%num;10157%num;10153%num;11034%num] else
 [::10926%num;10966%num;10149%num;10145%num;10964%num].
Definition fields read := map (fun v=>(v,Fuint 1)) (registers read).
Definition positions (read:bool) := if read then iota 91313 12 ++ [::91332;91333]
 else iota 91397 12 ++ [::91416;91417].
Definition nodes read := map (nth (@Sskip VarOrder.T) lo_module_0_stmts) (positions read).
Definition targets (read:bool) : seq VarOrder.T := if read then [::11052%num;11054%num] else [::10982%num;10984%num].
Lemma bounds read : all (fun i=>i<size lo_module_0_stmts) (positions read).
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma tags read : all (fun st=>match st with Snode _ _=>true|_=>false end) (nodes read).
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma wires read : all (fun i=>check_wire S.table S.base i 1) (registers read).
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma checked read : check_type_targets (targets read) (Fuint 1)
 (propagate_node_types (nodes read) (frontier_type_table (fields read))) = true.
Proof. destruct read; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp positions.
Lemma member read st : List.In st (nodes read) -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ (positions read)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds read) M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Theorem typed read : forall id, List.In id (targets read) -> TE.vtyp id te = Fuint 1.
Proof.
 apply (checked_type_targets_sound (fields read) (nodes read) (targets read) (Fuint 1) te); last exact (checked read).
 - apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i [Eq M]]. subst p.
   exact (wire snap i 1 (N.all_list_member _ _ _ _ (wires read) M)).
 - apply List.Forall_forall. move=> st H. have Ok:= N.all_list_member _ _ _ _ (tags read) H.
   have Present:=member read st H. destruct st; try discriminate Ok.
   exact (proj1 (S.nodes snap _ _ Present)).
Qed.
End Runtime.
End MemoryQueueControlTypes.
