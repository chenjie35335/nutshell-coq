From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot.
Module MemoryQueueOccupancyCone.
Export SharedCircuitAliases.ExportCircuit.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition full (read:bool) := if read then 10996%num else 10926%num.
Definition push (read:bool) := if read then 11052%num else 10982%num.
Definition pop (read:bool) := if read then 11054%num else 10984%num.
Definition empty (read:bool) := if read then 11046%num else 10976%num.
Definition next (read:bool) := if read then 10995%num else 10925%num.
Definition positions (read:bool) : seq nat := if read then
 [::91313;91314;91315;91316;91317;91318;91334;91335;91336] else
 [::91397;91398;91399;91400;91401;91402;91418;91419;91420].
Definition nodes read := map (nth (@Sskip VarOrder.T) lo_module_0_stmts) (positions read).
Definition frontier read (filled pushed popped:bool) := [::
 (full read,(Fuint 1,[::filled]));(push read,(Fuint 1,[::pushed]));
 (pop read,(Fuint 1,[::popped]))].
Definition targets read filled pushed popped := [::
 (empty read,(Fuint 1,[:: ~~filled]));
 (next read,(Fuint 1,[::if pushed != popped then pushed else filled]))].
Lemma bounds read : all (fun i => i < size lo_module_0_stmts) (positions read).
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma tags read : all (fun st => match st with Snode _ _ => true | _ => false end) (nodes read).
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma certificate read filled pushed popped :
 all (fun target => T.check_typed_value_target target.1 target.2.1 target.2.2
  (V.run_value_flow (frontier read filled pushed popped) (nodes read)))
  (targets read filled pushed popped) = true.
Proof. destruct read,filled,pushed,popped; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Lemma member read st : List.In st (nodes read) -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ (positions read)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds read) M).
Qed.
Theorem actual_equations {choices phase states state te}
 (snap:S.snapshot choices phase states state te) read :
 List.Forall (V.actual_node_equation choices phase [::] te (C.current_values state)) (nodes read).
Proof.
 apply List.Forall_forall. move=> st M.
 have Tag := N.all_list_member _ _ _ _ (tags read) M.
 have Present := member read st M. destruct st; try discriminate Tag.
 exact (S.nodes snap _ _ Present).
Qed.
Theorem control_value choices phase path te store read filled pushed popped identifier typ word :
 V.frontier_facts te store (frontier read filled pushed popped) ->
 List.Forall (V.actual_node_equation choices phase path te store) (nodes read) ->
 List.In (identifier,(typ,word)) (targets read filled pushed popped) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Front Equations Member.
 have Check := N.all_list_member _ _ _ _ (certificate read filled pushed popped) Member.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Front Equations Check).
Qed.
Print Assumptions actual_equations.
Print Assumptions control_value.
End MemoryQueueOccupancyCone.
