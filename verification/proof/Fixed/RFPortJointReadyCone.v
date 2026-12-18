From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot.
From NutFixed Require Import MemoryQueueOccupancyCone CheckerWiring.
Module RFJointReadyCone.
Import MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.
Export SharedCircuitAliases.ExportCircuit.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition request (read:bool):=if read then 10112%num else 10103%num.
Definition retire (read:bool):=if read then 10152%num else 10144%num.
Definition drain (c e m:bool):=m || (c && e).
Definition positions (read:bool):seq nat:=[::91716;91719;91720;91721;if read then 91722 else 91735].
Definition nodes read:=map (nth (@Sskip VarOrder.T) lo_module_0_stmts) (positions read).
Definition frontier read (c e m:bool):=
 [::(9943%num,(Fuint 1,[::c]));(9942%num,(Fuint 1,[::e]));(request read,(Fuint 1,[::m]))].
Definition targets read c e m:=
 [::(retire read,(Fuint 1,[::drain c e m]));(10663%num,(Fuint 1,[::c && e]))].
Lemma bounds read : all (fun i => i < size lo_module_0_stmts) (positions read).
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma tags read : all (fun st => match st with Snode _ _ => true | _ => false end) (nodes read).
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma certificate read c e m :
 all (fun target => T.check_typed_value_target target.1 target.2.1 target.2.2
  (V.run_value_flow (frontier read c e m) (nodes read)))
  (targets read c e m) = true.
Proof. destruct read,c,e,m; vm_compute; reflexivity. Qed.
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
Theorem control_value choices phase path te store read c e m identifier typ word :
 V.frontier_facts te store (frontier read c e m) ->
 List.Forall (V.actual_node_equation choices phase path te store) (nodes read) ->
 List.In (identifier,(typ,word)) (targets read c e m) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Front Equations Member.
 have Check := N.all_list_member _ _ _ _ (certificate read c e m) Member.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Front Equations Check).
Qed.
Print Assumptions actual_equations.
Print Assumptions control_value.
End RFJointReadyCone.
