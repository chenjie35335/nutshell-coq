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
Module RFJointPipeCone.
Import MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.
Export SharedCircuitAliases.ExportCircuit.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition valid (read:bool):=if read then 10157%num else 10149%num.
Definition ready (read:bool):=if read then 10153%num else 10145%num.
Definition capacity (read:bool):=if read then 11035%num else 10965%num.
Definition present (read:bool):=if read then 11033%num else 10963%num.
Definition accept (read:bool):=if read then 11036%num else 10966%num.
Definition offer (read:bool):=if read then 11034%num else 10964%num.
Definition available (filled ready:bool):=ready || ~~filled.
Definition visible (filled valid:bool):=valid || filled.
Definition captured (filled valid ready:bool):=valid && (if filled then ready else ~~ready).
Definition drained (filled ready:bool):=filled && ready.
Definition positions (read first:bool):seq nat:=
 if first then
  (if read then iota 91313 7 ++ [::91337;91338;91339;91343]
   else iota 91397 7 ++ [::91421;91422;91423;91427])
 else if read then iota 91313 12 ++ [::91332;91333] else iota 91397 12 ++ [::91416;91417].
Definition nodes read first:=map (nth (@Sskip VarOrder.T) lo_module_0_stmts) (positions read first).
Definition frontier read (first:bool) filled v r:=
 [::(full read,(Fuint 1,[::filled]));(valid read,(Fuint 1,[::v]));(ready read,(Fuint 1,[::r]))] ++
 if first then [::] else [::(accept read,(Fuint 1,[::available filled r]));(offer read,(Fuint 1,[::visible filled v]))].
Definition targets read (first:bool) filled v r:=
 if first then [::(capacity read,(Fuint 1,[::available filled r]));(present read,(Fuint 1,[::visible filled v]))]
 else [::(push read,(Fuint 1,[::captured filled v r]));(pop read,(Fuint 1,[::drained filled r]))].
Lemma bounds read first : all (fun i => i < size lo_module_0_stmts) (positions read first).
Proof. destruct read,first; vm_compute; reflexivity. Qed.
Lemma tags read first : all (fun st => match st with Snode _ _ => true | _ => false end) (nodes read first).
Proof. destruct read,first; vm_compute; reflexivity. Qed.
Lemma certificate read first filled v r :
 all (fun target => T.check_typed_value_target target.1 target.2.1 target.2.2
  (V.run_value_flow (frontier read first filled v r) (nodes read first)))
  (targets read first filled v r) = true.
Proof. destruct read,first,filled,v,r; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Lemma member read first st : List.In st (nodes read first) -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ (positions read first)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds read first) M).
Qed.
Theorem actual_equations {choices phase states state te}
 (snap:S.snapshot choices phase states state te) read first :
 List.Forall (V.actual_node_equation choices phase [::] te (C.current_values state)) (nodes read first).
Proof.
 apply List.Forall_forall. move=> st M.
 have Tag := N.all_list_member _ _ _ _ (tags read first) M.
 have Present := member read first st M. destruct st; try discriminate Tag.
 exact (S.nodes snap _ _ Present).
Qed.
Theorem control_value choices phase path te store read first filled v r identifier typ word :
 V.frontier_facts te store (frontier read first filled v r) ->
 List.Forall (V.actual_node_equation choices phase path te store) (nodes read first) ->
 List.In (identifier,(typ,word)) (targets read first filled v r) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Front Equations Member.
 have Check := N.all_list_member _ _ _ _ (certificate read first filled v r) Member.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Front Equations Check).
Qed.
Print Assumptions actual_equations.
Print Assumptions control_value.
End RFJointPipeCone.
