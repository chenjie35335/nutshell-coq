From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel.
Module DUTQueueEnqueueControl.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_99832;lo_module_0_stmt_99833;lo_module_0_stmt_99834;lo_module_0_stmt_99835;lo_module_0_stmt_99836;lo_module_0_stmt_99837;lo_module_0_stmt_99838;lo_module_0_stmt_99839].
Definition amount (v0 v1:bool) := (if v0 then 1 else 0)+(if v1 then 1 else 0).
Definition frontier (available v0 v1:bool) := [::
 (2223%num,(Fuint 1,[::v0]));(2221%num,(Fuint 1,[::v1]));
 (1332%num,(Fuint 1,[::available || ~~v0]));(1330%num,(Fuint 1,[::available || ~~v1]))].
Definition targets (available v0 v1:bool) : seq (VarOrder.T*(fgtyp*bits)) := [::
 (3334%num,(Fuint 1,[::v0]));(2447%num,(Fuint 2,from_nat 2 (amount v0 v1)));
 (3002%num,(Fuint 1,[::0 < amount v0 v1]));(2450%num,(Fuint 1,[::1 < amount v0 v1]));
 (2225%num,(Fuint 1,[::available && (v0 || v1)]))].
Lemma certificate available v0 v1 :
 all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier available v0 v1) nodes))
 (targets available v0 v1)=true.
Proof. destruct available,v0,v1; vm_compute; reflexivity. Qed.
Theorem control_value choices phase path te store available v0 v1 identifier typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier available v0 v1) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 List.In (identifier,(typ,word)) (targets available v0 v1) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontier Equations Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate available v0 v1) Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTQueueEnqueueControl.
