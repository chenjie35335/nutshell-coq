From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
Module DUTFrontendAssumeResetControl.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (46749%num) (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T (1343%num)));
 @Snode VarOrder.T (46225%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46749%num)) (@Econst VarOrder.T (Fuint 1) [::false]))].
Definition frontier (reset:bool) := [::(1343%num,(Fuint 1,[::reset]))].
Definition targets (reset:bool) := [::(46225%num,(Fuint 1,[::~~reset]))].
Lemma certificate reset :
 all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier reset) nodes)) (targets reset)=true.
Proof. destruct reset; vm_compute; reflexivity. Qed.
Theorem control_value choices phase path te store reset identifier typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier reset) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 List.In (identifier,(typ,word)) (targets reset) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontier Equations Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate reset) Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTFrontendAssumeResetControl.
