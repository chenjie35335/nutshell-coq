From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
Module DUTFrontendPipelineControl.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (47255%num) (@Emux VarOrder.T (@Eref VarOrder.T (47257%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (46314%num))));(@Snode VarOrder.T (47256%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46226%num)) (@Eref VarOrder.T (46489%num))));(@Snode VarOrder.T (47253%num) (@Emux VarOrder.T (@Eref VarOrder.T (47256%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (47255%num))));(@Snode VarOrder.T (46313%num) (@Emux VarOrder.T (@Eref VarOrder.T (47254%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (47253%num))));(@Snode VarOrder.T (47215%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46226%num)) (@Eref VarOrder.T (46489%num))))].
Definition frontier (old input_valid input_ready consume flush:bool) := [::
 (46314%num,(Fuint 1,[::old]));(46226%num,(Fuint 1,[::input_valid]));
 (46489%num,(Fuint 1,[::input_ready]));(47257%num,(Fuint 1,[::consume]));(47254%num,(Fuint 1,[::flush]))].
Definition targets old input_valid input_ready consume flush : seq (VarOrder.T*(fgtyp*bits)) := [::
 (47256%num,(Fuint 1,[::input_valid && input_ready]));
 (47215%num,(Fuint 1,[::input_valid && input_ready]));
 (46313%num,(Fuint 1,[::if flush then false else (input_valid && input_ready) || (old && ~~consume)]))].
Lemma certificate old input_valid input_ready consume flush :
 all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier old input_valid input_ready consume flush) nodes))
 (targets old input_valid input_ready consume flush)=true.
Proof. destruct old,input_valid,input_ready,consume,flush; vm_compute; reflexivity. Qed.
Theorem control_value choices phase path te store old input_valid input_ready consume flush identifier typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier old input_valid input_ready consume flush) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 List.In (identifier,(typ,word)) (targets old input_valid input_ready consume flush) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontier Equations Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate old input_valid input_ready consume flush) Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTFrontendPipelineControl.
