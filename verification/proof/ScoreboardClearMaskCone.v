From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
Module ScoreboardClearMaskCone.


Definition cone : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (46046%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8021%num)) (@Eref VarOrder.T (8023%num)));
 @Snode VarOrder.T (46049%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8027%num)) (@Econst VarOrder.T (Fuint 1) [::false]));
 @Snode VarOrder.T (46048%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8027%num)) (@Eref VarOrder.T (8019%num)));
 @Snode VarOrder.T (46047%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46049%num)) (@Eref VarOrder.T (46048%num)));
 @Snode VarOrder.T (46045%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46047%num)) (@Eref VarOrder.T (46046%num)));
 @Snode VarOrder.T (46044%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46045%num)) (@Econst VarOrder.T (Fuint 1) [::false]));
 @Snode VarOrder.T (46042%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8029%num)) (@Eref VarOrder.T (46044%num)))].
Definition frontier (rd:bits) (wb:bool) := [::
 (8021%num,(Fuint 1,[::true]));(8023%num,(Fuint 1,[::true]));
 (8027%num,(Fuint 5,rd));(8019%num,(Fuint 5,rd));(8029%num,(Fuint 1,[::wb]))].
Lemma protected_certificate rd wb : size rd = 5 -> rd <> nseq 5 false ->
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46042%num) (Fuint 1) [::false]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier rd wb) cone) = true.
Proof.
 destruct rd as [|a [|b [|c [|d [|e [|f rest]]]]]];
 cbn [size]; move=> Width Nonzero; try discriminate.
 destruct a,b,c,d,e,wb; vm_compute in Nonzero |- *; try reflexivity; exfalso; apply Nonzero; reflexivity.
Qed.
Theorem protected_control choices phase path te store rd wb :
 size rd = 5 -> rd <> nseq 5 false ->
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier rd wb) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) cone ->
 Store.acc (46042%num) store = [::false].
Proof.
 move=> Width Nonzero Front Equations.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store
   Front Equations (protected_certificate rd wb Width Nonzero))).
Qed.
Print Assumptions protected_control.
End ScoreboardClearMaskCone.
