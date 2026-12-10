From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
Module ForwardingWriterMatchCone.
Definition nodes0 : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (46046%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8021%num)) (@Eref VarOrder.T (8023%num))));(@Snode VarOrder.T (46221%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8099%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (46220%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8099%num)) (@Eref VarOrder.T (8019%num))));(@Snode VarOrder.T (46219%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46221%num)) (@Eref VarOrder.T (46220%num))));(@Snode VarOrder.T (46207%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46219%num)) (@Eref VarOrder.T (46046%num))));(@Snode VarOrder.T (46209%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46202%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (46007%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num))));(@Snode VarOrder.T (46206%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46207%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (46204%num) (@Emux VarOrder.T (@Eref VarOrder.T (46202%num)) (@Eref VarOrder.T (46206%num)) (@Econst VarOrder.T (Fuint 1) [:: true])));(@Snode VarOrder.T (46181%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46205%num)) (@Eref VarOrder.T (46204%num))))].
Definition nodes1 : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (46046%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8021%num)) (@Eref VarOrder.T (8023%num))));(@Snode VarOrder.T (46218%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8098%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (46217%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8098%num)) (@Eref VarOrder.T (8019%num))));(@Snode VarOrder.T (46216%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46218%num)) (@Eref VarOrder.T (46217%num))));(@Snode VarOrder.T (46203%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46216%num)) (@Eref VarOrder.T (46046%num))));(@Snode VarOrder.T (46208%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46202%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (46006%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num))));(@Snode VarOrder.T (46201%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46203%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (46199%num) (@Emux VarOrder.T (@Eref VarOrder.T (46202%num)) (@Eref VarOrder.T (46201%num)) (@Econst VarOrder.T (Fuint 1) [:: true])));(@Snode VarOrder.T (46130%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46200%num)) (@Eref VarOrder.T (46199%num))))].
Definition nodes right := if right then nodes1 else nodes0.
Definition source right : VarOrder.T := if right then (8098%num) else (8099%num).
Definition wb_match right : VarOrder.T := if right then (46200%num) else (46205%num).
Definition ex_flag right : VarOrder.T := if right then (46006%num) else (46007%num).
Definition wb_flag right : VarOrder.T := if right then (46130%num) else (46181%num).
Definition frontier right rd blocked wb := [::
 (8021%num,(Fuint 1,[::true]));(8023%num,(Fuint 1,[::true]));
 (8019%num,(Fuint 5,rd));(source right,(Fuint 5,rd));
 (46202%num,(Fuint 1,[::blocked]));(wb_match right,(Fuint 1,[::wb]))].
Lemma certificate right rd blocked wb : size rd=5 -> rd<>zeros 5 ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (ex_flag right) (Fuint 1) [::~~blocked]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier right rd blocked wb) (nodes right)) &&
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (wb_flag right) (Fuint 1) [::wb && ~~blocked]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier right rd blocked wb) (nodes right))=true.
Proof.
 destruct rd as [|a [|b [|c [|d [|e [|f rest]]]]]];
 cbn [size]; intros Width Nonzero; try discriminate Width.
 destruct right,a,b,c,d,e,blocked,wb; vm_compute in Nonzero |- *; try reflexivity;
 exfalso; apply Nonzero; reflexivity.
Qed.
Theorem matching_writer_flags choices phase path te store right rd blocked wb :
 size rd=5 -> rd<>zeros 5 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier right rd blocked wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) (nodes right) ->
 Store.acc (ex_flag right) store=[::~~blocked] /\
 Store.acc (wb_flag right) store=[::wb && ~~blocked].
Proof.
 intros Width Nonzero Front Equations.
 have /andP[EX WB]:=certificate right rd blocked wb Width Nonzero.
 split.
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Front Equations EX)).
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Front Equations WB)).
Qed.
Print Assumptions matching_writer_flags.
End ForwardingWriterMatchCone.
