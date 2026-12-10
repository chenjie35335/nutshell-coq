From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTAddWenFlow ValueFlowCertificates ValueFlowTypedTargets.
Module LSUWriteIntentFlow.
Definition nodes := DUTAddWenFlow.dut_add_wen_nodes.
Definition frontier(flush valid csrfix:bool) := [::(7951%num,(Fuint 1,[::flush]));(7963%num,(Fuint 1,[::true]));(7967%num,(Fuint 3,from_nat 3 1));(8009%num,(Fuint 1,[::valid]));(41523%num,(Fuint 1,[::false]));(41526%num,(Fuint 1,[::false]));(41787%num,(Fuint 1,[::csrfix]));(41798%num,(Fuint 1,[::false]))].
Lemma certificate flush valid csrfix :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 41698%num(Fuint 1)[::true](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier flush valid csrfix)nodes)=true.
Proof. destruct flush,valid,csrfix;vm_compute;reflexivity. Qed.
Theorem from_frontiers choices phase path te store flush valid csrfix :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store(frontier flush valid csrfix) ->
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store)nodes ->
 TE.vtyp 41698%num te=Fuint 1 /\ Store.acc 41698%num store=[::true].
Proof.
 move=>Frontiers Equations.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations(certificate flush valid csrfix)).
Qed.
Print Assumptions from_frontiers.
End LSUWriteIntentFlow.
