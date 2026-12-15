(* Pending the frozen Stage 2 EXWBLegalInstructionRun and its owner history.
   Use the prefix ending at WB so that the token follows from commit. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require EXWBLegalInstructionRun.
From NutProof Require IMCExceptionFaultOwnerCommit IMCExceptionFaultOwnerWord.
Module IMCExceptionFaultOwnerHistory.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Local Opaque lo_module_0_stmts OX_R.eval_module.
Theorem committed_encoding {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2)
 inputs initial sample samples future :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::]
    (head (OX_C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some s1 ->
 Store.acc 9772%num (lane_store obs) = [::true] ->
 Store.acc 8454%num (lane_store obs) = zext 32 (Store.acc 9773%num (lane_store obs)).
Proof.
 move=> Prefix Init Along Run Commit.
 have [_ [WB [_ [Word Input]]]] :=
   IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.committed_instruction ex wb obs Commit.
 have [last [tokens [stores [state [Root [_ [[_ [Occupied _]] [_ Legal]]]]]]]] :=
   EXWBLegalInstructionRun.EXWBLegalInstructionRun.execute_legal_instructions
     choices inputs initial sample samples future s1 Prefix Init Along Run.
 rewrite (view_root wb) in Root. inversion Root; subst state.
 change (occupied (wb_token tokens) = ~~ is_zero (Store.acc 7921%num (lane_store wb))) in Occupied.
 rewrite WB in Occupied.
 destruct (wb_token tokens) as [id|] eqn:At; last discriminate Occupied.
 have [k [store [Capture [_ E]]]] := Legal id ltac:(first [exact At | reflexivity]).
 destruct Capture as [older' [i' [s' [entry [front [_ [Same _]]]]]]].
 subst store. rewrite Input Word.
 change (Store.acc 7920%num (lane_store wb) =
    OX_C.fit (Fuint 64) (Store.acc 47213%num (lane_store front))) in E.
 rewrite E. exact (IMCExceptionFaultOwnerWord.IMCExceptionFaultOwnerWord.owner_encoding front).
Qed.
End IMCExceptionFaultOwnerHistory.
