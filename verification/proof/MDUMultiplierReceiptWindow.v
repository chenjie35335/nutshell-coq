From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXWBCheckerTokenStep MDUMultiplierRequestGhost MDUResetCountdownHistory.
Module MDUMultiplierReceiptWindow.
Inductive window(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(req:MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request):nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->Prop:=
 |four:forall k older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens stores pipe
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1) (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2) (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)s2 i3 s3) (v4:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+4)s3 i4 s4) ,
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k s0 tokens stores pipe ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entry_matches choices k s0 tokens stores older i0 v0(Some req) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)1[::lo_module_0]0%num[::]s2 i3 false=Some s3 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+4)1[::lo_module_0]0%num[::]s3 i4 false=Some s4 ->
 window choices req k.+4 s4
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+3(ActualRegisterLane.ActualRegisterLane.lane_store v3)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+2(ActualRegisterLane.ActualRegisterLane.lane_store v2)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)))).
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem stage3_window choices k states tokens stores pipe:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 forall req,MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe=Some req ->window choices req k states tokens.
Proof.
 move=>History req At.
 destruct History as[ii4 init4 ka4 ia4 sa4 first4 Init4 First4|n3 old3 a3 t3 a4 t4 tok3 map3 pipe3 ent3 b3 v4 Past3 Match3 Eval4].
 - discriminate At.
 - cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3]in At.
   destruct Past3 as[ii3 init3 ka3 ia3 sa3 first3 Init3 First3|n2 old2 a2 t2 c3 u3 tok2 map2 pipe2 ent2 b2 v3 Past2 Match2 Eval3].
   + discriminate At.
   + cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2]in At.
     destruct Past2 as[ii2 init2 ka2 ia2 sa2 first2 Init2 First2|n1 old1 a1 t1 c2 u2 tok1 map1 pipe1 ent1 b1 v2 Past1 Match1 Eval2].
     * discriminate At.
     * cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1]in At.
       destruct Past1 as[ii1 init1 ka1 ia1 sa1 first1 Init1 First1|n0 old0 a0 t0 c1 u1 tok0 map0 pipe0 ent0 v0 v1 Past0 Match0 Eval1].
       -- discriminate At.
       -- cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0]in At.
          rewrite At in Match0.
          rewrite(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store b3 v3)(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store b2 v2)(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store b1 v1).
          exact(four choices req n0 old0 a0 t0 c1 u1 c2 u2 c3 u3 a4 t4 tok0 map0 pipe0 v0 v1 v2 v3 v4 Past0 Match0 Eval1 Eval2 Eval3 Eval4).
Qed.
Print Assumptions stage3_window.
End MDUMultiplierReceiptWindow.
