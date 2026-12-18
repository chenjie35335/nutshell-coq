From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortOwnerTypes CSRPortOwnerFlow DUTAdd64Cone CSRPortLocal CSRZero.
From NutFixed Require Import CSRPortCandidate CSRPortLaunch CSRPortResetFacts CSRPortForward CSRPortIssueEnable.
Module CSRPortUnitRetire.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters EventPortCommit.EventPortCommit
 CSRPortForward.CSRPortForward CSRPortIssueEnable.CSRPortIssueEnable.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma front : Store.acc 76041%num s=CSRPortCandidate.CSRPortCandidate.front
 (Store.acc 8367%num s) (Store.acc 8409%num s) (Store.acc 8351%num s) /\ Store.acc 75992%num s=[::false].
Proof.
 have T8351 := Width.widths snap (8351%num) 1 Logic.eq_refl.
 have T8367 := Width.widths snap (8367%num) 3 Logic.eq_refl.
 have T8409 := Width.widths snap (8409%num) 1 Logic.eq_refl.
 have T75980 := Width.widths snap (75992%num) 1 Logic.eq_refl.
 have T76025 := Width.widths snap (76037%num) 7 Logic.eq_refl.
 have T76027 := Width.widths snap (76039%num) 64 Logic.eq_refl.
 have T76029 := Width.widths snap (76041%num) 1 Logic.eq_refl.
 have T76474 := Width.widths snap (76486%num) 1 Logic.eq_refl.
 have T76498 := Width.widths snap (76510%num) 1 Logic.eq_refl.
 have T76499 := Width.widths snap (76511%num) 1 Logic.eq_refl.
 have T76500 := Width.widths snap (76512%num) 1 Logic.eq_refl.
 have E76028 := S.nodes snap _ _ (member lo_module_0_stmt_23042 ltac:(do 33 right;by left)).
 have E76474 := S.nodes snap _ _ (member lo_module_0_stmt_23016 ltac:(do 34 right;by left)).
 have E76499 := S.nodes snap _ _ (member lo_module_0_stmt_23014 ltac:(do 35 right;by left)).
 have E76498 := S.nodes snap _ _ (member lo_module_0_stmt_23015 ltac:(do 36 right;by left)).
 have E76500 := S.nodes snap _ _ (member lo_module_0_stmt_23013 ltac:(do 37 right;by left)).
 have /andP[A B] := flags.
 have [y75980 [K75980 V75980]] := S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_23584 ltac:(do 39 right;by left)) A).
 change (Some [::false] = Some y75980) in K75980.
 rewrite -(Some_inj K75980) T75980 in V75980.
 have [y76029 [K76029 V76029]] := S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_23539 ltac:(do 38 right;by left)) B).
 change (Some (Store.acc 76040%num s) = Some y76029) in K76029.
 rewrite -(Some_inj K76029) T76029 in V76029.
 have V76028 := Flow.link _ _ _ _ _ _ _ E76028 T76474.
 have V76474 := binary _ _ _ _ _ _ _ _ _ _ E76474 T76499 T76498.
 have V76499 := binary _ _ _ _ _ _ _ _ _ _ E76499 T76500 T8409.
 have V76498 := Decode.right _ _ _ _ _ _ _ _ _ _ E76498 T8351.
 have V76500 := Decode.right _ _ _ _ _ _ _ _ _ _ E76500 T8367.
 split;last exact V75980.
 by rewrite V76029 V76028 V76474 V76499 V76498 V76500.
Qed.
Lemma valid : is_zero (Store.acc 76041%num s)=false -> Store.acc 7567%num s=[::true].
Proof.
 rewrite (proj1 front). move=> Hit.
 have U:size (Store.acc 8367%num s) = 3 by rewrite (path_value snap _ _ _ _ CSRPortCandidate.CSRPortCandidate.unit_route) fit_uint_low size_low.
 have V:size (Store.acc 8409%num s) = 1 by rewrite (path_value snap _ _ _ _ entry) fit_uint_low size_low.
 have F:size (Store.acc 8351%num s) = 1 by rewrite (path_value snap _ _ _ _ flush) fit_uint_low size_low.
 have [Unit [Entry Flush]]:=CSRPortCandidate.CSRPortCandidate.ready _ _ _ U V F Hit.
 have [_ X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93481 ltac:(by left))) Logic.eq_refl.
 have [_ Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93613 ltac:(do 6 right;by left))) Logic.eq_refl.
 have Same:Store.acc 8350%num s = Store.acc 8920%num s by rewrite X Y.
 have Len:size (Store.acc 8920%num s) = 1.
 { have [T Eq]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93481 ltac:(by left))) Logic.eq_refl.
   by rewrite Eq fit_uint_low size_low. }
 rewrite (path_value snap _ _ _ _ flush) Same (dut_fit_at_width _ _ Len) in Flush.
 by rewrite (proj2 (valid_mux snap)) Flush (CSRPortLaunch.CSRPortLaunch.actual snap Unit Entry).
Qed.
End Runtime.
Theorem forward {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 CSRPortData.CSRPortData.active (lane_store v) 76042%num = false ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 C.lookup 2%num i1 = Some [::false] ->
 is_zero (Store.acc 76041%num (lane_store v)) = false ->
 CSRPortData.CSRPortData.active (lane_store u) 11610%num = true.
Proof.
 move=> Clear Mid Low Hit.
 have [state [Root [Reset _]]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Mid Low.
 rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst state.
 have snap:=PCPortRegisters.PCPortRegisters.snap v.
 have WB:=sent v ValidWB w Clear (proj1 (valid_mux snap)) (valid snap Hit).
 have W:=PCPortRegisters.PCPortRegisters.snap w.
 have En:Store.acc 8321%num (lane_store w) = [::true].
 { cbn [reg lane_store] in WB. unfold lane_store. by rewrite (path_value W _ _ _ _ wb_valid) WB. }
 have /andP[_ /andP[A _]]:=bits1.
 have Last:=sent w ValidCommit u Reset (wire W _ _ A) En.
 have Y:=commit (PCPortRegisters.PCPortRegisters.snap u) Last.
 by rewrite /CSRPortData.CSRPortData.active /lane_store Y.
Qed.
Print Assumptions forward.
End CSRPortUnitRetire.
