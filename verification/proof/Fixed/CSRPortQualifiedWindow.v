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
From NutFixed Require Import CSRPortOperands CSRPortPlainChoose CSRPortPlainIdle CSRPortSelectors
 CSRPortPlainInduct CSRPortPlainOther CSRPortPlainDecision CSRPortQualified CSRPortMisaHistory
 CSRPortZeroHistory CSRPortTransaction CSRPortOwnedOperation CSRPortResetLift CSRPortResetRun RFPortJoint.
From NutFixed Require FixedCSRXLen.
From NutFixed Require Import CSRPortCandidate CSRPortWritePolicy CSRPortQuietSlots CSRPortPlainAccess CSRPortPlainFrame CSRPortPlainRead.
From NutFixed Require Import CSRPortJointOperand CSRPortDeniedStep CSRPortPlainOmit.
From NutFixed Require CSRPortMisaStep CSRPortIRQPorts.
Module CSRPortQualifiedWindow.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortTransaction.CSRPortTransaction CSRPortSelectors.CSRPortSelectors
 CSRPortPlainDecision.CSRPortPlainDecision CSRPortPlainInduct.CSRPortPlainInduct.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition finish xs i0 i1 i2 : seq C.sample := rcons (rcons (rcons xs i0) i1) i2.
Definition obligation accept choices start samples final x y :=
 (CSRPortPlainOther.CSRPortPlainOther.unrelated y ->
   CSRPortData.CSRPortData.active x 76042%num = true \/
   is_zero (CSRPortPlainIdle.CSRPortPlainIdle.candidate x) = true) /\
 (forall f, fetched f y ->
    selected y ->
    (CSRPortPlainAccess.CSRPortPlainAccess.denied y = false ->
       CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y = true ->
       Store.acc 8366%num x <> zeros 7) /\
    (Store.acc 8366%num x <> zeros 7 ->
       CSRPortPlainAccess.CSRPortPlainAccess.privilege_prior x y /\
       (CSRPortPlainAccess.CSRPortPlainAccess.denied y = false ->
       CSRPortJointOperand.CSRPortJointOperand.needs accept choices start samples final x f))).
Lemma extend choices start xs prev sample states :
 ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
 ProtocolRun.execute choices start (rcons xs sample) states.
Proof.
 rewrite /ProtocolRun.execute -cats1 R.execute_samples_append add0n.
 move=> -> E.
 exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) E).
Qed.
Lemma listed (r:CSRPortPlainRead.CSRPortPlainRead.port) :
 List.In (CSRPortPlainRead.CSRPortPlainRead.number r) CSRPortPlainOmit.CSRPortPlainOmit.ids.
Proof.
 destruct r; unfold CSRPortPlainOmit.CSRPortPlainOmit.ids.
 - do 0 right;left;reflexivity.
 - do 1 right;left;reflexivity.
 - do 2 right;left;reflexivity.
 - do 3 right;left;reflexivity.
 - do 4 right;left;reflexivity.
 - do 5 right;left;reflexivity.
 - do 6 right;left;reflexivity.
 - do 7 right;left;reflexivity.
 - do 8 right;left;reflexivity.
 - do 9 right;left;reflexivity.
 - do 10 right;left;reflexivity.
 - do 11 right;left;reflexivity.
Qed.
Section Triple.
Context {choices} {xs:seq C.sample} {older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices (F.Cycle (size xs)) older i0 s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem transition accept (Valid:RFJoint.proved accept) inputs result init start :
 generated_lo_run choices inputs = Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs older ->
 size xs < R.input_count inputs -> i0 = ResetExecution.ResetExecution.P.cycle_sample inputs (size xs) ->
 C.lookup 2%num (head i0 xs) = Some [::true] ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 C.lookup 2%num i1 = Some [::false] ->
 obligation accept choices start (finish xs i0 i1 i2) s2 x y ->
 conditional (Some s0) (Some s1) s2.
Proof.
 move=> Run Init Trace Bound Sample High EX Mid WB Low [Inactive Active] Prior.
 have Grant:CSRPortPlainChoose.CSRPortPlainChoose.issue (Some x) y.
 { case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[N|[f Fetch]].
   - exact (CSRPortPlainChoose.CSRPortPlainChoose.idle _ _
       (CSRPortPlainIdle.CSRPortPlainIdle.idle (PCPortRegisters.PCPortRegisters.snap v) (Inactive N)) N).
   case Z:(Store.acc 8366%num x == zeros 7).
   - have [Frame _]:=CSRPortPlainFrame.CSRPortPlainFrame.evidence v w u inputs result init start xs f
       Run Init Trace Bound Sample EX Mid WB Fetch.
     have [_ [_ [_ [_ [_ [Len [Size _]]]]]]]:=Frame.
     have Silent:is_zero (CSRPortCandidate.CSRPortCandidate.candidate x) = true.
     { case Hit:(is_zero (CSRPortCandidate.CSRPortCandidate.candidate x));first reflexivity.
       have [_ [_ [_ NZ]]]:=CSRPortCandidate.CSRPortCandidate.decode (PCPortRegisters.PCPortRegisters.snap v) Hit.
       exact (False_rect _ (NZ (eqP Z))). }
     apply CSRPortQuietSlots.CSRPortQuietSlots.requests. move=> n Member. split.
     + exact (CSRPortPlainIdle.CSRPortPlainIdle.idle (PCPortRegisters.PCPortRegisters.snap v) (or_intror Silent)).
     + rewrite (CSRPortWritePolicy.CSRPortWritePolicy.route f y n (proj1 Fetch) (proj2 Fetch))
         /CSRPortWritePolicy.CSRPortWritePolicy.accepted.
       case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n);last by rewrite andbF.
       change (List.In n (List.map CSRPortPlainRead.CSRPortPlainRead.number CSRPortPlainChoose.CSRPortPlainChoose.ports)) in Member.
       have [r [Eq _]]:=proj1 (List.in_map_iff CSRPortPlainRead.CSRPortPlainRead.number CSRPortPlainChoose.CSRPortPlainChoose.ports n) Member. subst n.
       have Addr:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address _ _ Len Hit.
       have Per:=CSRPortPlainAccess.CSRPortPlainAccess.access (PCPortRegisters.PCPortRegisters.snap u) f _
         (CSRPortPlainDecision.CSRPortPlainDecision.member r) Addr.
       have Selected:selected y by exists r.
       have Limit:=proj1 (Active f Fetch Selected).
       change (CSRPortWritePolicy.CSRPortWritePolicy.permit f y = (~~ CSRPortPlainAccess.CSRPortPlainAccess.denied y && CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y)) in Per.
       rewrite Per. case Bad:(CSRPortPlainAccess.CSRPortPlainAccess.denied y);first reflexivity. case Request:(CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y);last reflexivity.
       exact (False_rect _ (Limit Bad Request (eqP Z))).
   have NZ:Store.acc 8366%num x <> zeros 7 by move=> Eq;rewrite Eq eqxx in Z.
   have [[Same [Len En]] Build]:=CSRPortQualified.CSRPortQualified.dispatch v w u inputs result init start xs f
      Run Init Trace Bound Sample EX Mid WB Fetch NZ.
   case Bad:(CSRPortPlainAccess.CSRPortPlainAccess.denied y).
   - case:(CSRPortPlainChoose.CSRPortPlainChoose.decide y)=>[Selected|Out].
     + have [Frame _]:=CSRPortPlainFrame.CSRPortPlainFrame.evidence v w u inputs result init start xs f
         Run Init Trace Bound Sample EX Mid WB Fetch.
       have [_ [_ [_ [_ [Width _]]]]]:=Frame.
       have Priv:=proj1 ((proj2 (Active f Fetch Selected)) NZ).
       exact (CSRPortDeniedStep.CSRPortDeniedStep.requests (PCPortRegisters.PCPortRegisters.snap v)
         (PCPortRegisters.PCPortRegisters.snap u) f (CSRPortOwnedOperation.CSRPortOwnedOperation.operands v EX)
         Fetch Same Width Priv Bad).
     + apply (CSRPortPlainChoose.CSRPortPlainChoose.choose _ _ _ Fetch Same Len En).
       move=> [r Hit]. exfalso. exact (Out (CSRPortPlainRead.CSRPortPlainRead.number r)
          (listed r) Hit).
   apply (CSRPortPlainChoose.CSRPortPlainChoose.choose _ _ _ Fetch Same Len En).
   move=> Selected. have [Limit SourceReq]:=Active f Fetch Selected.
   have [Auth Source]:=SourceReq NZ.
   have E0:=extend _ _ _ _ _ _ Trace EX.
   have Mode:FixedCSRXLen.FixedCSRXLen.rv64 y.
   { have First:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset s0.
     { move:E0 High. generalize xs. move=> [|first rest] E0 High.
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ i0 [::] _ Init High E0).
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first (rcons rest i0) _ Init High E0). }
     have [Saved1 _]:=CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ First Mid.
     have Data:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved1 WB) _ (view_root u).
     by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /lane_store Data. }
   have G:=CSRPortJointOperand.CSRPortJointOperand.window accept Valid choices init start xs older
     i0 s0 i1 s1 i2 s2 v w u f Init Trace EX Mid WB Low Fetch NZ (Source Bad).
   exact (Build Selected Prior Mode Auth G). }
 unfold requests3,CSRPortResetLift.CSRPortResetLift.monitored,CSRPortResetRun.CSRPortResetRun.values.
 rewrite (view_root u) (view_root v). exact Grant.
Qed.
End Triple.
Print Assumptions transition.
End CSRPortQualifiedWindow.
