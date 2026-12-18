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
From NutFixed Require Import CSRPortRS1Prior CSRPortRS1Bank CSRPortZeroHistory CSRPortOpcode
 CSRPortReadSources RFPortJoint RFPortObservation RFPortRun DUTAdd64Cone.
From NutFixed Require Import RFPortJointOperands CSRPortThreeView CSRPortTransaction.
From NutFixed Require Import CSRPortLoggedGrant CSRPortLoggedPacket CSRPortOwnedOperation
 CSRPortResetFacts RFPortForwardHazard RFPortCSRHistory RFPortStorage CSRPortOperands.
Module CSRPortJointOperand.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* The GPR ledger refers to the prefix preceding this instruction's write.
   Only register-source forms need the issue/forwarding invariant. *)
Definition needed accept choices start samples final x :=
 forall u w past, RFObservation.logged choices start samples final (u::w::x::past) ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (u::w::x::past) /\
 (forall stalls issue tail,
    past=cat stalls (issue::tail) ->
    List.Forall (fun z=>is_zero (Store.acc 8924%num z) = true) stalls ->
    RFCSRIssue.issued past=Some issue ->
    RFForwardHazard.eligible false issue (x::stalls)).
Definition needs accept choices start samples final x f :=
 match f with RW | RS | RC=>needed accept choices start samples final x | _=>True end.
Lemma raw {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let x:=C.current_values state in Store.acc 76039%num x=Store.acc (RFJointOperands.port true false) x.
Proof.
 move=> x. unfold x.
 have A:=path_value snap _ _ _ _ CSRPortThreeView.CSRPortThreeView.left_arg.
 have B:=path_value snap _ _ _ _ (RFJointOperands.route true false).
 exact (Logic.eq_trans A (Logic.eq_sym B)).
Qed.
Theorem window accept (Valid:RFJoint.proved accept) choices init start (xs:seq C.sample) older i0 s0 i1 s1 i2 s2
 (v:edge_view choices (F.Cycle (size xs)) older i0 s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 i2 s2) op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 C.lookup 2%num i1 = Some [::false] ->
 CSRPortTransaction.CSRPortTransaction.fetched op (lane_store u) ->
 Store.acc 8366%num (lane_store v) <> zeros 7 ->
 needs accept choices start (rcons (rcons (rcons xs i0) i1) i2) s2 (lane_store v) op ->
 CSRPortReadSources.CSRPortReadSources.gpr op (lane_store v) (lane_store u).
Proof.
 move=> Init Trace EX Mid WB Low Fetch NZ H.
 have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ i1 s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ i2 s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Reg : needed accept choices start (rcons (rcons (rcons xs i0) i1) i2) s2 (lane_store v) ->
   Store.acc 76039%num (lane_store v)=Store.acc 30773%num (lane_store u).
 { move=> Rule. have [Earlier Grant]:= Rule (lane_store u) (lane_store w) past D.
   have [state [Root [Reset _]]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Mid Low.
   rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst state.
   have Live:is_zero (Store.acc 8544%num (lane_store w))=true.
   { change (~~is_zero (Store.acc 76042%num (C.current_values (view_state w))) = false) in Reset.
     have Snap:=RFStorage.snapshot w.
     rewrite (path_value Snap _ _ _ _ CSRPortMasterPath.CSRPortMasterPath.master) in Reset.
     unfold lane_store. rewrite (path_value Snap _ _ _ _ CSRPortLoggedGrant.CSRPortLoggedGrant.reset_path). exact (negbFE Reset). }
   have [Word [_ [Index _]]]:=CSRPortTransaction.CSRPortTransaction.align v w u op
     (CSRPortOwnedOperation.CSRPortOwnedOperation.operands u WB) Fetch.
   have Code:=proj2 Fetch. rewrite Word in Code.
   have [stalls [issue [tail [f [pkt [p [Split [Quiet [Issued [Push [Pos [Pattern Operating]]]]]]]]]]]]:=
     CSRPortLoggedPacket.CSRPortLoggedPacket.ownership _ _ _ _ _ _ _ _ Init A Code NZ.
   have [Kind Addr]:=CSRPortLoggedGrant.CSRPortLoggedGrant.source _ _ _ _ _ _ _ _ _ _ op A Issued Push Pos Pattern Operating.
   have Pulse:RFJointOperands.issued false (lane_store u) (lane_store w) [::] (lane_store v) past.
   { exists stalls,issue,tail. split;first exact Split. split;first exact Issued.
     split;first exact Kind. split.
     - change (to_nat (Store.acc 8499%num issue)=to_nat (Store.acc 26367%num (lane_store u))).
       by rewrite Addr Index.
     - exact (conj Live (Grant _ _ _ Split Quiet Issued)). }
   have E:=RFJointOperands.operand accept Valid choices init start _ s2 (lane_store u) (lane_store w)
      [::] (lane_store v) past true false Init D Earlier Pulse.
   exact (Logic.eq_trans (raw (PCPortRegisters.PCPortRegisters.snap v)) (Logic.eq_sym E)). }
 destruct op;try exact Logic.I;exact (Reg H).
Qed.
Print Assumptions window.
End CSRPortJointOperand.
