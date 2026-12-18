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
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortDecoderPaths CSRPortNonzero CSRPortQueueRead
 CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedIssue
 RFPortObservation RFPortCSRHistory EventPortSignals CSRPortHistoryExtras RFPortProduct.
From NutFixed Require Import DUTAdd64Cone CSRPortEventClear CSRPortEventTrace CSRPortDecoderOverride CSRPortDecoderFault.
From NutFixed Require Import CSRPortCommandTable CSRPortCommandOverride CSRPortCommandInputs CSRPortThreeView RFPortCSRRight
 CSRPortIdleTypes CSRPortIdleWiring CSRPortXRetDUT.
Module CSRPortCommandEX.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortCommandTable.CSRPortCommandTable CSRPortData.CSRPortData.
Lemma member past issue:RFCSRIssue.issued past=Some issue -> List.In issue past.
Proof.
 elim:past=>[|x xs IH];first discriminate. cbn [RFCSRIssue.issued].
 case:(is_zero _);first by move=> H;right;exact (IH H).
 move=> Eq. left. exact (Some_inj Eq).
Qed.
Lemma activated {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 Store.acc 8409%num s=[::true] -> Store.acc 8351%num s=[::false] ->
 Store.acc 8367%num s=from_nat 3 3 -> active s 76041%num=true.
Proof.
 move=> s V F U.
 have T:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 8367%num 3 Logic.eq_refl.
 have E:=CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _
  (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23013 ltac:(do 2 right;by left))) T.
 rewrite /s (CSRPortIdleWiring.CSRPortIdleWiring.n76041 snap) (CSRPortIdleWiring.CSRPortIdleWiring.n76040 snap)
 (CSRPortIdleWiring.CSRPortIdleWiring.n76486 snap) (CSRPortIdleWiring.CSRPortIdleWiring.n76511 snap)
 (CSRPortIdleWiring.CSRPortIdleWiring.n76510 snap) /active E.
 unfold s in V,F,U. by rewrite U V F.
Qed.
Lemma resolved op :
 C.fit (Fuint 7) (C.fit (Fuint 7) (zeros 7)) = zeros 7 /\
 CSRPortThreeView.CSRPortThreeView.adr (CSRPortThreeView.CSRPortThreeView.src (C.fit (Fuint 64)
 (low 64 (sext 52 (extract 31 20 (bits32 op))))))=from_nat 12 (address op).
Proof. destruct op;split;vm_compute;reflexivity. Qed.
Theorem function_code choices init start samples final x past op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start samples final (x::past) ->
 compact op=false -> instruction (Store.acc 76035%num x) = bits32 op ->
 CSRPortEventClear.CSRPortEventClear.pass (CSRPortEventTrace.CSRPortEventTrace.origin past) ->
 Store.acc 8409%num x=[::true] -> Store.acc 8351%num x=[::false] ->
 CSRPortXRetDUT.CSRPortXRetDUT.jump x (address op).
Proof.
 move=> Init Log Non Code Pass Valid Flush.
 have [prefix [prev [sample [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have Live:held Inst (lane_store v) <> zeros 64.
 { have I:Store.acc 76035%num (lane_store v)=C.fit (Fuint 64) (held Inst (lane_store v)) :=
      path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
   move=> Z. rewrite I Z in Code. destruct op;vm_compute in Code;discriminate. }
 have [_ [issue [_ [f [pkt [p [_ [Issued [Push Pos]]]]]]]]]:=
   CSRPortLoggedIssue.CSRPortLoggedIssue.origin _ _ _ _ _ _ Init Tail _ _ _ v Live.
 unfold CSRPortEventTrace.CSRPortEventTrace.origin in Pass.
 rewrite Issued (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push in Pass.
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail.
 have [Ex _]:=IssuePorts.ports _ _ _ _ _ _ _ _ _ v Tail Issued.
 have Fnc:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail Func.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail.
 subst pkt.
 have I:Store.acc 76035%num (lane_store v) = C.fit (Fuint 64) (Store.acc (output Instruction) issue) := Ex.
 rewrite I (Fields Instruction) (word_value Snap) fitted_twice in Code.
 have Pattern:=CSRPortCommandInputs.CSRPortCommandInputs.lift op _ Non Code.
 have [Unit0 Decode]:=CSRPortCommandOverride.CSRPortCommandOverride.overrides Snap p op Pattern.
 have Clear:=CSRPortEventClear.CSRPortEventClear.clear Snap p Pass.
 have [Kind OpCode]:=Decode (CSRPortDecoderFault.CSRPortDecoderFault.normal Snap p Clear).
 have [K [R Imm]]:=CSRPortCommandInputs.CSRPortCommandInputs.packet Snap p op Kind Code.
 have [pi [si [ti [es [ISnap IValue]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (member _ _ Issued) _ _ Tail.
 have UnitCode:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail Unit.
 have RightWord:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail Right.
 subst issue.
 have Bypass:=RFPortCSRRight.RFCSRRight.immediate ISnap (Logic.eq_trans (Fields SrcKind) K) (Logic.eq_trans (Fields RfSrc) R).
 change (Store.acc 8925%num (C.current_values si)=low 64 (Store.acc (output Immediate) (C.current_values si))) in Bypass.
 change (Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (Store.acc (output Op) (C.current_values si))) in Fnc.
 change (Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (output FunctionalUnit) (C.current_values si))) in UnitCode.
 change (Store.acc 8355%num (lane_store v)=C.fit (Fuint 64) (Store.acc 8925%num (C.current_values si))) in RightWord.
 rewrite (Fields Op) OpCode in Fnc. rewrite (Fields FunctionalUnit) Unit0 in UnitCode.
 rewrite (word_value Snap p) Code in Imm.
 rewrite Bypass (Fields Immediate) Imm in RightWord.
 have SV:=PCPortRegisters.PCPortRegisters.snap v.
 have [Addr [_ Fn]]:=CSRPortThreeView.CSRPortThreeView.ports SV.
 split;first exact (activated SV Valid Flush UnitCode).
 unfold lane_store in Fnc,RightWord |- *. rewrite Fn Fnc Addr RightWord. exact (resolved op).
Qed.
Print Assumptions function_code.
End CSRPortCommandEX.
