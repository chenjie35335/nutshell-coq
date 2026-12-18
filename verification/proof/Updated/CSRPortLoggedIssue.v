From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortIssueRegisters CSRPortIssueCapture CSRPortIssueOrigin
 CSRPortQueueRead CSRPortQueueBanks CSRPortQueuePush CSRPortQueueStep CSRPortQueueCursor CSRPortQueueOrigin PCPortQueue
 RFPortObservation RFPortCSRHistory RFPortCSRPush.
Module CSRPortLoggedIssue.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma run choices start xs final stores :
 logged choices start xs final stores -> ProtocolRun.execute choices start xs final.
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Old IH Eval Root];first reflexivity.
 rewrite /ProtocolRun.execute -cats1 R.execute_samples_append add0n. unfold ProtocolRun.execute in IH.
 rewrite IH. exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.
Lemma packet choices init start xs final stores f :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final stores ->
 forall phase sample states (v:edge_view choices phase final sample states),
 retained (Instruction,f) (lane_store v) <> zeros 64 ->
 exists src p, RFCSRPush.written f stores=Some (src,p).
Proof.
 move=> Init Log. induction Log as [|prefix previous prior sample states st Old IH Eval Root];move=> phase i s v NZ.
 - have [z [At [_ Zero]]]:=CSRPortQueueOrigin.CSRPortQueueOrigin.initialized f _ _ _ Init.
   exfalso. apply NZ. rewrite /retained /fitted (CSRPortQueueBanks.CSRPortQueueBanks.carry v _ _ At) Zero. reflexivity.
 - have [w _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst st.
   change (exists src p, RFCSRPush.written f (lane_store w::prior)=Some (src,p)).
   cbn [RFCSRPush.written].
   case Rst:(is_zero (Store.acc 2%num (lane_store w))); last exact (False_rect _ (NZ (CSRPortQueueStep.CSRPortQueueStep.cleared w v f Rst))).
   have Step:=CSRPortQueueStep.CSRPortQueueStep.step w v f Rst Instruction.
   have Port:select_source f (lane_store w) (view_types w)=RFCSRPush.select f (lane_store w)
     := RFCSRPush.port (PCPortRegisters.PCPortRegisters.snap w) f.
   rewrite Port in Step.
   case Select:(RFCSRPush.select f (lane_store w))=>[p|] in Step.
   + rewrite Select. exists (lane_store w),p. reflexivity.
   + rewrite Select. apply (IH _ _ _ w). by rewrite -Step.
Qed.
Import CSRPortIssueCapture.CSRPortIssueCapture CSRPortIssueRegisters.CSRPortIssueRegisters.
Theorem origin choices init start xs final stores :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final stores ->
 forall phase sample states (v:edge_view choices phase final sample states),
 held Inst (lane_store v) <> zeros 64 ->
 exists stalls issue tail f pkt p,
 stores=cat stalls (issue::tail) /\
 RFCSRIssue.issued stores=Some issue /\
 RFCSRPush.issued f stores=Some (pkt,p) /\
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f.
Proof.
 move=> Init Log. induction Log as [|prefix previous prior sample states st Old IH Eval Root];move=> phase i s v NZ.
 - have [z [At [_ Zero]]]:=CSRPortIssueOrigin.CSRPortIssueOrigin.initial _ _ _ Init.
   have P:=N.all_list_member _ _ _ _ paths (listed Inst).
   have Eq:=path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ P.
   have Carry:=carry v Inst z At.
   exfalso. apply NZ. unfold held,lane_store. unfold lane_store in Carry. by rewrite Eq Carry Zero.
 - have [w _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst st.
   have [Hold Fire]:=locked w v.
   case En:(is_zero (Store.acc 8924%num (lane_store w))).
   + have OldNZ:held Inst (lane_store w) <> zeros 64 by rewrite -(Hold En Inst).
     have [stalls [issue [tail [f [pkt [p [Stores [Issued [Push Pos]]]]]]]]]:=IH _ _ _ w OldNZ.
     exists (lane_store w::stalls),issue,tail,f,pkt,p. split;first by rewrite Stores.
     unfold lane_store in En. cbn [RFCSRIssue.issued RFCSRPush.issued]. rewrite En.
     exact (conj Issued (conj Push Pos)).
   + have [f Pos]:=CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ prefix Init _ _ _ _ w (run _ _ _ _ _ Old).
     have W:=joint (PCPortRegisters.PCPortRegisters.snap w) f Pos Instruction.
     have Nonzero:retained (Instruction,f) (lane_store w) <> zeros 64.
     { move=> Z. apply NZ. rewrite (Fire En Inst).
       change (C.fit (Fuint 64) (Store.acc (output Instruction) (lane_store w)) = zeros 64).
       have T:Store.acc (output Instruction) (lane_store w) = retained (Instruction,f) (lane_store w):=W.
       by rewrite T Z. }
     have [pkt [p Push]]:=packet _ _ _ _ _ _ f Init Old _ _ _ w Nonzero.
     exists [::],(lane_store w),prior,f,pkt,p. split;first reflexivity.
     unfold lane_store in En. cbn [RFCSRIssue.issued RFCSRPush.issued]. rewrite En.
     exact (conj Logic.eq_refl (conj Push Pos)).
Qed.
Print Assumptions origin.
End CSRPortLoggedIssue.
