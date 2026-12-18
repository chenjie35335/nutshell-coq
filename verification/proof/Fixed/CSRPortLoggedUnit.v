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
From NutFixed Require Import CSRPortIssueRegisters CSRPortIssueCapture CSRPortIssueOrigin
 CSRPortQueueRead CSRPortQueueBanks CSRPortQueuePush CSRPortQueueStep CSRPortQueueCursor CSRPortQueueOrigin PCPortQueue
 RFPortObservation RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require CSRPortUnitReset.
Module CSRPortLoggedUnit.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma initialized f choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (CSRPortQueueBanks.CSRPortQueueBanks.reg (FunctionalUnit,f)) (C.current_values st) = zeros 3 /\
 Store.acc (CSRPortQueueBanks.CSRPortQueueBanks.reg (FunctionalUnit,f)) (C.next_registers st) = zeros 3.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ CSRPortQueueBanks.CSRPortQueueBanks.checked (CSRPortQueueBanks.CSRPortQueueBanks.listed (FunctionalUnit,f)).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (CSRPortQueueBanks.CSRPortQueueBanks.declared (FunctionalUnit,f)) Q Frame Init).
Qed.
Lemma initial choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (CSRPortIssueRegisters.CSRPortIssueRegisters.reg CSRPortIssueRegisters.CSRPortIssueRegisters.Unit) (C.current_values st) = zeros 3 /\
 Store.acc (CSRPortIssueRegisters.CSRPortIssueRegisters.reg CSRPortIssueRegisters.CSRPortIssueRegisters.Unit) (C.next_registers st) = zeros 3.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ CSRPortIssueRegisters.CSRPortIssueRegisters.checked (CSRPortIssueRegisters.CSRPortIssueRegisters.listed CSRPortIssueRegisters.CSRPortIssueRegisters.Unit).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (CSRPortIssueRegisters.CSRPortIssueRegisters.declared CSRPortIssueRegisters.CSRPortIssueRegisters.Unit) Q Frame Init).
Qed.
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
 retained (FunctionalUnit,f) (lane_store v) <> zeros 3 ->
 exists src p, RFCSRPush.written f stores=Some (src,p).
Proof.
 move=> Init Log. induction Log as [|prefix previous prior sample states st Old IH Eval Root];move=> phase i s v NZ.
 - have [z [At [_ Zero]]]:=initialized f _ _ _ Init.
   exfalso. apply NZ. rewrite /retained /fitted (CSRPortQueueBanks.CSRPortQueueBanks.carry v _ _ At) Zero. reflexivity.
 - have [w _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst st.
   change (exists src p, RFCSRPush.written f (lane_store w::prior)=Some (src,p)).
   cbn [RFCSRPush.written].
   case Rst:(is_zero (Store.acc 2%num (lane_store w))); last exact (False_rect _ (NZ (CSRPortUnitReset.CSRPortUnitReset.cleared w v f Rst))).
   have Step:=CSRPortQueueStep.CSRPortQueueStep.step w v f Rst FunctionalUnit.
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
 held Unit (lane_store v) <> zeros 3 ->
 exists stalls issue tail f pkt p,
 stores=cat stalls (issue::tail) /\
 RFCSRIssue.issued stores=Some issue /\
 RFCSRPush.issued f stores=Some (pkt,p) /\
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f.
Proof.
 move=> Init Log. induction Log as [|prefix previous prior sample states st Old IH Eval Root];move=> phase i s v NZ.
 - have [z [At [_ Zero]]]:=initial _ _ _ Init.
   have P:=N.all_list_member _ _ _ _ paths (listed Unit).
   have Eq:=path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ P.
   have Carry:=carry v Unit z At.
   exfalso. apply NZ. unfold held,lane_store. unfold lane_store in Carry. by rewrite Eq Carry Zero.
 - have [w _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst st.
   have [Hold Fire]:=locked w v.
   case En:(is_zero (Store.acc 8924%num (lane_store w))).
   + have OldNZ:held Unit (lane_store w) <> zeros 3 by rewrite -(Hold En Unit).
     have [stalls [issue [tail [f [pkt [p [Stores [Issued [Push Pos]]]]]]]]]:=IH _ _ _ w OldNZ.
     exists (lane_store w::stalls),issue,tail,f,pkt,p. split;first by rewrite Stores.
     unfold lane_store in En. cbn [RFCSRIssue.issued RFCSRPush.issued]. rewrite En.
     exact (conj Issued (conj Push Pos)).
   + have [f Pos]:=CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ prefix Init _ _ _ _ w (run _ _ _ _ _ Old).
     have W:=joint (PCPortRegisters.PCPortRegisters.snap w) f Pos FunctionalUnit.
     have Nonzero:retained (FunctionalUnit,f) (lane_store w) <> zeros 3.
     { move=> Z. apply NZ. rewrite (Fire En Unit).
       change (C.fit (Fuint 3) (Store.acc (output FunctionalUnit) (lane_store w)) = zeros 3).
       have T:Store.acc (output FunctionalUnit) (lane_store w) = retained (FunctionalUnit,f) (lane_store w):=W.
       by rewrite T Z. }
     have [pkt [p Push]]:=packet _ _ _ _ _ _ f Init Old _ _ _ w Nonzero.
     exists [::],(lane_store w),prior,f,pkt,p. split;first reflexivity.
     unfold lane_store in En. cbn [RFCSRIssue.issued RFCSRPush.issued]. rewrite En.
     exact (conj Logic.eq_refl (conj Push Pos)).
Qed.
Print Assumptions origin.
End CSRPortLoggedUnit.
