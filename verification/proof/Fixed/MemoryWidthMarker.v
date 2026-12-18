From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows ActualEdgeSnapshot
 LSURequestCaptureSlim LSUIdleHistory LSUResponseRegister LSURequestBus LSUWaitStable
 RFPortJointReadPrior RFPortJointTokenFirst RFPortJointReadReset RFPortJointBusyHistory
 RFPortJointReadCommand RFPortJointExitRun RFPortJointAlignFunc CSRPortIssueRegisters
 MemoryReportFlagBits MemoryReportFlagStep MemoryReportFlagCone MemoryReportReadAdvance.
Module MemoryWidthMarker.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples RFJointReadPrior.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table R.eval_module.
Definition flags (s:Store.t) (b:bool):=
 Store.acc 13%num s=[::~~b] /\ Store.acc 11%num s=[::b].
Definition fresh (s:Store.t) (b:bool):=
 Store.acc 1835%num s=[::~~b] /\ Store.acc 1852%num s=[::b].
Definition tag s:=extract 3 3 (C.fit (Fuint 7) (Store.acc 8366%num s)).
(* This is the already existing RFJointStoreReject.commands statement.
   Keeping this argument parametric avoids importing the full GPR proof here. *)
Definition writes:=
 forall choices phase states st te, S.snapshot choices phase states st te ->
 let s:=C.current_values st in
 Store.acc 80196%num s=[::true] -> Store.acc 80174%num s=[::true] ->
 extract 3 3 (Store.acc 80169%num s)=[::true] -> fresh s true.
Lemma update (b r w rr wr:bool) :
 (([::rr]=[::~~b] /\ [::wr]=[::b]) \/
  (is_zero [::rr]=true /\ is_zero [::wr]=true /\ [::r]=[::~~b] /\ [::w]=[::b])) ->
 [::MemoryReportFlagCone.MemoryReportFlagCone.next_read r w rr wr false]=[::~~b] /\
 [::MemoryReportFlagCone.MemoryReportFlagCone.next_write r w rr wr false]=[::b].
Proof.
 move=>[[A B]|[A [B [X Y]]]].
 - injection A as AR. injection B as BW. subst rr wr. destruct b;split;reflexivity.
 destruct rr;first discriminate A. destruct wr;first discriminate B. exact (conj X Y).
Qed.
Lemma marked_next choices init start xs ph prev i states (v:edge_view choices ph prev i states) b:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs prev ->
 is_zero (Store.acc 2%num (lane_store v))=true ->
 is_zero (Store.acc 1808%num (lane_store v))=true ->
 (fresh (lane_store v) b \/
  (is_zero (Store.acc 1835%num (lane_store v))=true /\
   is_zero (Store.acc 1852%num (lane_store v))=true /\ flags (lane_store v) b)) ->
 flags (C.next_registers (view_state v)) b.
Proof.
 move=> Init Exec Normal Quiet V.
 have [r [w [rr [wr [response Front]]]]]:=MemoryReportFlagBits.MemoryReportFlagBits.frontier
   choices init start xs Init ph prev i states v Exec.
 have R0:=MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
   13%num (Fuint 1) [::r] Front ltac:(by left).
 have W0:=MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
   11%num (Fuint 1) [::w] Front ltac:(right;by left).
 have R1:=MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
   1835%num (Fuint 1) [::rr] Front ltac:(do 2 right;by left).
 have W1:=MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
   1852%num (Fuint 1) [::wr] Front ltac:(do 3 right;by left).
 have Resp:=MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
   1808%num (Fuint 1) [::response] Front ltac:(do 4 right;by left).
 rewrite Resp in Quiet. destruct response;first discriminate Quiet.
 have NR:=MemoryReportFlagStep.MemoryReportFlagStep.next_value v true r w rr wr false Front.
 have NW:=MemoryReportFlagStep.MemoryReportFlagStep.next_value v false r w rr wr false Front.
 cbn [MemoryReportFlagStep.MemoryReportFlagStep.reg MemoryReportFlagStep.MemoryReportFlagStep.reset
  MemoryReportFlagStep.MemoryReportFlagStep.next_bit] in NR,NW.
 rewrite /flags NR NW Normal. unfold fresh,flags in V.
 rewrite R0 W0 R1 W1 in V.
 exact (update b r w rr wr V).
Qed.
Section History.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (start:C.circuit_state).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Exit:RFJointExitRun.rules choices start inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs start.
Hypothesis Cmd:writes.
Theorem marked b:
 forall xs rest previous ph sample states (w:edge_view choices ph previous sample states),
 samples inputs=xs++rest -> ProtocolRun.execute choices start xs previous ->
 waiting (lane_store w) -> tag (lane_store w)=[::b] -> flags (lane_store w) b.
Proof.
 elim/last_ind=>[|xs i IH] rest prev ph sample states w Split Trace Wait Op.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [old [Root [_ Zero]]]:=LSUResponseRegister.LSUResponseRegister.initialized choices _ _ Init.
   have Busy:=busy _ Wait. exfalso. apply Busy.
   by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w old Root) Zero.
 have Full:samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
 have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have Next:waiting (C.next_registers (view_state v)).
 { unfold waiting in Wait |- *.
   by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Wait. }
 have Reset:=RFJointReadReset.normal choices inputs result start xs rest _ _ _ v Run Init Full Earlier Eval (busy _ Next).
 have [_ Hold]:=RFJointBusyHistory.held choices inputs start Init Along Clear xs rest _ _ _ v _ _ _ w Full Earlier Eval (busy _ Wait).
 have Tag:tag (lane_store v)=[::b].
 { have Eq:Store.acc 8366%num (lane_store w)=Store.acc 8366%num (lane_store v)
       :=Hold CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
   unfold tag in Op |- *. rewrite -Eq. exact Op. }
 have Sources:=RFJointReadPrior.source choices _ start xs _ _ _ _ v Init Earlier Next.
 have Silent:is_zero (Store.acc 1808%num (lane_store v))=true.
 { case E:(is_zero _);first reflexivity.
   have State:=RFJointExitRun.response choices _ start Init inputs Exit xs rest _ _ _ v Full Earlier Eval E.
   move:Sources=>[Idle|[VM|[Cur After]]].
   - rewrite Idle in State. discriminate State.
   - rewrite VM in State. discriminate State.
   have Z:=LSUWaitStable.LSUWaitStable.no_response choices _ start xs _ _ _ _ v Init Earlier Cur After.
   rewrite Z in E. discriminate E. }
 have Read:=MemoryReportFlagStep.MemoryReportFlagStep.current_carry w true _ (view_root v).
 have Write:=MemoryReportFlagStep.MemoryReportFlagStep.current_carry w false _ (view_root v).
 cbn [MemoryReportFlagStep.MemoryReportFlagStep.reg] in Read,Write.
 rewrite /flags Read Write.
 apply (marked_next choices _ start xs _ _ _ _ v b Init Earlier Reset Silent).
 move:Sources=>[Idle|Busy].
 - left. have [_ [Issue _]]:=RFJointTokenFirst.capture choices _ start xs _ _ _ _ v Init Earlier Idle (busy _ Next).
   have [Valid _]:=LSURequestCaptureSlim.source choices _ start xs _ _ _ _ v Init Earlier Issue.
   have [Normal _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
   have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
   have Raw:=RFJointAlignFunc.actual Snap Normal.
   clear IH Op. move:Tag. case:b=> Tag.
   + exact (Cmd _ _ _ _ _ Snap Issue Valid ltac:(rewrite Raw;exact Tag)).
   exact (RFJointReadCommand.commands Snap Issue ltac:(rewrite Raw;exact Tag)).
 right. have Here:waiting (lane_store v) by move:Busy=>[VM|[Cur _]];[left;exact VM|right;exact Cur].
 have High:is_zero (Store.acc 80458%num (lane_store v))=false by case:Here=> ->.
 have [A B]:=LSURequestBus.LSURequestBus.requests choices _ start xs _ _ _ _ v Init Earlier High.
 exact (conj A (conj B (IH (i::rest) _ _ _ _ v Full Earlier Here Tag))).
Qed.
End History.
Print Assumptions marked.
End MemoryWidthMarker.
