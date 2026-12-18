From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortStorage CSRPortDecode CSRPortCauseInput EventPortVector EventPortReferenceVector.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources CSRPortTrap CSRPortTrapLogic
 CSRPortTrapMux CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require Import RFPortJointTrapVisible CSRPortTrapPulse MemoryDataRequest EventPortSources.
From NutFixed Require Import EventReplayLastCause EventInterruptCone.
From NutFixed Require Import EventReplayCauseWords EventReplayCauseSoftware CSRPortThreeView
 CSRPortWritePolicy CSRPortIRQRoute CSRPortIssueEnable CSRPortPlainMatch
 CSRPortEventTrace CSRPortEventPacked CSRPortArithmetic CSRPortOpcode.
From NutFixed Require Import RFPortProduct EventPortCommit CSRPortModeTime CSRPortMisaHistory CSRPortMisaStep CSRPortIRQPorts CSRPortTrapDestination CSRPortTrapXL CSRPortPlainAccess FixedCSRXLen FixedCSRGuards EventReplayIssue CSRPortEventRequests.
Module EventReplayCauseDUT.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortTrapIntent RFJointTrapLedger RFJointTrapCause EventPortVector.EventPortVector
 CSRPortALU.CSRPortALU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation address:=EventReplayCauseSoftware.address.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Definition id (sup:bool):=if sup then 322 else 834.
Definition bits_used (sup:bool):=if sup then 9 else 10.
Definition trigger sup x:=strobe x (bits_used sup) (id sup).
Definition selected sup x:=active x 77895%num && (active x 77999%num==sup).
Definition write sup x:=if trigger sup x then Some (Software (ex_request x)) else None.
Lemma classify sup x:issued (slot sup) x=if reset x then None else
 if selected sup x then Some (Trap (interrupt_or_code x)) else write sup x.
Proof.
 unfold selected,write,trigger,id,bits_used,slot,issued.
 case:sup;[unfold scause_issue|unfold mcause_issue];rewrite /choose;
 by case:(active x 77895%num);case:(active x 77999%num).
Qed.
Lemma decoded a n:size a= 12 ->testR 12 12 (from_nat 12 n) a=true ->a=from_nat 12 n.
Proof.
 move=> Len. rewrite /testR /literal size_from_nat subnn zext0.
 set b:=from_nat 12 n. have B:size b= 12 by rewrite /b size_from_nat.
 change (~~is_zero (LoCircuit.LoCircuit.fit (Fuint 1)
 [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b])=true -> a=b).
 rewrite Len B maxnn subnn !zext0. case Eq:(a==b);first by move=>_;exact (eqP Eq). discriminate.
Qed.
Lemma address_from {choices phase states st te} (snap:S.snapshot choices phase states st te) b:
 let x:=C.current_values st in
 trigger b x=true ->Store.acc 78898%num x=address b.
Proof.
 move=> x.
 have [Port _]:=CSRPortThreeView.CSRPortThreeView.ports snap.
 have Len:size (Store.acc 78898%num x)= 12 by rewrite /x Port /CSRPortThreeView.CSRPortThreeView.adr fit_uint_low size_low.
 have En:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap).
 have DW (s:Store.t) (w:bits):size (CSRPortIssueEnable.CSRPortIssueEnable.decoded_write s w)= 1.
 { unfold CSRPortIssueEnable.CSRPortIssueEnable.decoded_write. apply CSRPortPlainMatch.CSRPortPlainMatch.band_width. }
 have Width:size (Store.acc 79019%num x)= 1 by rewrite /x En DW.
 have Code:CSRPortWritePolicy.CSRPortWritePolicy.code (bits_used b) (id b) by destruct b;repeat split;reflexivity.
 rewrite /trigger /CSRPortIRQRoute.CSRPortIRQRoute.strobe (CSRPortWritePolicy.CSRPortWritePolicy.address _ _ _ Code Len).
 have L:size (run_binop (Bcomp Beq) 12 12 (Store.acc 78898%num x) (literal 12 (from_nat 12 (id b))))= 1.
 { by rewrite /run_binop fit_uint_low size_low. }
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ Width L).
 move=> /andP[_ Hit]. have Eq:=decoded _ (id b) Len Hit.
 destruct b;exact Eq.
Qed.
Definition rmw sup (s : Store.t) :=
 let func := Store.acc (76037%num) s in
 let src := Store.acc (76039%num) s in
 let old := EventReplayCauseSoftware.old_d sup s in
 let imm := expand (immediate (Store.acc (76035%num) s)) in
 Slots
  (enabled (testL 7 1 (from_nat 1 1) func) (Replace src))
  (enabled (testL 7 2 (from_nat 2 2) func) (SetBits old src))
  (enabled (testL 7 2 (from_nat 2 3) func) (ClearBits old src))
  (enabled (testL 7 3 (from_nat 3 5) func) (Replace imm))
  (enabled (testL 7 3 (from_nat 3 6) func) (SetBits old imm))
  (enabled (testL 7 3 (from_nat 3 7) func) (ClearBits old imm)).

Definition word sup x m:=if reset x then Some (zeros 64) else
 if selected sup x then Some (EventReplayCauseWords.dut_word x m) else
 if trigger sup x then Some (data (rmw sup x)) else None.
Definition command sup x:=if reset x then Some (zeros 64) else option_map result_of (issued (slot sup) x).
Lemma operand {choices phase states st te} (snap:S.snapshot choices phase states st te) sup:
 let x:=C.current_values st in trigger sup x=true ->ex_request x=rmw sup x.
Proof.
 move=> x On. have A:=address_from snap sup On.
 unfold ex_request,rmw,x. by rewrite (EventReplayCauseSoftware.dut snap sup A).
Qed.
Theorem actual {choices phase states st te} (snap:S.snapshot choices phase states st te) sup m:
 let x:=C.current_values st in Store.acc 78466%num x=vector m ->command sup x=word sup x m.
Proof.
 move=> x M. rewrite /word /command (classify sup x).
 case:(reset x);first reflexivity.
 case:(selected sup x).
 - exact (f_equal (@Some bits) (EventReplayCauseWords.actual snap m M)).
 rewrite /write. case G:(trigger sup x);last reflexivity.
 rewrite (operand snap sup G). reflexivity.
Qed.
Theorem instruction {choices phase states st te} (snap:S.snapshot choices phase states st te) sup f:
 let x:=C.current_values st in trigger sup x=true ->
 Store.acc 76037%num x=from_nat 7 (CSRPortOpcode.CSRPortOpcode.f3 f) ->
 data (rmw sup x)=EventReplayCauseSoftware.core sup x f.
Proof.
 move=> x Hit Form. rewrite -(operand snap sup Hit).
 exact (EventReplayCauseSoftware.compute_d snap sup f (address_from snap sup Hit) Form).
Qed.
Print Assumptions actual.
Print Assumptions instruction.
End EventReplayCauseDUT.
Module EventReplayCauseReference.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortTrapIntent RFJointTrapLedger RFJointTrapCause EventPortVector.EventPortVector
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Local Notation addr:=EventReplayCauseDUT.id.
Local Notation rv64:=FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation operation:=EventReplayCauseSoftware.spec.
Definition group_on f y:=group f (opcode (Store.acc 19145%num y)).
Definition pick sup y f:=group_on f y && permit f y && hit y (addr sup).
Definition route sup y f prev:=
 let d:=branch (hit y (addr sup)) (Some (Software (drive f y))) prev in
 let accepted:=match f with
 | RW=>(branch (active y 30666%num) (branch (active y 30706%num) d prev) prev)
 | RS=>(branch (active y 28500%num) (branch (active y 28538%num) (branch (active y 28545%num) d prev) prev) prev)
 | RC=>(branch (active y 26329%num) (branch (active y 26368%num) (branch (active y 26375%num) d prev) prev) prev)
 | RWI=>(branch (active y 24129%num) (branch (active y 24168%num) d prev) prev)
 | RSI=>(branch (active y 21965%num) (branch (active y 22003%num) (branch (active y 22008%num) d prev) prev) prev)
 | RCI=>(branch (active y 19631%num) (branch (active y 19670%num) (branch (active y 19676%num) d prev) prev) prev)
 end in branch (group_on f y) accepted prev.
Definition raw sup y:= 
 let qRW:=route sup y RW None in
 let qRS:=route sup y RS qRW in
 let qRC:=route sup y RC qRS in
 let qRWI:=route sup y RWI qRC in
 let qRSI:=route sup y RSI qRWI in
 let qRCI:=route sup y RCI qRSI in
qRCI.
Definition software (sup:bool) y:=if sup then scause_software y else mcause_software y.
Lemma structure sup y:software sup y=raw sup y.
Proof. destruct sup;reflexivity. Qed.
Lemma two (g a b h:bool) (d p:option command):
 branch g (branch a (branch b (branch h d p) p) p) p=
 if g && (a && b) && h then d else p.
Proof. by destruct g,a,b,h. Qed.
Lemma three (g a b c h:bool) (d p:option command):
 branch g (branch a (branch b (branch c (branch h d p) p) p) p) p=
 if g && (a && b && c) && h then d else p.
Proof. by destruct g,a,b,c,h. Qed.
Lemma chooses sup y f prev:route sup y f prev=
 if pick sup y f then Some (Software (drive f y)) else prev.
Proof.
 unfold route,pick. destruct f;cbn [CSRPortWritePolicy.CSRPortWritePolicy.permit];
 [apply two|apply three|apply three|apply two|apply three|apply three].
Qed.
Definition choose_value sup y f (old:option bits):=
 if pick sup y f then Some (operation sup y f) else old.
Definition value sup y:=
 let qRW:=choose_value sup y RW None in
 let qRS:=choose_value sup y RS qRW in
 let qRC:=choose_value sup y RC qRS in
 let qRWI:=choose_value sup y RWI qRC in
 let qRSI:=choose_value sup y RSI qRWI in
 let qRCI:=choose_value sup y RCI qRSI in
qRCI.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation y:=(C.current_values state).
Lemma step sup f old:rv64 y ->
 option_map result_of (route sup y f old)=choose_value sup y f (option_map result_of old).
Proof.
 move=> Mode. rewrite chooses /choose_value.
 case G:(pick sup y f);last reflexivity.
 have /andP[_ H]:=G.
 have A:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address y (addr sup)
   (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) H.
 have Eq:Store.acc 19671%num y=EventReplayCauseSoftware.address sup by destruct sup;exact A.
 exact (f_equal (@Some bits) (EventReplayCauseSoftware.compute_r snap sup f Mode Eq)).
Qed.
Theorem ordinary sup:rv64 y->option_map result_of (software sup y)=value sup y.
Proof.
 move=> Mode. rewrite structure /raw /value.
 rewrite (step sup RCI _ Mode).
 rewrite (step sup RSI _ Mode).
 rewrite (step sup RWI _ Mode).
 rewrite (step sup RC _ Mode).
 rewrite (step sup RS _ Mode).
 rewrite (step sup RW _ Mode).
 reflexivity.
Qed.
End Current.
Definition entry (sup:bool) y (old:option command):=
 let selected:=branch (active y (if sup then 19455%num else 19334%num)) (Some (Trap (exception_code y))) old in
 let full:=branch (active y (if sup then 19449%num else 19328%num))
   (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1))
                    (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc 19341%num y)))))) selected in
 let target:=if sup then branch (active y 19320%num) full old else branch (active y 19320%num) old full in
 branch (active y 11610%num) (branch (active y 19315%num) target old) None.
Lemma split_command sup y:reported (slot sup) y=entry sup y (software sup y).
Proof. destruct sup;reflexivity. Qed.
Definition routed sup y:=active y 19315%num && (active y 19320%num==sup).
Definition word sup y:=
 if active y 11610%num then
  if routed sup y then Some (from_nat 64 (cause (EventPortSources.EventPortSources.physical y)))
  else value sup y
 else None.
Lemma not_taken sup y old:active y 11610%num=true->routed sup y=false->entry sup y old=old.
Proof.
 move=> Live. rewrite /routed /entry /branch Live.
 by case:sup;case:(active y 19315%num);case:(active y 19320%num).
Qed.
Lemma destination sup y:EventPortSources.EventPortSources.destination y ->
 active y 11610%num=true->routed sup y=true->target sup y.
Proof.
 move=> D L /andP[T /eqP G]. refine (conj L (conj T (conj G _))).
 rewrite -G /active. unfold EventPortSources.EventPortSources.destination in D.
 case:(is_zero (Store.acc 19152%num y)) in D;move:D=> [A [B H]];by rewrite A B H.
Qed.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) sup:
 let y:=C.current_values state in (active y 11610%num=true->rv64 y) ->
 option_map result_of (reported (slot sup) y)=word sup y.
Proof.
 move=> y Warm. rewrite /word.
 case L:(active y 11610%num);last first.
 { rewrite split_command /entry /branch L. reflexivity. }
 have Mode:=Warm L.
 case E:(routed sup y);last first.
 { rewrite split_command (not_taken _ _ _ L E). exact (ordinary snap sup Mode). }
 have D:=CSRPortTrapDestination.CSRPortTrapDestination.actual snap Mode L (proj1 (andP E)).
 rewrite (captures _ _ (destination _ _ D L E)).
 exact (f_equal (@Some bits) (EventReplayCauseWords.reference snap)).
Qed.
End EventReplayCauseReference.
Module EventReplayCauseISA.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortTrapIntent RFJointTrapLedger RFJointTrapCause EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Fixpoint processor sup (stores:seq Store.t):bits:=
 if stores is x::past then
 norm (resolve (EventReplayCauseDUT.word sup x (EventReplayIssue.synchronous x past)) (processor sup past))
 else zeros 64.
Fixpoint reference sup (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 norm (resolve (EventReplayCauseReference.word sup y) (reference sup true past))
 else zeros 64.
Definition boundary sup stores:=processor sup (behead (behead stores))=reference sup false stores.
Lemma action sup x prior:norm (resolve (EventReplayCauseDUT.command sup x) prior)=execute (slot sup) x prior.
Proof. rewrite /EventReplayCauseDUT.command /execute. case:(reset x);reflexivity. Qed.
Lemma delivery b (clock:bool) y past:
 (if clock then spec b (y::past) else visible b (y::past))=
 (if clock && active y 10444%num then zeros 64 else
 norm (resolve (option_map result_of (reported b y)) (spec b past))).
Proof. destruct clock;reflexivity. Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Lemma smaller stores xs states:RFObservation.logged choices initial xs states stores ->
 exists ys prev,RFObservation.logged choices initial ys prev (behead stores).
Proof.
 destruct stores as [|x past];move=> Log.
 - exact (ex_intro _ xs (ex_intro _ states Log)).
 have [p [prev [i [v [Old _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 exact (ex_intro _ p (ex_intro _ prev Old)).
Qed.
Lemma left sup stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor sup stores=core (slot sup) stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 have Packed:=@CSRPortEventPacked.CSRPortEventPacked.synchronous _ _ _ _ _ _ Init Old _ _ _ v.
 rewrite (CSRPortEventRequests.CSRPortEventRequests.expanded v EX) in Packed.
 have Req:=EventReplayIssue.actual Snap past.
 have Bits:Store.acc 78466%num (lane_store v)=vector (EventReplayIssue.synchronous (lane_store v) past).
 { rewrite -Req. exact Packed. }
 cbn [processor core]. rewrite -(EventReplayCauseDUT.actual Snap sup _ Bits) (IH _ _ Old).
 exact (action _ _ _).
Qed.
Lemma right sup stores:forall xs states rest (clock:bool),RFObservation.logged choices initial xs states stores ->
 samples inputs=cat xs rest ->
 reference sup clock stores=(if clock then spec (slot sup) stores else visible (slot sup) stores).
Proof.
 induction stores as [|y past IH].
 - move=> xs states rest clock _ _. destruct clock;reflexivity.
 move=> xs states rest clock Log Whole.
 have [p [prev [i [v [Old [Y [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst y. have Snap:=RFStorage.snapshot v.
 have Cut:samples inputs=cat p (i::rest) by rewrite Whole Full cat_rcons.
 have [_ [_ High]]:=CSRPortModeTime.CSRPortModeTime.timing _ _ _ _ _ _ Run Cut.
 have Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Old.
 have Warm:active (lane_store v) 11610%num=true ->FixedCSRXLen.FixedCSRXLen.rv64 (lane_store v).
 { move=> Live. destruct p as [|first tail].
   - have Nil:prev=initial.
     { unfold ProtocolRun.execute in Trace. cbn [R.execute_samples] in Trace. by injection Trace. }
     rewrite Nil in EX.
     have Off:=proj1 (proj2 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init) i _ EX).
     have Fire:=EventPortCommit.EventPortCommit.from_reference Snap (negbTE Live).
     by rewrite (Off _ (S.root Snap)) in Fire.
   have Prev:=CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first tail _ Init High Trace.
   have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Prev EX) _ (S.root Snap).
   by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /lane_store Hist. }
 cbn [reference]. rewrite delivery -(EventReplayCauseReference.actual Snap sup Warm) (IH _ _ _ true Old Cut).
 reflexivity.
Qed.
Lemma equivalence sup stores:RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (preserved (slot sup) stores <->boundary sup stores).
Proof.
 move=> Log. have [xs [s L]]:=smaller _ _ _ Log. have [ys [t P]]:=smaller _ _ _ L.
 have End:samples inputs=cat (samples inputs) [::] by rewrite cats0.
 rewrite /boundary (left sup _ _ _ P) (right sup _ _ _ _ false Log End).
 exact (whole _ _).
Qed.
End Run.
Definition rule sup choices inputs result:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line (slot sup)) choices (R.observation_phase inputs) state ->
 boundary sup stores.
Theorem full sup choices inputs result:generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line (slot sup)) choices (R.observation_phase inputs) (C.final_state result)
  <->rule sup choices inputs result).
Proof.
 move=> Run. refine (iff_trans (run_iff _ _ _ _ Run) _).
 split;move=> H initial stores state Init Log Root On.
 - exact (proj1 (equivalence _ _ _ Run _ Init sup _ Log) (H _ _ _ Init Log Root On)).
 exact (proj2 (equivalence _ _ _ Run _ Init sup _ Log) (H _ _ _ Init Log Root On)).
Qed.
Theorem iff27 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_60_27 choices (R.observation_phase inputs) (C.final_state result)
  <->rule true choices inputs result).
Proof. exact (full true choices inputs result). Qed.
Theorem iff32 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_55_32 choices (R.observation_phase inputs) (C.final_state result)
  <->rule false choices inputs result).
Proof. exact (full false choices inputs result). Qed.
Print Assumptions iff27.
Print Assumptions iff32.
End EventReplayCauseISA.
