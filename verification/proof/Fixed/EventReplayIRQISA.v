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
From NutFixed Require Import CommitPCContract CSRPortTrapPC ReferenceEventPC EventReplayCauseISA
 CSRPortPhysical FixedCSRReadResult FixedCSRReadPorts FixedCSRPrefixWires CSRPortUniform
 CSRPortPlainRead CSRPortOldBank FixedCSRPresence.
From NutFixed Require RFPortCSRBinding ForwardNodes.
From NutFixed Require Import RFPortJointIRQVisible CSRPortIRQPolicy CSRPortIRQIntent
 CSRPortIRQMasks CSRPortReserved CSRPortIRQFields CSRPortViews CSRPortIRQExposure CSRPortDeniedIRQ
 CSRPortInvalidForms CSRPortActiveState CSRPortPlainIdle.
Module EventReplayIRQWrite.
Import CheckerRows.CheckerRows RFPortCSRBinding.CSRBinding CSRPortPhysical.CSRPortPhysical
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortArithmetic.CSRPortArithmetic
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Inductive port:=SMask | SPending | MMask | MPending.
Definition number p:=match p with SMask=>260|SPending=>324|MMask=>772|MPending=>836 end.
Definition address p:=from_nat 12 (number p).
Definition field p:=match p with SPending=>CSRPortIRQFields.CSRPortIRQFields.SIP
 |MPending=>CSRPortIRQFields.CSRPortIRQFields.MIP | _=>CSRPortIRQFields.CSRPortIRQFields.MIE end.
Definition row p:=CSRPortIRQFields.CSRPortIRQFields.row (field p).
Local Notation sv:=CSRPortViews.CSRPortViews.Sie.
Local Notation update:=EventReplayCauseSoftware.update.
Definition old_d p s:=let v:=read s (register (row p)) in match p with
 |SMask=>CSRPortViews.CSRPortViews.project sv v
 |_=>CSRPortIRQFields.CSRPortIRQFields.exposed (field p) v end.
Definition old_r p s:=let v:=read s (CSRPortPhysical.CSRPortPhysical.spec (row p)) in match p with
 |SMask=>CSRPortViews.CSRPortViews.project sv v
 |_=>CSRPortIRQFields.CSRPortIRQFields.project (field p) v end.
Definition core sup x f:=update f (old_d sup x) (Store.acc 76039%num x)
 (expand (immediate (Store.acc 76035%num x))).
Definition selected_r sup y f:=update f (old_r sup y) (Store.acc 30773%num y)
 (expand (Store.acc 26367%num y)).
Lemma listed sup:address sup \in FixedCSRPresence.FixedCSRPresence.keys.
Proof. destruct sup;vm_compute;reflexivity. Qed.
Lemma ordinary sup:(FixedCSRPrefixWires.FixedCSRPrefixWires.code==address sup)=false.
Proof. destruct sup;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma dut sup:Store.acc 78898%num s=address sup -> Store.acc 76944%num s=old_d sup s.
Proof.
 move=> A. rewrite (CSRPortPlainRead.CSRPortPlainRead.actual snap) /choice A.
 have V:=CSRPortViews.CSRPortViews.dut snap sv.
 have I:=CSRPortIRQExposure.CSRPortIRQExposure.dut snap (field sup).
 destruct sup;[exact V|exact I|exact I|exact I].
Qed.
Lemma reference sup k:FixedCSRXLen.FixedCSRXLen.rv64 s -> Store.acc 19671%num s=address sup ->
 Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) s=old_r sup s.
Proof.
 move=> Mode A.
 have Present:FixedCSRReadResult.FixedCSRReadResult.implemented (Store.acc 19671%num s).
 { rewrite A. exact (CSRPortOldBank.CSRPortOldBank.member _ _ (listed sup)). }
 have Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code==Store.acc 19671%num s)=false
   by rewrite A ordinary.
 rewrite (FixedCSRReadResult.FixedCSRReadResult.actual snap k Mode Present Other) A.
 have V:=CSRPortViews.CSRPortViews.reference snap sv.
 have I:=CSRPortIRQFields.CSRPortIRQFields.reference snap (field sup).
 destruct sup;[exact V|exact I|exact I|exact I].
Qed.
Theorem compute_d sup f:Store.acc 78898%num s=address sup ->
 Store.acc 76037%num s=from_nat 7 (f3 f) ->
 data (ex_request s)=core sup s f.
Proof.
 move=> A F0. rewrite /core -EventReplayCauseSoftware.arithmetic /ex_request F0 (dut sup A).
 destruct f;reflexivity.
Qed.
Theorem compute_r sup f:FixedCSRXLen.FixedCSRXLen.rv64 s ->Store.acc 19671%num s=address sup ->
 data (drive f s) = selected_r sup s f.
Proof.
 move=> Mode A. rewrite /selected_r -EventReplayCauseSoftware.arithmetic.
 have Use k:=reference sup k Mode A.
 destruct f;try reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRS. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRC. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
Qed.
End Current.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation valid_code:=CSRPortWritePolicy.CSRPortWritePolicy.code.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma address_from {choices phase states st te} (snap:S.snapshot choices phase states st te) u width:
 let x:=C.current_values st in
 valid_code width (number u) ->strobe x width (number u)=true ->Store.acc 78898%num x=address u.
Proof.
 move=> x Code.
 have [Port _]:=CSRPortThreeView.CSRPortThreeView.ports snap.
 have Len:size (Store.acc 78898%num x)= 12 by rewrite /x Port /CSRPortThreeView.CSRPortThreeView.adr fit_uint_low size_low.
 have En:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap).
 have DW (s:Store.t) (w:bits):size (CSRPortIssueEnable.CSRPortIssueEnable.decoded_write s w)= 1.
 { unfold CSRPortIssueEnable.CSRPortIssueEnable.decoded_write. apply CSRPortPlainMatch.CSRPortPlainMatch.band_width. }
 have Width:size (Store.acc 79019%num x)= 1 by rewrite /x En DW.
 rewrite /CSRPortIRQRoute.CSRPortIRQRoute.strobe (CSRPortWritePolicy.CSRPortWritePolicy.address _ _ _ Code Len).
 have L:size (run_binop (Bcomp Beq) 12 12 (Store.acc 78898%num x) (literal 12 (from_nat 12 (number u))))= 1.
 { by rewrite /run_binop fit_uint_low size_low. }
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ Width L).
 move=> /andP[_ Hit]. have Eq:=EventReplayCauseDUT.decoded _ (number u) Len Hit.
 exact Eq.
Qed.
Definition rmw sup (s : Store.t) :=
 let func := Store.acc (76037%num) s in
 let src := Store.acc (76039%num) s in
 let old := old_d sup s in
 let imm := expand (immediate (Store.acc (76035%num) s)) in
 Slots
  (enabled (testL 7 1 (from_nat 1 1) func) (Replace src))
  (enabled (testL 7 2 (from_nat 2 2) func) (SetBits old src))
  (enabled (testL 7 2 (from_nat 2 3) func) (ClearBits old src))
  (enabled (testL 7 3 (from_nat 3 5) func) (Replace imm))
  (enabled (testL 7 3 (from_nat 3 6) func) (SetBits old imm))
  (enabled (testL 7 3 (from_nat 3 7) func) (ClearBits old imm)).

Lemma operand {choices phase states st te} (snap:S.snapshot choices phase states st te) sup w:
 let x:=C.current_values st in valid_code w (number sup)->strobe x w (number sup)=true ->ex_request x=rmw sup x.
Proof.
 move=> x Code On. have A:=address_from snap sup w Code On.
 unfold ex_request,rmw,x. by rewrite (dut snap sup A).
Qed.
End EventReplayIRQWrite.
Module EventReplayIRQDecision.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQIntent.CSRPortIRQInstructions
 CSRPortReserved.CSRPortReserved CSRPortIRQMasks RFJointIRQLedger EventReplayIRQWrite.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation rv64:=FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation reset:=CSRPortWindow.CSRPortWindow.reset.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Definition supervisor_port (pending:bool):=if pending then SPending else SMask.
Definition machine_port (pending:bool):=if pending then MPending else MMask.
Definition kind p:=match p with MMask=>MachineEnable|MPending=>MachinePending|_=>Supervisor end.
Definition core_write p old source:=match p with
 | MMask=>source | MPending=>direct pending_mask pending_keep old source
 | _=>direct irq_mask irq_keep old source end.
Definition ref_write p old source:=match p with
 | MMask|MPending=>merge machine_mask old source
 | _=>merge irq_mask old source end.
Definition width p:=match p with MMask|MPending=>10|_=>9 end.
Definition request x p:=strobe x (width p) (number p).
Definition pick_d (pending:bool) x:=if pending then
 if request x SPending then Some SPending else if request x MPending then Some MPending else None
 else if request x MMask then Some MMask else if request x SMask then Some SMask else None.
Definition issue b x old:=if reset x then Some (zeros 64) else
 option_map (fun p=>core_write p old (CSRPortALU.CSRPortALU.data (rmw p x))) (pick_d b x).
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma issued_slot b:issued b x=if reset x then None else
 option_map (fun p=>Access (kind p) (CSRPortALU.CSRPortALU.ex_request x)) (pick_d b x).
Proof.
 have E:=proj2 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap).
 destruct b.
 - rewrite /issued /sip_issue E. case:(reset x);first reflexivity.
   unfold pick_d,request,strobe,width,number. by case:ifP=> _;[|case:ifP].
 rewrite /issued /sie_issue. case:(reset x);first reflexivity.
 unfold pick_d,request,strobe,width,number. by case:ifP=> _;[|case:ifP].
Qed.
Lemma picked b p:pick_d b x=Some p->request x p=true.
Proof.
 destruct b;unfold pick_d.
 - case A:(request x SPending);first by move=> [<-].
   case B:(request x MPending);[by move=> [<-]|discriminate].
 case A:(request x MMask);first by move=> [<-].
 case B:(request x SMask);[by move=> [<-]|discriminate].
Qed.
Lemma actual b old:norm (resolve (issue b x old) old)=execute b x old.
Proof.
 rewrite /issue /execute /run_op issued_slot. case:(reset x);first reflexivity.
 case G:(pick_d b x)=>[p|];last reflexivity.
 have OK:CSRPortWritePolicy.CSRPortWritePolicy.code (width p) (number p) by destruct p;repeat split;reflexivity.
 rewrite (operand snap p (width p) OK (picked _ _ G)). by destruct p.
Qed.
End Current.
Definition match_op y f:=group f (opcode (Store.acc 19145%num y)).
Definition decode y:=List.find (match_op y) [::RW;RS;RC;RWI;RSI;RCI].
Definition pick_r b y:=if hit y (number (supervisor_port b)) then Some (supervisor_port b)
 else if hit y (number (machine_port b)) then Some (machine_port b) else None.
Definition update b y old:=if active y 11610%num then
 if decode y is Some f then
 if permit f y then option_map (fun p=>ref_write p old (selected_r p y f)) (pick_r b y) else None
 else None else None.
Lemma quiet b y:active y 11610%num=false->reported b y=None.
Proof.
 move=> Off. destruct b.
 - change (ActiveIRQ.sip_enabled y (active y 11610%num)=None). rewrite Off. reflexivity.
 change (ActiveIRQ.sie_enabled y (active y 11610%num)=None). rewrite Off. reflexivity.
Qed.
Lemma absent b y:decode y=None->reported b y=None.
Proof.
 move=> Off.
 have D:CSRPortInvalidForms.CSRPortInvalidForms.disabled y.
 { move=> f. have M:List.In f [::RW;RS;RC;RWI;RSI;RCI] by destruct f;repeat (first [by left|right]).
   have N:=List.find_none _ _ Off f M. rewrite /match_op in N. by rewrite N. }
 destruct b;[exact (CSRPortDeniedIRQ.CSRPortDeniedIRQ.sip y D)|exact (CSRPortDeniedIRQ.CSRPortDeniedIRQ.sie y D)].
Qed.
Lemma routed b y f:active y 11610%num=true ->decode y=Some f ->
 reported b y=if permit f y then option_map (fun p=>Access (kind p) (drive f y)) (pick_r b y) else None.
Proof.
 move=> L D. have H:=proj2 (List.find_some _ _ D).
 have Code:=CSRPortPlainIdle.CSRPortPlainIdle.code _ _ H.
 destruct b.
 - rewrite /reported (CSRPortIRQRoute.CSRPortIRQRoute.sip_ref _ _ L Code)
    /CSRPortIRQRoute.CSRPortIRQRoute.sip_slot /CSRPortIRQRoute.CSRPortIRQRoute.switch /pick_r.
   by case:(hit y 324);case:(hit y 836).
 rewrite /reported (CSRPortIRQRoute.CSRPortIRQRoute.sie_ref _ _ L Code)
    /CSRPortIRQRoute.CSRPortIRQRoute.sie_slot /CSRPortIRQRoute.CSRPortIRQRoute.switch /pick_r.
 by case:(hit y 260);case:(hit y 772).
Qed.
Lemma hit_r b y p:pick_r b y=Some p->hit y (number p)=true.
Proof.
 unfold pick_r. case A:(hit y (number (supervisor_port b)));first by move=> [<-].
 case B:(hit y (number (machine_port b)));[by move=> [<-]|discriminate].
Qed.
Lemma report_value {choices phase states state te} (snap:S.snapshot choices phase states state te) b old:
 let y:=C.current_values state in (active y 11610%num=true->rv64 y) ->
 option_map (CSRPortIRQPolicy.CSRPortIRQPolicy.reference old) (reported b y)=update b y old.
Proof.
 move=> y Warm. rewrite /update. case L:(active y 11610%num);last by rewrite (quiet b y L).
 case G:(decode y)=>[f|];last by rewrite (absent b y G).
 rewrite (routed b y f L G). case:(permit f y);last reflexivity.
 case P:(pick_r b y)=>[p|];last reflexivity.
 have A:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address y (number p)
   (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) (hit_r _ _ _ P).
 cbn [option_map]. rewrite -(compute_r snap p f (Warm L) A). by destruct p.
Qed.
End EventReplayIRQDecision.
Module EventReplayIRQISA.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData RFJointIRQLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Fixpoint processor b (stores:seq Store.t):bits:=
 if stores is x::past then norm (resolve (EventReplayIRQDecision.issue b x (processor b past)) (processor b past)) else zeros 64.
Fixpoint reference b (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 norm (resolve (EventReplayIRQDecision.update b y (reference b true past)) (reference b true past))
 else zeros 64.
Definition boundary b stores:=processor b (behead (behead stores))=reference b false stores.
Lemma delivery b (clock:bool) y past:
 (if clock then spec b (y::past) else visible b (y::past))=
 (if clock && active y 10444%num then zeros 64 else
 norm (resolve (option_map (CSRPortIRQPolicy.CSRPortIRQPolicy.reference (spec b past)) (reported b y)) (spec b past))).
Proof. destruct clock;reflexivity. Qed.
Lemma left b choices initial stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor b stores=core b stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 cbn [processor core]. rewrite (IH _ _ Old).
 exact (EventReplayIRQDecision.actual Snap b _).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Lemma right b stores:forall xs states rest (clock:bool),RFObservation.logged choices initial xs states stores ->
 samples inputs=cat xs rest ->
 reference b clock stores=(if clock then spec b stores else visible b stores).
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
 cbn [reference]. rewrite delivery. rewrite (IH _ _ _ true Old Cut) (EventReplayIRQDecision.report_value Snap b (spec b past) Warm).
 reflexivity.
Qed.
Lemma equivalence b stores:RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (preserved b stores <->boundary b stores).
Proof.
 move=> Log. have [xs [s L]]:=EventReplayCauseISA.smaller _ _ _ _ _ Log. have [ys [t P]]:=EventReplayCauseISA.smaller _ _ _ _ _ L.
 have End:samples inputs=cat (samples inputs) [::] by rewrite cats0.
 rewrite /boundary (left b _ _ _ _ _ P) (right b _ _ _ _ false Log End).
 exact (whole _ _).
Qed.
End Run.
Definition rule b sup choices inputs result:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b sup) choices (R.observation_phase inputs) state ->
 boundary b stores.
Theorem full b sup choices inputs result:generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b sup) choices (R.observation_phase inputs) (C.final_state result)
  <->rule b sup choices inputs result).
Proof.
 move=> Run. refine (iff_trans (RFJointIRQLedger.run_iff _ _ _ _ _ Run) _).
 split;move=> H initial stores state Init Log Root On.
 - exact (proj1 (equivalence _ _ _ Run _ Init b _ Log) (H _ _ _ Init Log Root On)).
 exact (proj2 (equivalence _ _ _ Run _ Init b _ Log) (H _ _ _ Init Log Root On)).
Qed.

Theorem iff21 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_66_21 choices (R.observation_phase inputs) (C.final_state result)
  <->rule true true choices inputs result).
Proof. exact (full true true choices inputs result). Qed.
Theorem iff22 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_65_22 choices (R.observation_phase inputs) (C.final_state result)
  <->rule false true choices inputs result).
Proof. exact (full false true choices inputs result). Qed.
Theorem iff34 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_53_34 choices (R.observation_phase inputs) (C.final_state result)
  <->rule false false choices inputs result).
Proof. exact (full false false choices inputs result). Qed.
Theorem iff35 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_52_35 choices (R.observation_phase inputs) (C.final_state result)
  <->rule true false choices inputs result).
Proof. exact (full true false choices inputs result). Qed.
Definition audit:=(@iff21,@iff22,@iff34,@iff35).
Print Assumptions audit.
End EventReplayIRQISA.
