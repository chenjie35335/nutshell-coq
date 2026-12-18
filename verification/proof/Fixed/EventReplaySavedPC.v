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
Module EventReplayUniformWrite.
Import CheckerRows.CheckerRows RFPortCSRBinding.CSRBinding CSRPortPhysical.CSRPortPhysical
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortArithmetic.CSRPortArithmetic
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Local Notation row:=CSRPortUniform.CSRPortUniform.row.
Local Notation address:=CSRPortUniform.CSRPortUniform.addr.
Local Notation number:=CSRPortUniform.CSRPortUniform.number.
Local Notation update:=EventReplayCauseSoftware.update.
Definition old_d u x:=read x (register (row u)).
Definition old_r u y:=read y (CSRPortPhysical.CSRPortPhysical.spec (row u)).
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
 have D:=CSRPortUniform.CSRPortUniform.dut snap sup.
 exact D.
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
 have D:=CSRPortUniform.CSRPortUniform.reference snap sup.
 exact D.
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
End EventReplayUniformWrite.
Module EventReplayUniformRoute.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortTrapIntent RFJointTrapLedger RFJointTrapCause EventPortVector.EventPortVector
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Local Notation addr:=CSRPortUniform.CSRPortUniform.number.
Local Notation rv64:=FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation operation:=EventReplayUniformWrite.selected_r.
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
Lemma chooses sup y f prev:route sup y f prev=
 if pick sup y f then Some (Software (drive f y)) else prev.
Proof.
 unfold route,pick. destruct f;cbn [CSRPortWritePolicy.CSRPortWritePolicy.permit];
 [apply EventReplayCauseReference.two|apply EventReplayCauseReference.three|apply EventReplayCauseReference.three|apply EventReplayCauseReference.two|apply EventReplayCauseReference.three|apply EventReplayCauseReference.three].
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
 have Eq:Store.acc 19671%num y=CSRPortUniform.CSRPortUniform.addr sup:=A.
 exact (f_equal (@Some bits) (EventReplayUniformWrite.compute_r snap sup f Mode Eq)).
Qed.
Theorem ordinary sup:rv64 y->option_map result_of (raw sup y)=value sup y.
Proof.
 move=> Mode. rewrite /raw /value.
 rewrite (step sup RCI _ Mode).
 rewrite (step sup RSI _ Mode).
 rewrite (step sup RWI _ Mode).
 rewrite (step sup RC _ Mode).
 rewrite (step sup RS _ Mode).
 rewrite (step sup RW _ Mode).
 reflexivity.
Qed.
End Current.
End EventReplayUniformRoute.
Module EventReplaySavedPC.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortTrapIntent RFJointTrapLedger RFJointTrapCause EventPortVector.EventPortVector
 CSRPortALU.CSRPortALU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation US:=CSRPortUniform.CSRPortUniform.USepc.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation sign:=CommitPCContract.CommitPCContract.pc_sign_extension39.
Definition fault x:=active x 77895%num && active x 77999%num.
Definition payload x:=run_binop Bcat 25 39 (Store.acc 78026%num x) (Store.acc 76034%num x).
Definition software x:=if strobe x 9 321 then Some (Software (ex_request x)) else None.
Lemma classify x:sepc_issue x=if reset x then None else
 if fault x then Some (Trap (payload x)) else software x.
Proof. rewrite /sepc_issue /choose /fault. by case:(active x 77895%num);case:(active x 77999%num). Qed.
Definition instruction x:=if reset x then Some (zeros 64) else
 if fault x then Some (sign (Store.acc 76112%num x)) else
 if strobe x 9 321 then Some (data (EventReplayUniformWrite.rmw US x)) else None.
Definition current x:=if reset x then Some (zeros 64) else option_map result_of (sepc_issue x).
Lemma issued_pc {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let x:=C.current_values state in current x=instruction x.
Proof.
 move=> x. rewrite /current /instruction classify.
 case:(reset x);first reflexivity.
 case F0:(fault x).
 - have Sign:=CSRPortTrapPC.CSRPortTrapPC.high snap.
   have /andP[_ D]:=F0. rewrite D in Sign.
   exact (f_equal (@Some bits) (Logic.eq_sym Sign)).
 rewrite /software. case G:(strobe x 9 321);last reflexivity.
 have Code:CSRPortWritePolicy.CSRPortWritePolicy.code 9 321 by repeat split;reflexivity.
 rewrite (EventReplayUniformWrite.operand snap US 9 Code G). reflexivity.
Qed.
Definition enter y (old:option command):=
 let take:=Some (Trap (Store.acc 19147%num y)) in
 let entry:=branch (active y 19449%num) take (branch (active y 19455%num) take old) in
 branch (active y 11610%num) (branch (active y 19315%num) (branch (active y 19320%num) entry old) old) None.
Definition preceding (s:Store.t) : option command :=
 let e45395 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op0 s))) None in
 let e45394 := branch (active s (30706%num)) e45395 None in
 let e45393 := branch (active s (30666%num)) e45394 None in
 let e45387 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45393 None in
 let e45391 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op1 s))) e45387 in
 let e45390 := branch (active s (28545%num)) e45391 e45387 in
 let e45389 := branch (active s (28538%num)) e45390 e45387 in
 let e45388 := branch (active s (28500%num)) e45389 e45387 in
 let e45381 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45388 e45387 in
 let e45385 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op2 s))) e45381 in
 let e45384 := branch (active s (26375%num)) e45385 e45381 in
 let e45383 := branch (active s (26368%num)) e45384 e45381 in
 let e45382 := branch (active s (26329%num)) e45383 e45381 in
 let e45376 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45382 e45381 in
 let e45379 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op3 s))) e45376 in
 let e45378 := branch (active s (24168%num)) e45379 e45376 in
 let e45377 := branch (active s (24129%num)) e45378 e45376 in
 let e45370 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45377 e45376 in
 let e45374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op4 s))) e45370 in
 let e45373 := branch (active s (22008%num)) e45374 e45370 in
 let e45372 := branch (active s (22003%num)) e45373 e45370 in
 let e45371 := branch (active s (21965%num)) e45372 e45370 in
 let e45364 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45371 e45370 in
 let e45368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op5 s))) e45364 in
 let e45367 := branch (active s (19676%num)) e45368 e45364 in
 let e45366 := branch (active s (19670%num)) e45367 e45364 in
 let e45365 := branch (active s (19631%num)) e45366 e45364 in
 let e45360 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45365 e45364 in
 e45360.
Lemma structure y:sepc_reference y=enter y (preceding y).
Proof. reflexivity. Qed.
Lemma ordinary y:preceding y=EventReplayUniformRoute.raw US y.
Proof. reflexivity. Qed.
Definition capture y:=active y 19315%num && active y 19320%num.
Definition replay y:=if active y 11610%num then
 if capture y then Some (norm (Store.acc 11602%num y)) else EventReplayUniformRoute.value US y
 else None.
Lemma word {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let y:=C.current_values state in Store.acc 19147%num y=norm (Store.acc 11602%num y).
Proof.
 move=> y.
 have W:=S.frame snap 11602%num ReferenceEventPC.ReferenceEventPC.wire_frame.
 rewrite ReferenceEventPC.ReferenceEventPC.wire_type in W.
 have Eq:=S.nodes snap _ _ (ReferenceEventPC.ReferenceEventPC.member lo_module_0_stmt_32493 ltac:(by left)).
 have [_ E]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 change (Store.acc 19147%num y=C.fit (TE.vtyp 11602%num te) (Store.acc 11602%num y)) in E.
 rewrite W in E. exact E.
Qed.
Lemma select y old:active y 11610%num=true ->capture y=false ->enter y old=old.
Proof. move=> On. rewrite /capture /enter /branch On. by case:(active y 19315%num);case:(active y 19320%num). Qed.
Lemma trap y old:active y 11610%num=true ->capture y=true ->
 EventPortSources.EventPortSources.destination y ->enter y old=Some (Trap (Store.acc 19147%num y)).
Proof.
 move=> L /andP[T D]. rewrite /enter /branch L T D /EventPortSources.EventPortSources.destination.
 case:(is_zero (Store.acc 19152%num y))=>[[X _]|[_ [A B]]].
 - by rewrite /active X in D.
 by rewrite /active A B.
Qed.
Lemma reported_pc {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let y:=C.current_values state in (active y 11610%num=true->FixedCSRXLen.FixedCSRXLen.rv64 y) ->
 option_map result_of (sepc_reference y)=replay y.
Proof.
 move=> y Warm. rewrite structure /replay. case L:(active y 11610%num);last by rewrite /enter /branch L.
 have Mode:=Warm L. case E:(capture y);last first.
 { rewrite (select _ _ L E) ordinary. exact (EventReplayUniformRoute.ordinary snap US Mode). }
 have D:=CSRPortTrapDestination.CSRPortTrapDestination.actual snap Mode L (proj1 (andP E)).
 rewrite (trap _ _ L E D). exact (f_equal (@Some bits) (word snap)).
Qed.

Fixpoint processor (stores:seq Store.t):bits:=
 if stores is x::past then norm (resolve (instruction x) (processor past)) else zeros 64.
Fixpoint reference (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 norm (resolve (replay y) (reference true past))
 else zeros 64.
Definition boundary stores:=processor (behead (behead stores))=reference false stores.
Lemma action x prior:norm (resolve (current x) prior)=execute SEPC x prior.
Proof. rewrite /current /execute. case:(reset x);reflexivity. Qed.
Lemma left choices initial stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor stores=core SEPC stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 cbn [processor core]. rewrite -(issued_pc Snap) (IH _ _ Old).
 exact (action _ _).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Lemma right stores:forall xs states rest (clock:bool),RFObservation.logged choices initial xs states stores ->
 samples inputs=cat xs rest ->
 reference clock stores=(if clock then spec SEPC stores else visible SEPC stores).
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
 cbn [reference]. rewrite EventReplayCauseISA.delivery. rewrite -(reported_pc Snap Warm) (IH _ _ _ true Old Cut).
 reflexivity.
Qed.
Lemma equivalence stores:RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (preserved SEPC stores <->boundary stores).
Proof.
 move=> Log. have [xs [s L]]:=EventReplayCauseISA.smaller _ _ _ _ _ Log. have [ys [t P]]:=EventReplayCauseISA.smaller _ _ _ _ _ L.
 have End:samples inputs=cat (samples inputs) [::] by rewrite cats0.
 rewrite /boundary (left _ _ _ _ _ P) (right _ _ _ _ false Log End).
 exact (whole _ _).
Qed.
End Run.
Definition rule choices inputs result:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line SEPC) choices (R.observation_phase inputs) state ->
 boundary stores.
Theorem full choices inputs result:generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line SEPC) choices (R.observation_phase inputs) (C.final_state result)
  <->rule choices inputs result).
Proof.
 move=> Run. refine (iff_trans (run_iff _ _ _ _ Run) _).
 split;move=> H initial stores state Init Log Root On.
 - exact (proj1 (equivalence _ _ _ Run _ Init _ Log) (H _ _ _ Init Log Root On)).
 exact (proj2 (equivalence _ _ _ Run _ Init _ Log) (H _ _ _ Init Log Root On)).
Qed.

Theorem iff25 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_62_25 choices (R.observation_phase inputs) (C.final_state result)
  <->rule choices inputs result).
Proof. exact (full choices inputs result). Qed.
Print Assumptions iff25.
End EventReplaySavedPC.
