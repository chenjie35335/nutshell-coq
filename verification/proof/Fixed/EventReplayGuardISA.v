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
From NutFixed Require Import EventReplaySavedPC RFPortJointGuardVisible CSRPortGuardIntent
 CSRPortGuardPolicy CSRPortGuardMasks CSRPortReserved.
Module EventReplayGuardWrite.
Import CheckerRows.CheckerRows RFPortCSRBinding.CSRBinding CSRPortPhysical.CSRPortPhysical
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortArithmetic.CSRPortArithmetic
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Local Notation row:=CSRPortGuardMasks.CSRPortGuardMasks.row.
Local Notation address:=CSRPortGuardMasks.CSRPortGuardMasks.addr.
Local Notation number:=CSRPortGuardMasks.CSRPortGuardMasks.number.
Local Notation update:=EventReplayCauseSoftware.update.
Definition old_d u x:=read x (register (row u)).
Definition readable:=CSRPortGuardMasks.CSRPortGuardMasks.readable.
Definition old_r u y:=low 64 (low 64 (andB (low 64 (low 64 (read y (CSRPortPhysical.CSRPortPhysical.spec (row u))))) (readable u))).
Definition core sup x f:=update f (old_d sup x) (Store.acc 76039%num x)
 (expand (immediate (Store.acc 76035%num x))).
Definition selected_r sup y f:=update f (old_r sup y) (Store.acc 30773%num y)
 (expand (Store.acc 26367%num y)).
Lemma listed sup:address sup \in FixedCSRPresence.FixedCSRPresence.keys.
Proof. destruct sup;vm_compute;reflexivity. Qed.
From NutFixed Require CSRPortCompressedRead.
Definition isa x:=FixedCSRXLen.FixedCSRXLen.rv64 x /\ extract 2 2 (Store.acc 20533%num x)=[::true].
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma dut sup:Store.acc 78898%num s=address sup -> Store.acc 76944%num s=old_d sup s.
Proof.
 move=> A. rewrite (CSRPortPlainRead.CSRPortPlainRead.actual snap) /choice A.
 have D:=CSRPortGuardMasks.CSRPortGuardMasks.dut snap sup.
 exact D.
Qed.
Lemma reference sup k:isa s -> Store.acc 19671%num s=address sup ->
 Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) s=old_r sup s.
Proof.
 move=> Mode A.
 have Present:FixedCSRReadResult.FixedCSRReadResult.implemented (Store.acc 19671%num s).
 { rewrite A. exact (CSRPortOldBank.CSRPortOldBank.member _ _ (listed sup)). }
 rewrite (CSRPortCompressedRead.CSRPortCompressedRead.actual snap k (proj1 Mode) Present (proj2 Mode)) A.
 rewrite /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old
  CSRPortGuardMasks.CSRPortGuardMasks.raw_field CSRPortGuardMasks.CSRPortGuardMasks.visible_mask.
 change (low 64 (C.fit (Fuint 64) (andB (zext 0 (low 64 (low 64 (Store.acc (raw (row sup)) s)))) (zext 0 (readable sup))))=old_r sup s).
 rewrite (current snap (row sup)) !zext0 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Theorem compute_d sup f:Store.acc 78898%num s=address sup ->
 Store.acc 76037%num s=from_nat 7 (f3 f) ->
 data (ex_request s)=core sup s f.
Proof.
 move=> A F0. rewrite /core -EventReplayCauseSoftware.arithmetic /ex_request F0 (dut sup A).
 destruct f;reflexivity.
Qed.
Theorem compute_r sup f:isa s ->Store.acc 19671%num s=address sup ->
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
End EventReplayGuardWrite.
Module EventReplayGuardRoute.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortGuardPolicy.CSRPortGuardPolicy
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Local Notation addr:=CSRPortGuardMasks.CSRPortGuardMasks.number.
Local Notation rv64:=EventReplayGuardWrite.isa.
Local Notation operation:=EventReplayGuardWrite.selected_r.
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
Definition result_of cmd:=match cmd with Software req=>data req | Trap w=>w end.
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
 have Eq:Store.acc 19671%num y=CSRPortGuardMasks.CSRPortGuardMasks.addr sup:=A.
 exact (f_equal (@Some bits) (EventReplayGuardWrite.compute_r snap sup f Mode Eq)).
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
End EventReplayGuardRoute.
Module EventReplayGuardPC.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortALU.CSRPortALU
 CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions RFJointGuardLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation sign:=CommitPCContract.CommitPCContract.pc_sign_extension39.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation result_of:=EventReplayGuardRoute.result_of.
Local Notation number:=CSRPortGuardMasks.CSRPortGuardMasks.number.
Definition which (b:bool):=if b then CSRPortGuardMasks.CSRPortGuardMasks.VEC else CSRPortGuardMasks.CSRPortGuardMasks.EPC.
Definition capture b x:=~~b && active x 77895%num && ~~active x 77999%num.
Definition write b x:=strobe x 10 (number (which b)).
Local Notation reset:=CSRPortTrapLogic.CSRPortTrapLogic.reset.
Definition next b x:=if reset x then Some (zeros 64)
 else if capture b x then Some (sign (Store.acc 76112%num x))
 else if write b x then Some (data (EventReplayGuardWrite.rmw (which b) x)) else None.
Lemma classify b x:issued b x=if reset x then None else
 if capture b x then Some (Trap (run_binop Bcat 25 39 (Store.acc 78023%num x) (Store.acc 76034%num x)))
 else if write b x then Some (Software (ex_request x)) else None.
Proof.
 unfold issued,capture,mtvec_issue,mepc_issue,choose;destruct b;
 by case:(active x 77895%num);case:(active x 77999%num).
Qed.
Lemma actual {choices phase states state te} (snap:S.snapshot choices phase states state te) b prior:
 let x:=C.current_values state in norm (resolve (next b x) prior)=execute b x prior.
Proof.
 move=> x. rewrite /execute /run_op /next classify.
 case:(reset x);first reflexivity.
 case F0:(capture b x).
 - have Sign:=CSRPortTrapPC.CSRPortTrapPC.high snap.
   have /andP[_ D]:=F0.
   have E:active x 77999%num=false by apply/negbTE.
   rewrite E in Sign. rewrite Sign. reflexivity.
 case G:(write b x);last reflexivity.
 have Code:CSRPortWritePolicy.CSRPortWritePolicy.code 10 (number (which b)) by destruct b;repeat split;reflexivity.
 rewrite (EventReplayGuardWrite.operand snap (which b) 10 Code G). by destruct b.
Qed.
Definition enter (b:bool) y (old:option command):=
 let take:=Some (Trap (Store.acc 19147%num y)) in
 let entry:=branch (active y 19328%num) take (branch (active y 19334%num) take old) in
 branch (active y 11610%num) (if b then old else
 branch (active y 19315%num) (branch (active y 19320%num) old entry) old) None.
Definition mepc_previous (s:Store.t) : option command :=
 let e45177 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op0 s))) None in
 let e45176 := branch (active s (30706%num)) e45177 None in
 let e45175 := branch (active s (30666%num)) e45176 None in
 let e45169 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45175 None in
 let e45173 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op1 s))) e45169 in
 let e45172 := branch (active s (28545%num)) e45173 e45169 in
 let e45171 := branch (active s (28538%num)) e45172 e45169 in
 let e45170 := branch (active s (28500%num)) e45171 e45169 in
 let e45163 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45170 e45169 in
 let e45167 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op2 s))) e45163 in
 let e45166 := branch (active s (26375%num)) e45167 e45163 in
 let e45165 := branch (active s (26368%num)) e45166 e45163 in
 let e45164 := branch (active s (26329%num)) e45165 e45163 in
 let e45158 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45164 e45163 in
 let e45161 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op3 s))) e45158 in
 let e45160 := branch (active s (24168%num)) e45161 e45158 in
 let e45159 := branch (active s (24129%num)) e45160 e45158 in
 let e45152 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45159 e45158 in
 let e45156 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op4 s))) e45152 in
 let e45155 := branch (active s (22008%num)) e45156 e45152 in
 let e45154 := branch (active s (22003%num)) e45155 e45152 in
 let e45153 := branch (active s (21965%num)) e45154 e45152 in
 let e45146 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45153 e45152 in
 let e45150 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op5 s))) e45146 in
 let e45149 := branch (active s (19676%num)) e45150 e45146 in
 let e45148 := branch (active s (19670%num)) e45149 e45146 in
 let e45147 := branch (active s (19631%num)) e45148 e45146 in
 let e45136 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45147 e45146 in
 e45136.
Definition mtvec_previous (s:Store.t) : option command :=
 let e41525 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op0 s))) None in
 let e41524 := branch (active s (30706%num)) e41525 None in
 let e41523 := branch (active s (30666%num)) e41524 None in
 let e41517 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41523 None in
 let e41521 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op1 s))) e41517 in
 let e41520 := branch (active s (28545%num)) e41521 e41517 in
 let e41519 := branch (active s (28538%num)) e41520 e41517 in
 let e41518 := branch (active s (28500%num)) e41519 e41517 in
 let e41511 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41518 e41517 in
 let e41515 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op2 s))) e41511 in
 let e41514 := branch (active s (26375%num)) e41515 e41511 in
 let e41513 := branch (active s (26368%num)) e41514 e41511 in
 let e41512 := branch (active s (26329%num)) e41513 e41511 in
 let e41506 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41512 e41511 in
 let e41509 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op3 s))) e41506 in
 let e41508 := branch (active s (24168%num)) e41509 e41506 in
 let e41507 := branch (active s (24129%num)) e41508 e41506 in
 let e41500 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41507 e41506 in
 let e41504 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op4 s))) e41500 in
 let e41503 := branch (active s (22008%num)) e41504 e41500 in
 let e41502 := branch (active s (22003%num)) e41503 e41500 in
 let e41501 := branch (active s (21965%num)) e41502 e41500 in
 let e41494 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41501 e41500 in
 let e41498 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op5 s))) e41494 in
 let e41497 := branch (active s (19676%num)) e41498 e41494 in
 let e41496 := branch (active s (19670%num)) e41497 e41494 in
 let e41495 := branch (active s (19631%num)) e41496 e41494 in
 let e41493 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41495 e41494 in
 e41493.
Definition previous (b:bool):=if b then mtvec_previous else mepc_previous.
Lemma structure b y:reported b y=enter b y (previous b y).
Proof. destruct b;reflexivity. Qed.
Lemma prior b y:previous b y=EventReplayGuardRoute.raw (which b) y.
Proof. destruct b;reflexivity. Qed.
Definition machine b y:=~~b && active y 19315%num && ~~active y 19320%num.
Definition update b y old:=if active y 11610%num then
 if machine b y then Some (norm (Store.acc 11602%num y)) else
 option_map (CSRPortReserved.CSRPortReserved.merge (EventReplayGuardWrite.readable (which b)) old)
 (EventReplayGuardRoute.value (which b) y) else None.
Lemma select b y old:active y 11610%num=true ->machine b y=false->enter b y old=old.
Proof. move=> On. rewrite /machine /enter /branch On. by destruct b;case:(active y 19315%num);case:(active y 19320%num). Qed.
Lemma trap b y old:active y 11610%num=true ->machine b y=true ->
 EventPortSources.EventPortSources.destination y ->enter b y old=Some (Trap (Store.acc 19147%num y)).
Proof.
 destruct b;first by intros _ H;discriminate.
 move=> L /andP[/andP[_ T] D].
 have B:active y 19320%num=false by apply/negbTE.
 rewrite /enter /branch L T B /EventPortSources.EventPortSources.destination.
 case:(is_zero (Store.acc 19152%num y))=>[[_ [A C0]]|[X _]].
 - by rewrite /active A C0.
 by rewrite /active X in B.
Qed.
Definition masked b old:=CSRPortReserved.CSRPortReserved.merge (EventReplayGuardWrite.readable (which b)) old.
Definition effect b old q:=option_map (CSRPortGuardPolicy.CSRPortGuardPolicy.reference (target b) old) q=
 option_map (masked b old) (option_map result_of q).
Lemma move_effect b y old f prev:effect b old prev ->
 effect b old (EventReplayGuardRoute.route (which b) y f prev).
Proof.
 rewrite EventReplayGuardRoute.chooses.
 case:(EventReplayGuardRoute.pick (which b) y f);last by [].
 by move=> _;destruct b.
Qed.
Lemma plain b y old:effect b old (EventReplayGuardRoute.raw (which b) y).
Proof.
 unfold EventReplayGuardRoute.raw. do 6 apply move_effect. reflexivity.
Qed.
Lemma report_value {choices phase states state te} (snap:S.snapshot choices phase states state te) b old:
 let y:=C.current_values state in (active y 11610%num=true->EventReplayGuardWrite.isa y) ->
 option_map (CSRPortGuardPolicy.CSRPortGuardPolicy.reference (target b) old) (reported b y)=update b y old.
Proof.
 move=> y Warm. rewrite structure /update. case L:(active y 11610%num);last by rewrite /enter /branch L.
 have Mode:=Warm L. case E:(machine b y);last first.
 { rewrite (select _ _ _ L E) prior.
   have P:=plain b y old. unfold effect in P.
   rewrite P (EventReplayGuardRoute.ordinary snap (which b) Mode). reflexivity. }
 have D:=CSRPortTrapDestination.CSRPortTrapDestination.actual snap (proj1 Mode) L (proj2 (andP (proj1 (andP E)))).
 rewrite (trap _ _ _ L E D). exact (f_equal (@Some bits) (EventReplaySavedPC.word snap)).
Qed.
End EventReplayGuardPC.
Module EventReplayGuardISA.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData RFJointGuardLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Fixpoint processor b (stores:seq Store.t):bits:=
 if stores is x::past then norm (resolve (EventReplayGuardPC.next b x) (processor b past)) else zeros 64.
Fixpoint reference b (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 norm (resolve (EventReplayGuardPC.update b y (reference b true past)) (reference b true past))
 else zeros 64.
Definition boundary b stores:=processor b (behead (behead stores))=reference b false stores.
Lemma delivery b (clock:bool) y past:
 (if clock then spec b (y::past) else visible b (y::past))=
 (if clock && active y 10444%num then zeros 64 else
 norm (resolve (option_map (CSRPortGuardPolicy.CSRPortGuardPolicy.reference (target b) (spec b past)) (reported b y)) (spec b past))).
Proof. destruct clock;reflexivity. Qed.
Lemma left b choices initial stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor b stores=core b stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 cbn [processor core]. rewrite (IH _ _ Old).
 exact (EventReplayGuardPC.actual Snap b _).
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
 have Warm:active (lane_store v) 11610%num=true ->EventReplayGuardWrite.isa (lane_store v).
 { move=> Live. destruct p as [|first tail].
   - have Nil:prev=initial.
     { unfold ProtocolRun.execute in Trace. cbn [R.execute_samples] in Trace. by injection Trace. }
     rewrite Nil in EX.
     have Off:=proj1 (proj2 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init) i _ EX).
     have Fire:=EventPortCommit.EventPortCommit.from_reference Snap (negbTE Live).
     by rewrite (Off _ (S.root Snap)) in Fire.
   have Prev:=CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first tail _ Init High Trace.
   have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Prev EX) _ (S.root Snap).
   rewrite /EventReplayGuardWrite.isa /FixedCSRXLen.FixedCSRXLen.rv64 /lane_store Hist. split;reflexivity. }
 cbn [reference]. rewrite delivery. rewrite (IH _ _ _ true Old Cut) (EventReplayGuardPC.report_value Snap b (spec b past) Warm).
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
Definition rule b choices inputs result:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 boundary b stores.
Theorem full b choices inputs result:generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result)
  <->rule b choices inputs result).
Proof.
 move=> Run. refine (iff_trans (run_iff _ _ _ _ Run) _).
 split;move=> H initial stores state Init Log Root On.
 - exact (proj1 (equivalence _ _ _ Run _ Init b _ Log) (H _ _ _ Init Log Root On)).
 exact (proj2 (equivalence _ _ _ Run _ Init b _ Log) (H _ _ _ Init Log Root On)).
Qed.

Theorem iff33 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_54_33 choices (R.observation_phase inputs) (C.final_state result)
  <->rule false choices inputs result).
Proof. exact (full false choices inputs result). Qed.
Theorem iff37 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_50_37 choices (R.observation_phase inputs) (C.final_state result)
  <->rule true choices inputs result).
Proof. exact (full true choices inputs result). Qed.
Print Assumptions iff33.
Print Assumptions iff37.
End EventReplayGuardISA.
