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
From NutFixed Require Import EventReplaySavedPC RFPortJointValueVisible CSRPortValueIntent
 CSRPortValueRoute CSRPortValuePolicy CSRPortDeniedValue CSRPortFaultSelect CSRPortTrapPulse
 RFPortJointBits ForwardNodes CheckerWiring MemoryAddressRepresentable EventReplayFaultPriority.
Module EventReplayFaultTarget.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValuePolicy.CSRPortValuePolicy CSRPortValueInstructions.
Definition target x v:=let sum:=Store.acc v x in norm (low (size sum-1) sum).
Definition jump x:=if active x 65191%num && ~~active x 65265%num then Some (target x 70309%num) else None.
Definition indirect x:=if active x 65038%num && ~~active x 65116%num
 then Some (run_binop Bcat 63 1 (Store.acc 70325%num x) (literal 1 [::false])) else jump x.
Definition conditional x opcode taken aligned dst old:=
 if active x opcode && active x taken && ~~active x aligned then Some (target x dst) else old.
Lemma direct x:option_map candidate (source_65039 x)=jump x.
Proof.
 rewrite /source_65039 /source_65192 /branch /jump.
 by case:(active x 65191%num);case:(active x 65265%num).
Qed.
Lemma second x:option_map candidate (source_65015 x)=indirect x.
Proof.
 rewrite /source_65015 /source_65040 /branch /indirect -direct.
 by case:(active x 65038%num);case:(active x 65116%num).
Qed.
Lemma step x op take aligned dst old:
 option_map candidate (branch (active x op)
 (branch (active x take) (branch (active x aligned) old (Some (Fault (target x dst)))) old) old)=
 conditional x op take aligned dst (option_map candidate old).
Proof.
 rewrite /branch /conditional.
 by case:(active x op);case:(active x take);case:(active x aligned).
Qed.
Definition earlier x:=
 let j0:=indirect x in
 let j1:=conditional x 65014%num 65028%num 65032%num 70344%num j0 in
 let j2:=conditional x 64988%num 65004%num 65008%num 70362%num j1 in
 let j3:=conditional x 64962%num 64978%num 64982%num 70380%num j2 in
 let j4:=conditional x 64936%num 64952%num 64956%num 70400%num j3 in
 let j5:=conditional x 64910%num 64926%num 64930%num 70420%num j4 in
 let j6:=conditional x 64884%num 64900%num 64904%num 70438%num j5 in
 j6.
Theorem actual x:option_map candidate (source_41194 x)=earlier x.
Proof.
 have S64989:option_map candidate (source_64989 x)=conditional x 65014%num 65028%num 65032%num 70344%num (option_map candidate (source_65015 x)):=step x 65014%num 65028%num 65032%num 70344%num (source_65015 x).
 have S64963:option_map candidate (source_64963 x)=conditional x 64988%num 65004%num 65008%num 70362%num (option_map candidate (source_64989 x)):=step x 64988%num 65004%num 65008%num 70362%num (source_64989 x).
 have S64937:option_map candidate (source_64937 x)=conditional x 64962%num 64978%num 64982%num 70380%num (option_map candidate (source_64963 x)):=step x 64962%num 64978%num 64982%num 70380%num (source_64963 x).
 have S64911:option_map candidate (source_64911 x)=conditional x 64936%num 64952%num 64956%num 70400%num (option_map candidate (source_64937 x)):=step x 64936%num 64952%num 64956%num 70400%num (source_64937 x).
 have S64885:option_map candidate (source_64885 x)=conditional x 64910%num 64926%num 64930%num 70420%num (option_map candidate (source_64911 x)):=step x 64910%num 64926%num 64930%num 70420%num (source_64911 x).
 have S41194:option_map candidate (source_41194 x)=conditional x 64884%num 64900%num 64904%num 70438%num (option_map candidate (source_64885 x)):=step x 64884%num 64900%num 64904%num 70438%num (source_64885 x).
 by rewrite S41194 S64885 S64911 S64937 S64963 S64989 second.
Qed.
End EventReplayFaultTarget.
Module EventReplayFaultDUT.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead CheckerWiring RFJointBits
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortWindow.CSRPortWindow
 CSRPortValuePolicy.CSRPortValuePolicy CSRPortValueInstructions
 CSRPortValueRoute.CSRPortValueRoute CSRPortFaultSelect.CSRPortFaultSelect.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module dictionary.
Local Notation irq:=CSRPortTrapPulse.CSRPortTrapPulse.irq.
Local Notation cell:=CSRPortUniform.CSRPortUniform.port.
Local Notation write:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Definition which (m:bool):cell:=if m then CSRPortUniform.CSRPortUniform.UMtval else CSRPortUniform.CSRPortUniform.UStval.
Definition signed word:=run_binop Bcat 25 39 (RFJointBits.sign 25 (extract 38 38 word)) word.
Definition page_pc x:=if active x 75997%num then extract 38 0 (Store.acc 78866%num x)
 else extract 38 0 (Store.acc 76034%num x).
Definition page_value x:=
 norm (if active x 78345%num then norm (signed (page_pc x)) else signed (Store.acc 78843%num x)).
Definition sum x:=low 64 (low 39 (Store.acc 78830%num x) ++
    MemoryAddressRepresentable.MemoryAddressRepresentable.extension (low 39 (Store.acc 78830%num x))).
Definition software (m:bool) x:=
 if write x (if m then 10 else 9) (if m then 835 else 323)
 then Some (CSRPortALU.CSRPortALU.data (EventReplayUniformWrite.rmw (which m) x)) else None.
Definition next m x:=
 if reset x then Some (zeros 64) else
 if active x 77895%num && (active x 77999%num != m) && (~~ (page x || mis x) || irq x) then Some (zeros 64)
 else if m && mis x then Some (sum x)
 else if page x && (active x 78850%num==m) then Some (page_value x)
 else software m x.
Definition current m x:=if reset x then Some (zeros 64) else option_map candidate (RFJointValueLedger.issued m x).
Lemma signs:
 hit 78865%num (ext 38 38 78862%num) /\ hit 78864%num (ext 0 0 78865%num) /\
 hit 78863%num (ForwardNodes.CSRRead.gate (ref 78864%num) (num 25 (ones 25)) (num 25 (zeros 25))) /\
 hit 78861%num (ext 38 38 78858%num) /\ hit 78860%num (ext 0 0 78861%num) /\
 hit 78859%num (ForwardNodes.CSRRead.gate (ref 78860%num) (num 25 (ones 25)) (num 25 (zeros 25))) /\
 hit 78855%num (ext 38 38 78843%num) /\ hit 78854%num (ext 0 0 78855%num) /\
 hit 78853%num (ForwardNodes.CSRRead.gate (ref 78854%num) (num 25 (ones 25)) (num 25 (zeros 25))) /\
 hit 78862%num (ext 38 0 78866%num) /\ hit 78858%num (ext 38 0 76034%num).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Edge.
Context {choices ph prev i states} (v:edge_view choices ph prev i states).
Local Notation x:=(lane_store v).
Let snap:=RFStorage.snapshot v.
Lemma high word a b c:
 hit a (ext 38 38 word)->hit b (ext 0 0 a)->
 hit c (ForwardNodes.CSRRead.gate (ref b) (num 25 (ones 25)) (num 25 (zeros 25))) ->
 run_binop Bcat 25 39 (Store.acc c x) (Store.acc word x)=signed (Store.acc word x).
Proof.
 move=> K B A. have L:=RFJointBits.raw snap _ _ _ _ K.
 have G:=RFJointBits.slice snap _ _ _ _ _ _ B L.
 have H:=RFJointBits.extend snap _ _ _ _ _ A G.
 have V:=proj1 (proj2 H).
 rewrite (RFJointValueAddress.take_bit _ (proj2 (proj2 L))) in V.
 by rewrite /signed /lane_store V.
Qed.
Definition raw_page s:=norm (choose s 78345%num
 (norm (choose s 75997%num (run_binop Bcat 25 39 (Store.acc 78863%num s) (Store.acc 78862%num s))
 (run_binop Bcat 25 39 (Store.acc 78859%num s) (Store.acc 78858%num s))))
 (run_binop Bcat 25 39 (Store.acc 78853%num s) (Store.acc 78843%num s))).
Lemma page_source:raw_page x=page_value x.
Proof.
 have [A [B [D [E [G [H [I [J [K [L M]]]]]]]]]]:=signs.
 have N:=proj1 (proj2 (RFJointBits.raw snap _ _ _ _ L)).
 have P:=proj1 (proj2 (RFJointBits.raw snap _ _ _ _ M)).
 rewrite /raw_page (high _ _ _ _ A B D) (high _ _ _ _ E G H) (high _ _ _ _ I J K).
 rewrite /page_value /page_pc /choose /lane_store N P. by case:(active _ 75997%num).
Qed.
Definition request (m:bool) s:=if write s (if m then 10 else 9) (if m then 835 else 323)
 then Some (Software (CSRPortALU.CSRPortALU.ex_request s)) else None.
Lemma write_command m:option_map candidate (request m x)=software m x.
Proof.
 rewrite /request /software. destruct m.
 - case E:(write x 10 835);last reflexivity.
   have Code:CSRPortWritePolicy.CSRPortWritePolicy.code 10 835 by repeat split;reflexivity.
   rewrite (EventReplayUniformWrite.operand snap (which true) 10 Code E). reflexivity.
 case E:(write x 9 323);last reflexivity.
 have Code:CSRPortWritePolicy.CSRPortWritePolicy.code 9 323 by repeat split;reflexivity.
 rewrite (EventReplayUniformWrite.operand snap (which false) 9 Code E). reflexivity.
Qed.
Definition mux (m p mode mis clear trap deleg:bool) a b (base:option command):=
 let page_effect:=if p then if mode==m then Some (Fault b) else base else base in
 let select:=if m then if mis then Some (Fault a) else page_effect else page_effect in
 if trap then if deleg != m then if clear then Some (Fault (zeros 64)) else select else select else select.
Lemma arbitration m:
 RFJointValueLedger.issued m x=if reset x then None else
 mux m (active x 78833%num) (active x 78850%num) (active x 78813%num)
 (active x 78022%num) (active x 77895%num) (active x 77999%num)
 (RFJointValueLedger.address x) (raw_page x) (request m x).
Proof.
 destruct m;rewrite /RFJointValueLedger.issued /mux /request.
 - have E:mtval_issue x=mtval_arbitration x (request true x) by reflexivity. rewrite E.
   rewrite /mtval_arbitration /choose. by case:(active x 77999%num);case:(active x 78850%num).
 have E:stval_issue x=stval_arbitration x (request false x) by reflexivity. rewrite E.
 rewrite /stval_arbitration /choose. by case:(active x 77999%num);case:(active x 78850%num).
Qed.
Lemma priority (m p mode mis clear trap deleg:bool) a b base:
 option_map candidate (mux m p mode mis clear trap deleg a b base)=
 if trap && (deleg != m) && clear then Some (zeros 64)
 else if m && mis then Some a
 else if p && (mode==m) then Some b else option_map candidate base.
Proof.
 rewrite /mux. destruct trap;[destruct (deleg!=m);[destruct clear;first reflexivity|]|];
 destruct m,mis,p;try reflexivity;destruct mode;reflexivity.
Qed.
Theorem actual m:current m x=next m x.
Proof.
 have [P [M Z]]:=CSRPortFaultSelect.CSRPortFaultSelect.select snap.
 rewrite /current /next arbitration. case:(reset x);first reflexivity.
 rewrite priority write_command page_source (RFJointValueAddress.format v).
 by rewrite /lane_store P M Z.
Qed.
End Edge.
End EventReplayFaultDUT.
Module EventReplayFaultReference.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValuePolicy.CSRPortValuePolicy CSRPortValueInstructions CSRPortOpcode.CSRPortOpcode LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation rv64:=FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation pick:=EventReplayUniformRoute.pick.
Local Notation addr:=CSRPortUniform.CSRPortUniform.number.
Local Notation group_on:=EventReplayUniformRoute.group_on.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation select_value:=EventReplayUniformRoute.choose_value.
Local Notation which:=EventReplayFaultDUT.which.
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
 unfold route,EventReplayUniformRoute.pick. destruct f;cbn [CSRPortWritePolicy.CSRPortWritePolicy.permit];
 [apply two|apply three|apply three|apply two|apply three|apply three].
Qed.
Definition baseline (machine:bool) y:=if machine then EventReplayFaultTarget.earlier y else None.
Definition software machine y:=
 let effect:=select_value (which machine) y in
 effect RCI (effect RSI (effect RWI (effect RC (effect RS (effect RW (baseline machine y)))))).
Definition preceding (machine:bool) y:=if machine then source_41125 y else source_30983 y.
Definition capture m y:=active y 19315%num && (active y 19320%num != m).
Definition next m y:=
 if active y 11610%num then if capture m y then Some (EventReplayFaultPriority.payload m y)
 else software m y else None.
Definition rest (m:bool):=if m then CSRPortDeniedValue.CSRPortDeniedValue.mtval_rest
 else CSRPortDeniedValue.CSRPortDeniedValue.stval_rest.
Lemma reported m y:RFJointValueLedger.reported m y=rest m y (preceding m y).
Proof. destruct m;reflexivity. Qed.
Lemma quiet m y old:active y 11610%num=false->rest m y old=None.
Proof.
 move=> L. destruct m;rewrite /rest /CSRPortDeniedValue.CSRPortDeniedValue.mtval_rest
 /CSRPortDeniedValue.CSRPortDeniedValue.stval_rest /branch L;reflexivity.
Qed.
Lemma fallback m y old:active y 11610%num=true->capture m y=false->rest m y old=old.
Proof.
 move=> L. rewrite /capture.
 destruct m;rewrite /rest /CSRPortDeniedValue.CSRPortDeniedValue.mtval_rest
 /CSRPortDeniedValue.CSRPortDeniedValue.stval_rest /branch L;
 by case:(active y 19315%num);case:(active y 19320%num).
Qed.
Lemma selected m y old:active y 11610%num=true->capture m y=true->
 EventPortSources.EventPortSources.destination y ->
 rest m y old=EventReplayFaultPriority.fault m y.
Proof.
 move=> L /andP[F D]. rewrite /EventPortSources.EventPortSources.destination.
 case:(is_zero (Store.acc 19152%num y))=>[[T [A B]]|[T [A B]]].
 - rewrite /active T in D. destruct m;last discriminate.
   by rewrite /rest /CSRPortDeniedValue.CSRPortDeniedValue.mtval_rest /branch L F /active T A B.
 rewrite /active T in D. destruct m;first discriminate.
 by rewrite /rest /CSRPortDeniedValue.CSRPortDeniedValue.stval_rest /branch L F /active T A B.
Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation y:=(C.current_values state).
Lemma step u f old:rv64 y->
 option_map candidate (route u y f old)=select_value u y f (option_map candidate old).
Proof.
 move=> Mode. rewrite chooses /EventReplayUniformRoute.choose_value.
 case G:(pick u y f);last reflexivity.
 have /andP[_ H]:=G.
 have A:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address y (addr u)
   (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) H.
 exact (f_equal (@Some bits) (EventReplayUniformWrite.compute_r snap u f Mode A)).
Qed.
Lemma prior_true:rv64 y->option_map candidate (preceding true y)=software true y.
Proof.
 move=> Mode.
 have H0:option_map candidate (source_41188 y)=select_value (which true) y RW (option_map candidate (source_41194 y)):=step (which true) RW (source_41194 y) Mode.
 have H1:option_map candidate (source_41182 y)=select_value (which true) y RS (option_map candidate (source_41188 y)):=step (which true) RS (source_41188 y) Mode.
 have H2:option_map candidate (source_41177 y)=select_value (which true) y RC (option_map candidate (source_41182 y)):=step (which true) RC (source_41182 y) Mode.
 have H3:option_map candidate (source_41171 y)=select_value (which true) y RWI (option_map candidate (source_41177 y)):=step (which true) RWI (source_41177 y) Mode.
 have H4:option_map candidate (source_41165 y)=select_value (which true) y RSI (option_map candidate (source_41171 y)):=step (which true) RSI (source_41171 y) Mode.
 have H5:option_map candidate (source_41125 y)=select_value (which true) y RCI (option_map candidate (source_41165 y)):=step (which true) RCI (source_41165 y) Mode.
 rewrite /preceding /software /baseline H5 H4 H3 H2 H1 H0. by rewrite (EventReplayFaultTarget.actual y).
Qed.
Lemma prior_false:rv64 y->option_map candidate (preceding false y)=software false y.
Proof.
 move=> Mode.
 have H0:option_map candidate (source_31012 y)=select_value (which false) y RW (option_map candidate None):=step (which false) RW None Mode.
 have H1:option_map candidate (source_31006 y)=select_value (which false) y RS (option_map candidate (source_31012 y)):=step (which false) RS (source_31012 y) Mode.
 have H2:option_map candidate (source_31001 y)=select_value (which false) y RC (option_map candidate (source_31006 y)):=step (which false) RC (source_31006 y) Mode.
 have H3:option_map candidate (source_30995 y)=select_value (which false) y RWI (option_map candidate (source_31001 y)):=step (which false) RWI (source_31001 y) Mode.
 have H4:option_map candidate (source_30989 y)=select_value (which false) y RSI (option_map candidate (source_30995 y)):=step (which false) RSI (source_30995 y) Mode.
 have H5:option_map candidate (source_30983 y)=select_value (which false) y RCI (option_map candidate (source_30989 y)):=step (which false) RCI (source_30989 y) Mode.
 rewrite /preceding /software /baseline H5 H4 H3 H2 H1 H0. reflexivity.
Qed.
Theorem actual m:(active y 11610%num=true->rv64 y)->
 option_map candidate (RFJointValueLedger.reported m y)=next m y.
Proof.
 move=> Warm. rewrite reported /next. case L:(active y 11610%num);last by rewrite (quiet _ _ _ L).
 have Mode:=Warm L. case G:(capture m y);last first.
 { rewrite (fallback _ _ _ L G). destruct m;[exact (prior_true Mode)|exact (prior_false Mode)]. }
 have D:=CSRPortTrapDestination.CSRPortTrapDestination.actual snap Mode L (proj1 (andP G)).
 rewrite (selected _ _ _ L G D) (EventReplayFaultPriority.selected snap m). reflexivity.
Qed.
End Current.
End EventReplayFaultReference.
Module EventReplayFaultISA.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortValuePolicy.CSRPortValuePolicy RFJointValueLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Fixpoint processor b (stores:seq Store.t):bits:=
 if stores is x::past then norm (resolve (EventReplayFaultDUT.next b x) (processor b past)) else zeros 64.
Fixpoint reference b (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 norm (resolve (EventReplayFaultReference.next b y) (reference b true past))
 else zeros 64.
Definition boundary b stores:=processor b (behead (behead stores))=reference b false stores.
Lemma delivery b (clock:bool) y past:
 (if clock then spec b (y::past) else visible b (y::past))=
 (if clock && active y 10444%num then zeros 64 else
 norm (resolve (option_map candidate (reported b y)) (spec b past))).
Proof. destruct clock;reflexivity. Qed.
Lemma left b choices initial stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor b stores=core b stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 cbn [processor core]. rewrite (IH _ _ Old).
 rewrite -(EventReplayFaultDUT.actual v b) /EventReplayFaultDUT.current /execute. case:(reset (lane_store v));reflexivity.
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
 cbn [reference]. rewrite delivery. rewrite -(EventReplayFaultReference.actual Snap b Warm) (IH _ _ _ true Old Cut).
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

Theorem iff24 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_63_24 choices (R.observation_phase inputs) (C.final_state result)
  <->rule false choices inputs result).
Proof. exact (full false choices inputs result). Qed.
Theorem iff31 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_56_31 choices (R.observation_phase inputs) (C.final_state result)
  <->rule true choices inputs result).
Proof. exact (full true choices inputs result). Qed.
Print Assumptions iff24.
Print Assumptions iff31.
End EventReplayFaultISA.
