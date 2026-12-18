From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit
 LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutProof Require Import LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 RFPortRun RFPortObservation RFPortStorage RFPortJointWindow CSRPortPlainWalk CSRPortModeTime
 CSRPortEventTrace CSRPortEventPacket CSRPortEventPacked CSRPortEventQueueRead
 CSRPortEventRequests CSRPortData CSRPortOpcode CSRPortLog CSRPortLegalBits CSRPortThreeView
 EventPortCommit EventPortVector EventPortSources CSRPortFetchPage
 MemoryPayloadRetire EventReplayHeads EventReplayPacket EventReplayProgram EventReplayOpcodes
 EventReplayPriorTag.
From NutFixed Require Import CheckerWiring DUTAdd64Cone ActualEdgeSnapshot CSRPortAccessOrigin CSRPortDecoderFault
 CSRPortDecoderOverride CSRPortDecoderPaths CSRPortDecoderTable CSRPortHistoryExtras
 CSRPortIFUIntrFlags CSRPortIFUIntrReverse CSRPortIFUTrapOwner CSRPortInverseOverride
 CSRPortIssueCapture CSRPortIssueRegisters CSRPortQueuePush CSRPortQueueRead RFPortCSRHistory
 RFPortJointEventVisible EventReplayDemand EventReplayPriorFacts.
From NutProof Require Import LoExpressionFacts.
Import CheckerRows.CheckerRows.
Module EventReplayPriorEventOverride.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.

Import CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
(* IFU interrupt, access and instruction-page faults override both
   decoder outputs. The two outputs follow the same physical queue entry. *)
Theorem forced p : is_zero (Store.acc (fflag p) s)=false ->
 C.fit (Fuint 3) (decoded FunctionalUnit p s)=from_nat 3 3 /\
 C.fit (Fuint 7) (decoded Op p s)=zeros 7.
Proof.
 move=> Flag.
 have U:is_zero (Store.acc (uctl p) s)=false.
 { change (is_zero (Store.acc (CSRPortInverseOverride.CSRPortInverseOverride.uflag p) s)=false).
   by rewrite (CSRPortInverseOverride.CSRPortInverseOverride.twins snap). }
 change (is_zero (Store.acc (fctl p) s)=false) in Flag.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E1.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E1,E2,E3,E4.
 rewrite TU in T1 E1. rewrite TF in T2 E2.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 have Unit:Store.acc (unit p) s = from_nat 3 3.
 { by rewrite E1 U. }
 rewrite Unit in E3. change (Store.acc (alu p) s = [::false]) in E3.

 split;first by rewrite (unit_value snap) Unit.
 by rewrite (function_value snap) E4 E3 E2 Flag.
Qed.
End Runtime.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIssueRegisters.CSRPortIssueRegisters
 CSRPortIssueCapture.CSRPortIssueCapture CSRPortEventTrace.CSRPortEventTrace
 CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket.
Definition reserved x := Store.acc 8367%num x=from_nat 3 3 /\ Store.acc 8366%num x=zeros 7.
Lemma function choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (v:edge_view choices phase states sample final) pkt p,
 origin past=Some (pkt,p) ->
 Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (CSRPortQueuePush.CSRPortQueuePush.decoded Op p pkt).
Proof.
 move=> Init Log phase sample final v pkt p. unfold origin.
 case Issued:(RFCSRIssue.issued past)=>[issue|];last discriminate.
 move=> Push. have Pos:=CSRPortIFUTrapOwner.CSRPortIFUTrapOwner.position _ _ _ _ _ _ Init Log _ Issued.
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Log.
 have Fnc:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Log Func.
 change (Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output Op) issue)) in Fnc.
 by rewrite Fnc (Fields Op).
Qed.
Theorem classify choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (v:edge_view choices phase states sample final),
 reserved (lane_store v) \/
 (CSRPortEventPacked.CSRPortEventPacked.silent (origin past) /\
    value Flag26 (origin past)=false /\ value Flag15 (origin past)=false).
Proof.
 move=> Init Log phase sample final v.
 case Src:(origin past)=>[[pkt p]|];last by right;repeat split.
 have UnitPath:=CSRPortIFUTrapOwner.CSRPortIFUTrapOwner.source _ _ _ _ _ _ Init Log _ _ _ v pkt p Src.
 have OpPath:=function _ _ _ _ _ _ Init Log _ _ _ v pkt p Src.
 have [ph [st [te [ss [Snap Eq]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Src.
 subst pkt.
 case Clear:(is_zero (Store.acc (fflag p) (C.current_values st))).
 - right. exact (CSRPortIFUIntrFlags.CSRPortIFUIntrFlags.silent Snap p Clear).
 left. unfold reserved. rewrite UnitPath OpPath. exact (forced Snap p Clear).
Qed.
(* Aggregate audit: EventReplayPriorEventOverride.classify. *)
End EventReplayPriorEventOverride.
Module EventReplayPriorAccessPC.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventTrace.CSRPortEventTrace CSRPortDecoderFault.CSRPortDecoderFault
 CSRPortAccessOrigin.CSRPortAccessOrigin.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Definition allowed (d:option (Store.t*bool)) :=
 if d is Some (packet,p) then admissible p packet else True.
(* The forward implication is the existing decoder theorem. Invert its
   five-node cone as well, so the PC boundary does not restrict the run
   beyond the missing instruction-access fault on the reference side. *)
Section Snap.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma needed p : value Flag26 (Some (s,p))=false -> admissible p s.
Proof.
 have [A [B [_ Wire]]]:=routes p.
 have [T0 V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (hi p) (@Eprim_unop VarOrder.T (Uextr 38 32) (ref (pc p)))) ltac:(by left))) Logic.eq_refl.
 change (Store.acc (hi p) s=C.fit (Fuint 7) (extract 38 32 (Store.acc (pc p) s))) in V0.
 have [T1 V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (upper p) (@Eprim_unop VarOrder.T Uorr (ref (hi p)))) ltac:(right;by left))) Logic.eq_refl.
 change (Store.acc (upper p) s=C.fit (Fuint 1) [::foldr orb false (Store.acc (hi p) s)]) in V1.
 have [T2 V2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (translated p) (ref (vm p))) ltac:(do 2 right;by left))) Logic.eq_refl.
 change (TE.vtyp (translated p) te=TE.vtyp (vm p) te) in T2.
 change (Store.acc (translated p) s=C.fit (TE.vtyp (vm p) te) (Store.acc (vm p) s)) in V2.
 rewrite (wire snap _ _ Wire) in T2 V2.
 rewrite (path_value snap _ _ _ _ B) fitted_twice in V2.
 have [T3 V3]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (direct p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (translated p)) (@Econst VarOrder.T (Fuint 1) [::false]))) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [_ V4]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (blocked p) (@Eprim_binop VarOrder.T Band (ref (upper p)) (ref (direct p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 change (TE.vtyp (upper p) te=Fuint 1) in T1. change (TE.vtyp (direct p) te=Fuint 1) in T3.
 unfold ref in V3,V4.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V3.
 rewrite LoExpressionFacts.value_binary !value_ref in V4.
 cbn [LoFirrtl.type_of_fexpr] in V3,V4. rewrite T2 V2 in V3. rewrite T1 T3 V1 V3 in V4.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc (blocked p) s))=false -> admissible p s).
 rewrite V4 V0.
 have [b Eq]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 1302%num s).
 rewrite Eq. destruct b.
 - move=> _. left. exact Eq.
 move=> H. right.
 have W:size (extract 38 32 (Store.acc (pc p) s))= 7 by rewrite size_extract.
 rewrite (dut_fit_at_width _ _ W) in H.
 have Clear:foldr orb false (extract 38 32 (Store.acc (pc p) s))=false.
 { by case E:(foldr orb false (extract 38 32 (Store.acc (pc p) s))) in H |- *. }
 have Z:=CSRPortIFUIntrReverse.CSRPortIFUIntrReverse.empty_bits _ Clear.
 by rewrite W in Z.
Qed.
Lemma sufficient p : admissible p s -> value Flag26 (Some (s,p))=false.
Proof.
 move=> Input. have A:=decoded snap p Input.
 rewrite (path_value snap _ _ _ _ (proj1 (routes p))) in A.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc (blocked p) s))=false).
 by rewrite A.
Qed.
End Snap.
Theorem boundary choices start xs states past :
 RFObservation.logged choices start xs states past ->
 (allowed (origin past) <-> value Flag26 (origin past)=false).
Proof.
 move=> Log. case Src:(origin past)=>[[packet p]|];last by split.
 have [ph [st [te [ss [Snap Eq]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Src.
 subst packet. exact (conj (sufficient Snap p) (needed Snap p)).
Qed.
(* Aggregate audit: EventReplayPriorAccessPC.boundary. *)
End EventReplayPriorAccessPC.
Module EventReplayPriorBoundary.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Local Notation reserved:=EventReplayPriorEventOverride.reserved.
Local Notation accessible:=EventReplayPriorAccessPC.allowed.
Local Notation masked:=EventValidIRQSource.masked.
Local Notation inst:=EventReplayPriorFacts.inst.
Local Notation breaks:=EventReplayPriorFacts.breaks.
Definition restriction x past:=breaks (inst x past)=true ->accessible (origin past).
Definition original x past:=reserved x ->masked (origin past) /\ accessible (origin past).
Definition control x y past:=
 value Flag15 (origin past)=false /\ active y 75730%num=true /\
 (CSRPortEventRequests.CSRPortEventRequests.reaches_illegal y ->
  b2 (signals x (origin past))=b2 (physical y)) /\
 CSRPortEventPacked.CSRPortEventPacked.silent (origin past) /\
 (original x past <->restriction x past) /\
 (restriction x past -> accessible (origin past)).
Section Trace.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma at_window start xs i j k rest older s0 s1 s2
 (v:edge_view choices (F.Cycle (size xs)) older i s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 j s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 k s2)
 q past:
 let x:=lane_store v in let y:=lane_store u in
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i::j::k::rest) -> ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 j false=Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] 0%num [::] s1 k false=Some s2 ->
 RFObservation.logged choices start (rcons (rcons (rcons xs i) j) k) s2 (y::q::x::past) ->
 active y 11610%num=true ->
 EventReplayDemand.compact x y past ->
 RFObservation.logged choices start xs older past /\
 Store.acc 8408%num x=EventReplayPacket.inst x past /\ control x y past.
Proof.
 move=> x y Init Cut Trace EX Mid WB Log Live [Compare Async].
 have [Old [I [Tag [Fetch [Illegal NoBreak]]]]]:=EventReplayPriorFacts.at_window
   choices inputs result Run start xs i j k rest older s0 s1 s2 v w u q past Init Cut Trace EX Mid WB Log Live
   (proj2 (Compare Live)).
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Accept:active x 75994%num=true by rewrite /active /x On.
 have Quiet:=proj2 (EventReplayDemand.silence _ _ _ _ _ Old) (proj1 (Async Accept)).
 have Masked:=proj1 (EventValidIRQSource.packet _ _ _ _ _ Old) Quiet.
 have Allowed:=EventReplayPriorAccessPC.boundary _ _ _ _ _ Old.
 have PC:restriction x past ->accessible (origin past).
 { move=> Higher. case T:(breaks (inst x past));first exact (Higher T).
   exact (proj2 Allowed (NoBreak T)). }
 refine (conj Old (conj I (conj Tag (conj Fetch (conj Illegal (conj Quiet (conj _ PC))))))).
 split;last exact (fun D _=>conj Masked (PC D)).
 move=> First _.
 case:(EventReplayPriorEventOverride.classify _ _ _ _ _ _ Init Old _ _ _ v)=>[Reserved|[_ [Clear _]]].
 - exact (proj2 (First Reserved)).
 exact (proj2 Allowed Clear).
Qed.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Definition issued start path (_ _:C.circuit_state) final x y:=
 forall q past, RFObservation.logged choices start path final (y::q::x::past) ->
 active y 11610%num=true ->
 Store.acc 8408%num x=EventReplayPacket.inst x past /\ control x y past.
Theorem from_demands:windows choices inputs (EventReplayDemand.conditions choices) ->
 windows choices inputs issued.
Proof.
 move=> D start xs i j k rest older s0 s1 s2 v w u Init Cut Trace EX Mid WB q past Log Live.
 have Selected:=D _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB q past Log.
 exact (proj2 (at_window _ _ _ _ _ _ _ _ _ _ v w u q past Init Cut Trace EX Mid WB Log Live Selected)).
Qed.
End Trace.
Print Assumptions at_window.
Print Assumptions from_demands.
End EventReplayPriorBoundary.
