From Coq Require Import Arith.Wf_nat.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic ResetExecution TLBExecution CheckerRows
 CheckerSnapshot CheckerWiring ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath
 EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates
 CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts CSRPortModeTime CSRPortModeDriver
 CSRPortModeLogic CSRPortModeRegisters CSRPortModeHistory RFPortJointGuardTraps RFPortJointMedeleg
 RFPortJointIRQOrigin CSRPortEventRequests CSRPortCommandWindow CSRPortCommandAlignment CSRPortModeRetire
 CSRPortModeConditions CSRPortReturnBoundary CSRPortPlainWalk CSRPortPlainOther CSRPortLegalBits
 CSRPortPhysical RFPortJoint RFPortJointCycle RFPortJointMode RFPortJointGuardVisible
 RFPortJointGuardSwitch RFPortJointThree CSRPortTrapPulse CSRPortUnitRetire CSRPortReturnActive
 CSRPortEventOwnership CSRPortPlainIdle CSRPortNoForeign CSRPortLog CSRPortSyncControl
 CSRPortOpcode CSRPortGuardPolicy CSRPortGuardIntent CSRPortGuardRoute CSRPortSyncCells
 CSRPortReserved RFPortJointIRQStep CSRPortWritePolicy PCPortRegisters CSRPortUniform
 CSRPortTransactionSlim CSRPortPlainAccess CSRPortSyncEvents CSRPortFaultCommitted CSRPortGroupWalk
 CSRPortGroupClose CSRPortGuardShapeHistory CSRPortGuardShape CSRPortDelegationShape CSRPortSoftware
 CSRPortOldBank CSRPortPhysicalEvidence FixedCSRReadResult CSRPortPCResolvedViews CSRPortEventCold
 CSRPortEventSignal CSRPortTrapHistory CSRPortResetLift CSRPortResetRun RFPortJointGuardMode
 RFPortJointPC RFPortJointIRQVisible RFPortJointIRQDispatch EventReplayDemand EventReplayClients
 EventReplayConsumed CSRPortDecode CSRPortPlainMatch CSRPortRS1Prior RFPortObservation
 RFPortRun RFPortJointLastRead RFPortJointWindow RFPortJointOperands RFPortJointActive
 RFPortJointBus CSRPortReadSources CSRPortPlainEnable CSRPortIssueEnable CSRPortALU
 CSRPortIRQRoute CSRPortThreeView CSRPortPermission CSRPortPlainFrame CSRPortSelectors
 CSRPortGuardMasks CSRPortArithmetic CSRPortTrapLogic CSRPortStatusPolicy FixedCSRXLen
 CSRPortInvalidForms CSRPortActivity CSRPortStatusMasks CSRPortStatusPacked CSRPortStatusFields
 CSRPortActiveState CSRPortStatusRoute CSRPortPCPulse FixedCSRPresence FixedCSRPrefixWires
 RFPortJointStatusCarry RFPortJointSavedPrivilege RFPortJointGuardLane CSRPortViews CSRPortStatusIntent
 CSRPortDeniedStatus CSRPortStatusPorts CSRPortPlainRead RFPortCSRBinding FixedCSRReadPorts.
Module RFJointStatusOld.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData RFJointSavedPrivilege RFJointStatusCarry.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition address (m:bool):=if m then 768 else 256.
Definition watches (m:bool) p:=if m then true else if p is SPP then true else false.
Definition view (m:bool) value:=if m then value
 else CSRPortViews.CSRPortViews.project CSRPortViews.CSRPortViews.Sstatus value.
Lemma relevant m p a:watches m p ->size a=64 ->bit p (view m a)=bit p a.
Proof.
 destruct m;first (move=> _ _;reflexivity).
 destruct p;try discriminate. move=> _ W.
 rewrite /bit /view /CSRPortViews.CSRPortViews.project
  (CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside _ _ _ (bound SPP))
  CSRPortStatusPolicy.CSRPortStatusPolicy.nth_and_bits;last by rewrite W bound.
 exact (andbT _).
Qed.
Section Read.
Context {choices init start xs final x past}
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs final (x::past)).
Lemma local m p:watches m p ->Store.acc 78898%num x=from_nat 12 (address m) ->
 bit p (Store.acc 76944%num x)=bit p (core past).
Proof.
 move=> W Addr.
 have Prev:=proj2 (RFJointStatusCarry.actual _ _ _ _ _ _ _ Init Log).
 rewrite -Prev -(relevant m p _ W (CSRPortArithmetic.CSRPortArithmetic.width _)).
 have [prefix [prev [sample [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 rewrite X in Addr |- *. unfold lane_store in Addr |- *.
 rewrite (CSRPortPlainRead.CSRPortPlainRead.actual Snap) /RFPortCSRBinding.CSRBinding.choice Addr.
 apply (f_equal (bit p)). destruct m.
 - exact (CSRPortUniform.CSRPortUniform.dut Snap CSRPortUniform.CSRPortUniform.UMstatus).
 exact (CSRPortViews.CSRPortViews.dut Snap CSRPortViews.CSRPortViews.Sstatus).
Qed.
Lemma remote m p k:watches m p ->Store.acc 19671%num x=from_nat 12 (address m) ->
 FixedCSRXLen.FixedCSRXLen.rv64 x ->
 bit p (Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) x)=bit p (spec past).
Proof.
 move=> W Addr Mode.
 have P:=proj2 (proj2 (proj1 (RFJointStatusCarry.actual _ _ _ _ _ _ _ Init Log))).
 change (Store.acc 21061%num x=spec past) in P.
 have Prev:read x 21061%num=spec past by rewrite /read P -(spec_norm past).
 rewrite -Prev -(relevant m p _ W (CSRPortArithmetic.CSRPortArithmetic.width _)).
 have [prefix [prev [sample [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Key:from_nat 12 (address m) \in FixedCSRPresence.FixedCSRPresence.keys by destruct m;vm_compute;reflexivity.
 have Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == from_nat 12 (address m))=false by destruct m;vm_compute;reflexivity.
 rewrite -Addr in Key Other.
 rewrite X in Addr Mode Key Other |- *. unfold lane_store in Addr, Mode, Key, Other |- *.
 rewrite (FixedCSRReadResult.FixedCSRReadResult.actual Snap k Mode (CSRPortOldBank.CSRPortOldBank.member _ _ Key) Other) Addr.
 apply (f_equal (bit p)).
 have Cur:=CSRPortPhysical.CSRPortPhysical.current Snap CSRPortPhysical.CSRPortPhysical.RMstatus.
 change (Store.acc 21061%num (C.current_values (view_state v))=read (C.current_values (view_state v)) 11523%num) in Cur.
 rewrite Cur /read CSRPortData.CSRPortData.twice.
 destruct m.
 - exact (CSRPortUniform.CSRPortUniform.reference Snap CSRPortUniform.CSRPortUniform.UMstatus).
 exact (CSRPortViews.CSRPortViews.reference Snap CSRPortViews.CSRPortViews.Sstatus).
Qed.
End Read.
End RFJointStatusOld.
Module RFJointSavedCommand.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortALU.CSRPortALU
 CSRPortStatusPolicy.CSRPortStatusPolicy CSRPortStatusInstructions CSRPortModeLogic.CSRPortModeLogic
 RFJointSavedPrivilege RFJointStatusOld RFJointStatusCarry.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Local Notation ask:=CSRPortLegalBits.CSRPortLegalBits.requests_write.
Local Notation fetch:=CSRPortTransactionSlim.CSRPortTransactionSlim.fetched.
Local Notation deny:=CSRPortLegalBits.CSRPortLegalBits.denied.
Local Notation zero:=CSRPortWindow.CSRPortWindow.reset.
Local Notation port:=FixedCSRReadPorts.FixedCSRReadPorts.result.
Definition source m y:=hit y (address m)=true.
Definition required choices inputs:=forall start xs final rest y w x past f m,
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 fetch f y ->deny y=false ->source m y ->RFJointGuardRead.selected_read f y w x past.
Definition used choices inputs:=forall start xs final rest y w x past f m,
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 fetch f y ->deny y=false ->source m y ->
 match f with RW|RS|RC=>RFJointReadWitness.consumed choices inputs y w x past start |_=>True end.
Lemma supplied choices inputs result:generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->used choices inputs ->required choices inputs.
Proof.
 move=> Run Along Need start xs final rest y w x past f m Init At Log Fetch Allowed Select.
 have [p [s [i [v [Old [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite At Eq cat_rcons.
 have Bank:RFJointReadWitness.consumed choices inputs y w x past start ->RFJointLastRead.requested y (w::x::past).
 { move=> Read e Member Index.
   exact (RFJointReadWitness.history choices inputs result Run Along _ _ _ _ _ Member Init Old _ _ Cut (Read _ Member Index)). }
 have Seen:=Need _ _ _ _ _ _ _ _ _ m Init At Log Fetch Allowed Select.
 destruct f;try exact Logic.I;exact (Bank Seen).
Qed.
Lemma cut choices inputs small rest:
 samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 required choices inputs ->required choices small.
Proof.
 move=> Cut First Old start xs final tail y w x past f m Init At.
 apply (Old start xs final (cat tail rest) y w x past f m (proj1 (First _) Init)).
 by rewrite Cut At -catA.
Qed.

Definition step p x y old:=
 run (pulse p put (status_issue x)) old=run (pulse p spec_put (status_reference y)) old.
Definition sw (m:bool) r:=if m then Machine r else Supervisor r.
Lemma same p m f x y old:
 (watches m p ->
 active x 79019%num=true /\ permit f y=ask f y /\
   Store.acc 76037%num x=from_nat 7 (f3 f) /\
   Store.acc 26367%num y=CSRPortDecode.CSRPortDecode.immediate (Store.acc 76035%num x) /\
   size (Store.acc 76039%num x)= 64 /\ size (Store.acc 30773%num y)= 64 /\
   RFJointIRQStep.input (index p) f x y /\
   bit p (Store.acc 76944%num x)=old /\
   (forall k,bit p (Store.acc (port k) y)=old) /\
   (Store.acc 26367%num y=zeros 5 ->Store.acc 30773%num y=zeros 64)) ->
 run (pulse p put (if active x 79019%num then Some (sw m (ex_request x)) else None)) old=
 run (pulse p spec_put (if permit f y then Some (sw m (CSRPortOpcode.CSRPortOpcode.drive f y)) else None)) old.
Proof.
 move=> Data.
 case W:(watches m p);last first.
 { case:(active x 79019%num);case:(permit f y);destruct m,p;try discriminate;reflexivity. }
 have [Armed [Permission [Tag [Imm [L [R0 [Reg [Old [Read Zero]]]]]]]]]:=Data W.
 have Consumed:RFJointIRQStep.consumed (index p) f x y.
 { unfold RFJointIRQStep.consumed. change (RFJointIRQOperands.bit (index p) (Store.acc 76944%num x)=old) in Old.
   destruct f;try exact Logic.I;rewrite Old;exact (Logic.eq_sym (Read _)). }
 have Eq:=RFJointIRQStep.request_agrees _ _ _ _ Tag Imm L R0 Reg Consumed.
 rewrite Armed Permission.
 have Write:bit p (data (ex_request x))=bit p (data (CSRPortOpcode.CSRPortOpcode.drive f y)).
 { change (RFJointIRQOperands.bit (index p) (data (ex_request x))=RFJointIRQOperands.bit (index p) (data (CSRPortOpcode.CSRPortOpcode.drive f y))).
   by rewrite !(RFJointIRQOperands.request_bit _ _ (bound p)). }
 case Ask:(ask f y).
 - destruct m,p;try discriminate;exact Write.
 have Value:=RFJointIRQDispatch.zero_request f y _ old (bound p) Zero Read Ask.
 have Hold:bit p (data (ex_request x))=old.
 { rewrite Write. exact (Logic.eq_trans (RFJointIRQOperands.request_bit _ _ (bound p)) Value). }
 destruct m,p;try discriminate;exact Hold.
Qed.

Section Use.
Context {choices inputs result start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:ProtocolRun.initial_run choices inputs start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Hypothesis Demand:required choices inputs.
Lemma accepted P b f:
 fetch f y ->CSRPortTransactionSlim.CSRPortTransactionSlim.packet f x ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 CSRPortSelectors.CSRPortSelectors.aligned x y ->
 CSRPortLegalBits.CSRPortLegalBits.privilege_prior x y ->deny y=false ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 bit P (core past)=bit P (spec (w::x::past)) ->source b y ->
 run (pulse P put (if active x 79019%num then Some (sw b (ex_request x)) else None)) (bit P (core past))=
 run (pulse P spec_put (if permit f y then Some (sw b (CSRPortOpcode.CSRPortOpcode.drive f y)) else None)) (bit P (core past)).
Proof.
 move=> Fetch Packet Frame [Same [Len Width]] Priv Good Mode Known Hit.
 apply same. move=> Watched.
 have Writable:CSRPortPermission.CSRPortPermission.writable (address b) by destruct b;vm_compute;reflexivity.
 have Ord:CSRPortPlainEnable.CSRPortPlainEnable.ordinary (address b) by destruct b;vm_compute;reflexivity.
 have Addr:=CSRPortIRQRoute.CSRPortIRQRoute.selected_address y (address b) Len Hit.
 have [ValidX [Flush [Reset [Unit [WidthP [_ [_ [Zero _]]]]]]]]:=Frame.
 have [p [s [j [u [Before [Y [_ EvY]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [c [m [Prior [W _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have FY:=Fetch. rewrite Y in FY.
 have Y0:=RFJointIRQStep.actions u EvY.
 have [_ [_ [Imm _]]]:=CSRPortTransactionSlim.CSRPortTransactionSlim.align v m u f Y0 FY.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [_ [Left Op]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
 have [En _]:=CSRPortIssueEnable.CSRPortIssueEnable.strobes Snap.
 change (Store.acc 76037%num (lane_store v)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store v))) in Op.
 change (Store.acc 76039%num (lane_store v)=CSRPortThreeView.CSRPortThreeView.src (Store.acc 8356%num (lane_store v))) in Left.
 fold (lane_store v) in En. rewrite -X in Left Op En. rewrite -Y -X in Imm. rewrite -Y in Y0.
 have Tag:Store.acc 76037%num x=from_nat 7 (f3 f) by rewrite Op (proj2 Packet);destruct f.
 have L:size (Store.acc 76039%num x)= 64 by rewrite Left /CSRPortThreeView.CSRPortThreeView.src ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have R0:size (Store.acc 30773%num y)= 64.
 { rewrite (proj1 (proj2 Y0)) /data. exact (CSRPortArithmetic.CSRPortArithmetic.width _). }
 have Src:=RFJointIRQOrigin.operand_source Run Init At Log f Fetch Packet.
 have Need:=Demand start xs final rest y w x past f b Init At Log Fetch Good Hit.
 have GPR:=RFJointGuardRead.source _ _ _ _ _ _ _ _ _ f Init Log Need Src.
 have Reg:RFJointIRQStep.input (index P) f x y.
 { destruct f;try exact Logic.I;exact (f_equal (bit P) GPR). }
 have Old:=RFJointStatusOld.local Init Prior b P Watched (Logic.eq_trans Same Addr).
 have Reads k0:bit P (Store.acc (port k0) y)=bit P (core past).
 { exact (Logic.eq_trans (RFJointStatusOld.remote Init Log b P k0 Watched Addr Mode) (Logic.eq_sym Known)). }
 refine (conj _ (conj _ (conj Tag (conj Imm (conj L (conj R0 (conj Reg (conj Old (conj Reads Zero))))))))).
 - have Legal:CSRPortPlainEnable.CSRPortPlainEnable.privileged x (address b).
   { split;first exact WidthP. unfold CSRPortLegalBits.CSRPortLegalBits.privilege_prior in Priv.
     rewrite Priv -Addr. exact Good. }
   have Armed:=CSRPortPlainEnable.CSRPortPlainEnable.legal x _ f
    (conj ValidX (conj Flush Reset)) Legal Ord Unit Tag (Logic.eq_trans Same Addr).
   have Data:=proj1 (RFJointIRQStep.actions v EvX). rewrite -X in Data.
   have Ctrl:Store.acc 79019%num x=CSRPortIssueEnable.CSRPortIssueEnable.control x by rewrite En Data.
   by rewrite /CSRPortData.CSRPortData.active Ctrl Armed.
 rewrite Y in Addr Good |- *.
 by rewrite (CSRPortPermission.CSRPortPermission.access (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) f _ Writable Addr) Good.
Qed.

End Use.
Definition response y:option command:=
 if ms y then Some ReturnM else if ss y then Some (ReturnS false) else None.
Lemma ref_returns y:CSRPortDeniedStatus.CSRPortDeniedStatus.returns y=response y.
Proof.
 unfold CSRPortDeniedStatus.CSRPortDeniedStatus.returns,response,ms,ss,branch.
 case:(active y 45115%num);case:(active y 45128%num);case:(active y 45344%num);case:(active y 45354%num);reflexivity.
Qed.
Lemma absent y:active y 11610%num=false ->status_reference y=None.
Proof.
 move=> Off.
 change (ActiveStatus.status_enabled y (active y 11610%num)=None). by rewrite Off.
Qed.
Lemma blank p x y old:zero x=false ->active x 77895%num=false ->
 CSRPortModeConditions.CSRPortModeConditions.returns x y ->
 is_zero (Store.acc 79019%num x)=true ->
 status_reference y=(if active y 11610%num then response y else None) ->
 step p x y old.
Proof.
 move=> Reset Quiet [U [S0 [M _]]] Off R.
 have D:status_issue x=(if active y 11610%num then response y else None).
 { rewrite /status_issue /choose Reset Quiet U S0 M !(CSRPortActivity.CSRPortActivity.disabled _ _ Off).
   rewrite /response. case:(active y 11610%num);last reflexivity.
   case:(ms y);case:(ss y);reflexivity. }
 rewrite /step D R /response.
 case:(active y 11610%num);case:(ms y);case:(ss y);reflexivity.
Qed.
Lemma from_idle p x y old:zero x=false ->active x 77895%num=false ->
 active y 11610%num && active y 19315%num=false ->
 CSRPortModeConditions.CSRPortModeConditions.returns x y ->
 CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->CSRPortSyncEvents.CSRPortSyncEvents.blocked y ->
 step p x y old.
Proof.
 move=> Reset Quiet Fault Ret [Bad|Off];first by rewrite /zero in Reset;rewrite Reset in Bad.
 move=> Block. apply (blank p x y old Reset Quiet Ret Off).
 case Live:(active y 11610%num);last exact (absent _ Live).
 rewrite Live in Fault. case:Block=>[Bad|D];first by rewrite Live in Bad.
 change (active y 19315%num=false) in Fault.
 rewrite (CSRPortDeniedStatus.CSRPortDeniedStatus.status y D) /CSRPortDeniedStatus.CSRPortDeniedStatus.status_rest
   /branch Live Fault ref_returns. reflexivity.
Qed.
Lemma fault p x y old:zero x=false ->active x 77895%num=true ->
 active y 11610%num=true ->active y 19315%num=true ->active x 77999%num=active y 19320%num ->
 Store.acc 76658%num x=Store.acc 19164%num y ->step p x y old.
Proof.
 move=> Reset Trap Live Fault Dest Priv.
 pose e45348 := branch (active y (45354%num)) None (Some (ReturnS (active y (45354%num)))).
 pose e45120 := branch (active y (45344%num)) e45348 None.
 pose e45121 := branch (active y (45128%num)) (Some ReturnM) e45120.
 pose e41752 := branch (active y (45115%num)) e45121 e45120.
 pose e41756 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op0 y))) e41752.
 pose e41755 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op0 y))) e41756.
 pose e41754 := branch (active y (30706%num)) e41755 e41752.
 pose e41753 := branch (active y (30666%num)) e41754 e41752.
 pose e41744 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) y)))) e41753 e41752.
 pose e41749 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op1 y))) e41744.
 pose e41748 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op1 y))) e41749.
 pose e41747 := branch (active y (28545%num)) e41748 e41744.
 pose e41746 := branch (active y (28538%num)) e41747 e41744.
 pose e41745 := branch (active y (28500%num)) e41746 e41744.
 pose e41736 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) y)))) e41745 e41744.
 pose e41741 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op2 y))) e41736.
 pose e41740 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op2 y))) e41741.
 pose e41739 := branch (active y (26375%num)) e41740 e41736.
 pose e41738 := branch (active y (26368%num)) e41739 e41736.
 pose e41737 := branch (active y (26329%num)) e41738 e41736.
 pose e41729 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) y)))) e41737 e41736.
 pose e41733 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op3 y))) e41729.
 pose e41732 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op3 y))) e41733.
 pose e41731 := branch (active y (24168%num)) e41732 e41729.
 pose e41730 := branch (active y (24129%num)) e41731 e41729.
 pose e41721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) y)))) e41730 e41729.
 pose e41726 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op4 y))) e41721.
 pose e41725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op4 y))) e41726.
 pose e41724 := branch (active y (22008%num)) e41725 e41721.
 pose e41723 := branch (active y (22003%num)) e41724 e41721.
 pose e41722 := branch (active y (21965%num)) e41723 e41721.
 pose e41713 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) y)))) e41722 e41721.
 pose e41718 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op5 y))) e41713.
 pose e41717 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op5 y))) e41718.
 pose e41716 := branch (active y (19676%num)) e41717 e41713.
 pose e41715 := branch (active y (19670%num)) e41716 e41713.
 pose e41714 := branch (active y (19631%num)) e41715 e41713.
 pose e19335 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) y)))) e41714 e41713.
 have Ref:status_reference y=Some (Exception (active y 19320%num) (Store.acc 19164%num y)).
 { change (CSRPortDeniedStatus.CSRPortDeniedStatus.status_rest y e19335=Some (Exception (active y 19320%num) (Store.acc 19164%num y))).
   unfold CSRPortDeniedStatus.CSRPortDeniedStatus.status_rest,branch. by rewrite Live Fault. }

 rewrite /step Ref /status_issue /choose Reset Trap Dest Priv. reflexivity.
Qed.
Lemma dispatch p choices inputs result start xs final rest y w x past:
 generated_lo_run choices inputs=Some result ->ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->RFObservation.logged choices start xs final (y::w::x::past) ->
 required choices inputs ->RFJointIRQOrigin.decoded RFJointGuardRead.active_only y w x past ->
 zero x=false ->active x 77895%num=false ->(active y 11610%num && active y 19315%num)=false ->
 CSRPortModeConditions.CSRPortModeConditions.returns x y ->
 bit p (core past)=bit p (spec (w::x::past)) ->step p x y (bit p (core past)).
Proof.
 move=> Run Init At Log Demand [Inactive Enabled] Reset Quiet Fault Ret Known.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Off|[f Fetch]].
 - exact (from_idle _ _ _ _ Reset Quiet Fault Ret (Inactive Off) (CSRPortSyncEvents.CSRPortSyncEvents.unrelated _ Off)).
 have [Packet [Frame [Aligned [Priv Allowed]]]]:=Enabled f Fetch.
 have [prefix [pr [i [u [Before [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [j [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [_ [X [_ EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case Bad:(deny y).
 - have [_ [_ [_ [_ [WidthP _]]]]]:=Frame.
   have Same:=proj1 Aligned. rewrite X Y in Same Priv. rewrite X in WidthP. rewrite Y in Fetch Bad.
   have [Off Block]:=CSRPortSoftware.CSRPortSoftware.denied_inputs SV SU f (RFJointIRQStep.actions v EX)
      Fetch Same WidthP Priv Bad.
   apply (from_idle _ _ _ _ Reset Quiet Fault Ret).
   + right. by rewrite X.
   right. by rewrite Y.
 have Mode:=proj1 (Allowed Bad).
 have [Live Code]:=Fetch. rewrite Live in Fault. change (active y 19315%num=false) in Fault.
 have NoneRet:ms y=false /\ ss y=false.
 { rewrite Y in Code |- *. exact (CSRPortModeRetire.CSRPortModeRetire.no_returns SU f Code). }
 have [NoM NoS]:=NoneRet.
 have [U [S0 [M _]]]:=Ret. have [Same [Len Width]]:=Aligned.
 rewrite /step (CSRPortStatusRoute.CSRPortStatusRoute.status_dut x y Width Len Same)
   (CSRPortStatusRoute.CSRPortStatusRoute.status_ref y f Code)
   /CSRPortStatusRoute.CSRPortStatusRoute.arbitration /choose Reset Quiet U S0 M
   /CSRPortDeniedStatus.CSRPortDeniedStatus.status_rest /branch Live Fault
   ref_returns /response NoM NoS /CSRPortStatusRoute.CSRPortStatusRoute.slot.
 case S1:(hit y 256).
 - exact (accepted Run Init At Log Demand p false f Fetch Packet Frame Aligned Priv Bad Mode Known S1).
 case S2:(hit y 768).
 - exact (accepted Run Init At Log Demand p true f Fetch Packet Frame Aligned Priv Bad Mode Known S2).
 case:(active x 79019%num);case:(permit f y);reflexivity.
Qed.
End RFJointSavedCommand.

Module RFJointSavedWalk.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortModeTime.CSRPortModeTime
 CSRPortModeLogic.CSRPortModeLogic CSRPortData.CSRPortData CSRPortReturnBoundary.CSRPortReturnBoundary
 RFJointSavedPrivilege RFJointStatusCarry RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation events:=RFJointEventUses.uses.
Local Notation modes:=RFJointGuardEarlier.modes.
Definition seen y w x past:=forall p,bit p (core (x::past))=bit p (visible (y::w::x::past)).
Definition prior choices inputs:=forall start path final y w x past j tail,
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat path (j::tail) ->
 logged choices start path final (y::w::x::past) ->seen y w x past.
Lemma previous choices inputs:prior choices inputs ->RFJointModeStatus.previous_bits choices inputs.
Proof.
 move=> Old start path final y w x past j rest m Init At Log _ _.
 have Bits:=Old _ _ _ _ _ _ _ _ _ Init At Log.
 apply (proj2 (projection m _ _)). destruct m;last exact (Bits SPP).
 exact (conj (Bits ML) (Bits MH)).
Qed.
Section Contextual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis GPR:RFJointGuardRead.required choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Hypothesis Saved:prior choices inputs.
Lemma before start path final rest y w x z past:
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat path rest ->
 logged choices start path final (y::w::x::z::past) ->
 forall p,bit p (core (z::past))=bit p (spec (w::x::z::past)).
Proof.
 move=> Init At Log p.
 have [q [s [i [v [Old [_ [Cut _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Full:samples inputs=cat q (i::rest) by rewrite At Cut cat_rcons.
 have Warm:=RFJointIRQPrior.warm Run At Log.
 change (bit p (core (z::past))=bit p (retire w (spec (x::z::past)))).
 rewrite /retire Warm. exact (Saved _ _ _ _ _ _ _ _ _ Init Full Old p).
Qed.
Lemma restored:windows choices inputs (fun _ _ _ _ _ x y=>RFJointLaneMode.restored x y).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Clear Live Normal Issued.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have [_ Left]:=actual _ _ _ _ _ _ _ Init A.
 have [[_ [_ Right]] _]:=actual _ _ _ _ _ _ _ Init D.
 have [Cold _]:=sampled v _ _ Run Cut EX.
 rewrite Clear (RFJointPC.length _ _ _ _ _ Old) in Cold.
 destruct past as [|z tail0];first discriminate Cold.

 have Full:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
 have Bits:=before _ _ _ _ _ _ _ _ _ Init Full D.
 apply RFJointModeStatus.projected. move=> Ret.
 unfold read in Left. rewrite Right.
 refine (Logic.eq_trans (Logic.eq_sym (RFJointModeStatus.field_norm _ _))
   (Logic.eq_trans (f_equal (RFJointModeStatus.field _) Left) _)).
 apply (proj2 (projection (CSRPortReturnBoundary.CSRPortReturnBoundary.machine (lane_store u)) _ _)).
 destruct (CSRPortReturnBoundary.CSRPortReturnBoundary.machine (lane_store u));last exact (Bits SPP).
 exact (conj (Bits ML) (Bits MH)).
Qed.
Lemma privilege:modes choices inputs.
Proof.
 exact (RFJointLaneUse.privilege choices inputs result Run Along Events GPR (previous _ _ Saved)).
Qed.
Lemma controls:windows choices inputs CSRPortModeConditions.CSRPortModeConditions.conditions.
Proof.
 have Old:=privilege. have Bits:=restored.
 apply (CSRPortModeRetire.CSRPortModeRetire.controls _ _ _ Run).
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Clear.
 have Align:=RFJointEventUses.aligned _ _ Events
     _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 split;first exact Align. split.
 - move=> Live Fault.
   have Ready:=RFJointLaneDelegation.antecedent choices inputs result RFJointGuardRead.active_only
      Run Along GPR Events (RFJointGuardRead.marker choices inputs)
      (RFJointActiveRows.narrow choices inputs Old)
      _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
   have Link:=RFJointMedeleg.linked_cell v w u (proj1 Ready) WB.
   have Cur:=CSRPortPhysical.CSRPortPhysical.current (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)
      CSRPortPhysical.CSRPortPhysical.RMedeleg.
   exact (Logic.eq_sym (Logic.eq_trans Cur Link)).
 move=> Live Normal Issued.
 have Cmd:=RFJointEventUses.instruction _ _ Events
     _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Live Normal.
 have ReturnBits:=Bits _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Clear Live Normal Issued.
 unfold packet. unfold CSRPortCommandAlignment.CSRPortCommandAlignment.instruction in Cmd.
 case:(CSRPortReturnBoundary.CSRPortReturnBoundary.machine (lane_store u)) in Cmd ReturnBits |- *.
 - exact (conj (proj1 Cmd) (conj (proj2 Cmd) ReturnBits)).
 case:(CSRPortReturnBoundary.CSRPortReturnBoundary.supervisor (lane_store u)) in Cmd ReturnBits |- *;last exact Cmd.
 exact (conj (proj1 Cmd) (conj (proj2 Cmd) ReturnBits)).
Qed.

Hypothesis Bank:RFJointSavedCommand.required choices inputs.
Lemma now start path final rest y w x past:
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat path rest ->
 logged choices start path final (y::w::x::past) ->seen y w x past.
Proof.
 move=> Init At Log.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [Z [X [W [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ At Log.
 subst x w y.
 have Mid:samples inputs=cat (rcons p a) (b::c::rest) by rewrite Seq cat_rcons.
 have [Cold Reset]:=sampled v _ _ Run Seq Ev.
 have [q [pr [sample [view [LogZ _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have Len:size p=size past.
 { have Len:=RFJointPC.length _ _ _ _ _ Tail. rewrite !size_rcons in Len. exact (RFJointModeStatus.shorten _ _ Len). }
 destruct past as [|h older].
 - have Empty:p=[::]:=RFJointModeStatus.empty_list _ Len. subst p.
   change (Some start=Some prev) in Exec. have Eq0:=Some_inj Exec. subst prev.
   have [Off OffY]:=startup v wv uv _ Init Ev Ew.
   have [_ Clear]:=sampled wv _ _ Run Mid Ew. rewrite size_rcons in Clear.
   move=> bitpos. apply (f_equal (bit bitpos)). rewrite (idle_report _ _ OffY).
   change (RFJointStatusCarry.execute (lane_store v) (zeros 64)=retire (lane_store wv) (spec [::lane_store v])).
   rewrite /RFJointStatusCarry.execute /CSRPortWindow.CSRPortWindow.reset Cold /retire Clear.
   refine (Logic.eq_trans _ (Logic.eq_sym (idle_report _ _ Off))).
   change (CSRPortStatusPorts.CSRPortStatusPorts.status_reset=retire (lane_store v) (zeros 64)). by rewrite /retire Reset.
 have Bits:=before _ _ _ _ _ _ _ _ _ Init At Log.
 have Clear:active (lane_store v) 76042%num=false:=Logic.eq_trans Cold (f_equal (fun n:nat=>n==0) Len).
 have Earlier:=RFJointGuardRead.marker choices inputs.
 have Modes:=RFJointActiveRows.narrow choices inputs privilege.
 have Decode:=RFJointEventUses.actual choices inputs result RFJointGuardRead.active_only Run Along Events Earlier Modes
    _ _ _ _ _ _ _ _ Init At Log.
 have [Align [Deleg Ret]]:=controls _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu Clear.
 have [Warm [_ [_ [Trap Decision]]]]:=CSRPortEventCold.CSRPortEventCold.actual
   _ _ _ Run _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 have [Active NoIRQ]:=Trap Align.
 have Mode:=privilege _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 have D:=RFJointLaneDelegation.delegation choices inputs result RFJointGuardRead.active_only Run Along GPR Events Earlier Modes
   _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 move=> bitpos.
 have Left:=proj1 (RFJointSavedPrivilege.update bitpos _ _ _ _ _ _ _ Init LogZ).
 have Right:=proj2 (proj2 (RFJointSavedPrivilege.update bitpos _ _ _ _ _ _ _ Init Log)).
 rewrite Left Right /issue_port /CSRPortWindow.CSRPortWindow.reset Clear -(Bits bitpos).
 pose x:=lane_store v. pose y:=lane_store uv.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Active.
 change (RFJointSavedCommand.step bitpos x y (bit bitpos (core (h::older)))).
 case T:(active x 77895%num).
 - have /andP [Live Fault]:=Logic.eq_trans (Logic.eq_sym Active) T.
   have Same:=RFJointGuardSwitch.destination (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)
     (ActualEdgeSnapshot.ActualEdgeSnapshot.snap uv) Align (NoIRQ Live) Live (Mode Live) (D Live Fault).
   exact (RFJointSavedCommand.fault _ _ _ _ Clear T Live Fault Same (Mode Live)).
 exact (RFJointSavedCommand.dispatch bitpos _ _ _ _ _ _ _ _ _ _ _ Run Init At Log Bank Decode Clear T
     (Logic.eq_trans (Logic.eq_sym Active) T) (Ret T) (Bits bitpos)).
Qed.
End Contextual.

Section Derive.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis GPR:RFJointGuardRead.required choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Hypothesis Bank:RFJointSavedCommand.required choices inputs.
Lemma bounded n:forall start path final y w x past rest,
 size path<=n ->ProtocolRun.initial_run choices inputs start ->samples inputs=cat path rest ->
 logged choices start path final (y::w::x::past) ->seen y w x past.
Proof.
 elim:n=>[|n IH].
 - move=> start path final y w x past rest Bound Init At Log.
   rewrite (RFJointPC.length _ _ _ _ _ Log) in Bound. discriminate Bound.
 move=> start path final y w x past rest Bound Init At Log.
 have NE:path<>[::].
 { move=> E. have Len:=RFJointPC.length _ _ _ _ _ Log. rewrite E in Len. discriminate Len. }
 have [small [ret [Tiny [Legal [Eq First]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along At NE.
 have Crop:samples inputs=cat (samples small) rest by rewrite Eq.
 have Earlier:prior choices small.
 { move=> s q st z a b older j tail Base Part Before.
   have Full:samples inputs=cat q (j::(tail++rest)) by rewrite Crop Part -catA.
   have Short:size q<=n.
   { have Long:size q<size path.
     { rewrite -Eq Part mathcomp.ssreflect.seq.size_cat. change (size q<size q+(size tail).+1).
       by rewrite addnS ltnS leq_addr. }
     exact (leq_trans Long Bound). }
   exact (IH _ _ _ _ _ _ _ _ Short (proj1 (First s) Base) Full Before). }
 exact (now choices small ret Tiny Legal (RFJointGuardRead.pfx _ _ _ _ Crop First GPR)
   (RFJointLaneMode.project _ _ _ _ _ Crop First Events) Earlier
   (RFJointSavedCommand.cut _ _ _ _ Crop First Bank)
   start path final [::] y w x past (proj2 (First _) Init) ltac:(by rewrite Eq cats0) Log).
Qed.
Theorem status:RFJointModeStatus.previous_bits choices inputs.
Proof.
 apply previous. move=> start path final y w x past j tail Init At Log.
 exact (bounded _ _ _ _ _ _ _ _ _ (leqnn _) Init At Log).
Qed.
End Derive.

Section Original.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Event:windows choices inputs (EventReplayConsumed.conditions choices).
Hypothesis Read:RFJointReadWitness.used choices inputs.
Hypothesis SavedRead:RFJointSavedCommand.used choices inputs.
Let Events:windows choices inputs (events choices):=
 EventReplayClients.combined _ _ (proj1 (EventReplayConsumed.equivalent _ _) Event).
Let GPR:=RFJointReadWitness.sufficient choices inputs result Run Along Read.
Let Bank:=RFJointSavedCommand.supplied choices inputs result Run Along SavedRead.
Theorem fields:RFJointModeStatus.previous_bits choices inputs.
Proof. exact (status choices inputs result Run Along GPR Events Bank). Qed.
Theorem mode:modes choices inputs.
Proof. exact (RFJointLaneUse.privilege choices inputs result Run Along Events GPR fields). Qed.
Theorem row30:
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof. exact (RFJointLaneUse.row30 choices inputs result Run Along Event fields Read). Qed.
Hypothesis PC:RFJointGuardTraps.checks choices inputs.
Theorem row33:
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <-> RFJointGuardEffective.scope false choices inputs result.
Proof. exact (RFJointLaneUse.row33 choices inputs result Run Along Event fields Read PC). Qed.
Theorem row37:
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <-> RFJointGuardEffective.scope true choices inputs result.
Proof. exact (RFJointLaneUse.row37 choices inputs result Run Along Event fields Read PC). Qed.
End Original.
End RFJointSavedWalk.
Definition mode_close_audit:=
 (@RFJointStatusOld.local,@RFJointStatusOld.remote,@RFJointSavedCommand.supplied,
  @RFJointSavedCommand.same,@RFJointSavedCommand.accepted,@RFJointSavedCommand.blank,
  @RFJointSavedCommand.fault,@RFJointSavedCommand.dispatch,
  @RFJointSavedWalk.controls,@RFJointSavedWalk.now,@RFJointSavedWalk.bounded,
  @RFJointSavedWalk.fields,@RFJointSavedWalk.mode,
  @RFJointSavedWalk.row30,@RFJointSavedWalk.row33,@RFJointSavedWalk.row37).
Print Assumptions mode_close_audit.
