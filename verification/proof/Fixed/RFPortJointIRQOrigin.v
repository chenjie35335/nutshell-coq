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
From NutFixed Require Import RFPortJointIRQVisible CSRPortArithmetic CSRPortALU
 CSRPortData CSRPortWindow CSRPortReserved CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent CSRPortDecode.

From NutFixed Require Import RFPortJointIRQRules RFPortJointScoreBits.
From NutFixed Require Import RFPortJointIRQStep RFPortJointPC CSRPortModeTime CSRPortOpcode CSRPortIRQRoute CSRPortTransactionSlim CSRPortRS1Prior CSRPortWritePolicy.
From NutFixed Require Import CSRPortActiveState CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointIRQInduction FixedCSRReadPorts FixedCSRXLen CSRPortPlainFrame CSRPortLegalBits.
From NutFixed Require Import CSRPortPermission CSRPortPlainEnable CSRPortIssueEnable CSRPortThreeView.
From NutFixed Require Import RFPortJointIRQDispatch RFPortJointGranted RFPortJointGrant
 CSRPortLoggedGrant CSRPortLoggedPacket CSRPortMasterPath RFPortJointOperands RFPortStorage
 CSRPortPlainOther CSRPortActivity CSRPortDeniedIRQ CSRPortInvalidForms CSRPortPrivCheck
 FixedCSRAllowed CSRPortIRQSlot.
From NutFixed Require Import CSRPortPlainIdle CSRPortSelectors.
Module RFJointIRQOrigin.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortALU.CSRPortALU
 RFJointIRQLedger RFJointIRQRules RFJointIRQOperands RFJointIRQPrior RFJointIRQStep RFJointIRQInduction RFJointIRQDispatch.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation fetched:=CSRPortTransactionSlim.CSRPortTransactionSlim.fetched.
Local Notation packet:=CSRPortTransactionSlim.CSRPortTransactionSlim.packet.
Local Notation denied:=CSRPortLegalBits.CSRPortLegalBits.denied.
Local Notation priv:=CSRPortLegalBits.CSRPortLegalBits.privilege_prior.
Section History.
Context {choices inputs result init start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Lemma operand_source op:fetched op y -> packet op x -> @source_window y w x past op.
Proof.
 move=> Fetch [_ Func].
 have [p [s0 [j [u [Earlier [Y [E EvU]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [k [m [Before [W [X Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [z [s2 [a [v [_ [V _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have Split:samples inputs=q++k::j::rest by rewrite At E X !cat_rcons.
 have Reset:=proj1 (CSRPortModeTime.CSRPortModeTime.sampled m q (j::rest) Run Split Eval).
 rewrite -W (RFJointPC.length _ _ _ _ _ Before) in Reset.
 have Live:is_zero (Store.acc 8544%num w)=true.
 { rewrite W in Reset |- *. change (~~is_zero (Store.acc 76042%num (C.current_values (view_state m))) = false) in Reset.
   have Snap:=RFStorage.snapshot m.
   rewrite (NutFixed.CheckerWiring.path_value Snap _ _ _ _ CSRPortMasterPath.CSRPortMasterPath.master) in Reset.
   unfold lane_store. rewrite (NutFixed.CheckerWiring.path_value Snap _ _ _ _ CSRPortLoggedGrant.CSRPortLoggedGrant.reset_path).
   exact (negbFE Reset). }
 have FY:=Fetch. rewrite Y in FY.
 have [Word [_ [Index _]]]:=CSRPortTransactionSlim.CSRPortTransactionSlim.align v m u op (actions u EvU) FY.
 rewrite -Y -V in Word Index.
 have Code:=proj2 Fetch. rewrite Word in Code.
 have NZ:Store.acc 8366%num x<>zeros 7 by rewrite Func;destruct op;discriminate.
 have [stalls [issue [tail [f [pkt [p0 [Eq [Quiet [Issued [Push [Pos [Pattern Operating]]]]]]]]]]]]:=
   CSRPortLoggedPacket.CSRPortLoggedPacket.ownership _ _ _ _ _ _ _ _ Init Before Code NZ.
 have [Kind Addr]:=CSRPortLoggedGrant.CSRPortLoggedGrant.source _ _ _ _ _ _ _ _ _ _ op Before Issued Push Pos Pattern Operating.
 have Grant:=RFJointGranted.actual _ _ _ _ _ _ _ _ _ false Init Log (negbTE (proj1 Fetch)).
 have Pulse:RFJointOperands.issued false y w [::] x past.
 { exists stalls,issue,tail. split;first exact Eq. split;first exact Issued.
   split;first exact Kind. split.
   - change (to_nat (Store.acc 8499%num issue)=to_nat (Store.acc 26367%num y)).
     by rewrite Addr Index.
   exact (conj Live (RFJointGrant.issued _ _ _ Grant _ _ _ Eq Quiet Issued)). }
 destruct op;try exact Logic.I;exact Pulse.
Qed.
End History.
Definition bank (b:bool):=if b then CSRPortIRQSlot.CSRPortIRQSlot.Pending else CSRPortIRQSlot.CSRPortIRQSlot.Enable.
Local Notation target:=CSRPortIRQSlot.CSRPortIRQSlot.target.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Lemma which b y:size (Store.acc 19671%num y)= 12 ->
 target (bank b) y=None \/ exists sup, Store.acc 19671%num y=addr b sup.
Proof.
 move=> L.
 case S:(hit y (number b true)).
 - right. exists true. rewrite (proj1 (addresses b true)).
   exact (CSRPortIRQRoute.CSRPortIRQRoute.selected_address _ _ L S).
 case M:(hit y (number b false)).
 - right. exists false. rewrite (proj1 (addresses b false)).
   exact (CSRPortIRQRoute.CSRPortIRQRoute.selected_address _ _ L M).
 left. destruct b;cbn [number] in S, M;cbn [bank target];by rewrite S M.
Qed.
Lemma foreign b i x y f :
 fetched f y -> target (bank b) y=None ->
 size (Store.acc 79019%num x)= 1 ->
 size (Store.acc 19671%num y)= 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 78923%num x=Store.acc 79019%num x -> quiet b i y x.
Proof.
 move=> [Live Code] Miss W L Same M.
 have D:=CSRPortIRQSlot.CSRPortIRQSlot.issued (bank b) x y W L Same M.
 have R0:=CSRPortIRQSlot.CSRPortIRQSlot.reference (bank b) y f Live Code.
 unfold CSRPortIRQSlot.CSRPortIRQSlot.decode in D,R0. rewrite Miss in D R0.
 have A:issued b x=None.
 { have Z:CSRPortIRQSlot.CSRPortIRQSlot.dut (bank b) x=None by rewrite D;case:(CSRPortIRQRoute.CSRPortIRQRoute.writing x).
   by destruct b. }
 have B:reported b y=None.
 { have Z:CSRPortIRQSlot.CSRPortIRQSlot.spec (bank b) y=None by rewrite R0;case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
   by destruct b. }
 by rewrite /quiet A B.
Qed.
Lemma idle {choices phase states st te} (snap:S.snapshot choices phase states st te) b i y:
 let x:=C.current_values st in
 CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 (CSRPortData.CSRPortData.active y 11610%num=false \/ CSRPortInvalidForms.CSRPortInvalidForms.disabled y) ->
 quiet b i y x.
Proof.
 move=> x Idle Ref.
 have M:Store.acc 78923%num x=Store.acc 79019%num x:=proj2 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap).
 have D:issued b x=None.
 { destruct b.
   - change (CSRPortIRQIntent.CSRPortIRQInstructions.sip_issue x=None).
     unfold CSRPortIRQIntent.CSRPortIRQInstructions.sip_issue, CSRPortWindow.CSRPortWindow.reset.
     case:Idle=>[Reset|Write];first by rewrite Reset.
     case:(CSRPortData.CSRPortData.active x 76042%num);first reflexivity.
     by rewrite M !(CSRPortActivity.CSRPortActivity.disabled _ _ Write).
   change (CSRPortIRQIntent.CSRPortIRQInstructions.sie_issue x=None).
   unfold CSRPortIRQIntent.CSRPortIRQInstructions.sie_issue, CSRPortWindow.CSRPortWindow.reset.
   case:Idle=>[Reset|Write];first by rewrite Reset.
   case:(CSRPortData.CSRPortData.active x 76042%num);first reflexivity.
   by rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). }
 have R0:reported b y=None.
 { case:Ref=>[Off|G];first exact (inactive b y Off).
   destruct b;[exact (CSRPortDeniedIRQ.CSRPortDeniedIRQ.sip y G)|exact (CSRPortDeniedIRQ.CSRPortDeniedIRQ.sie y G)]. }
 by rewrite /quiet D R0.
Qed.
Lemma denied_quiet {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) b i f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 CSRPortALU.CSRPortALU.operands x -> fetched f y -> Store.acc 78898%num x=Store.acc 19671%num y ->
 size (Store.acc 76658%num x)= 2 -> priv x y -> denied y=true -> quiet b i y x.
Proof.
 move=> x y Oper Fetch Same Width Priv Bad.
 have Ins:ltB (Store.acc 76658%num x) (extract 9 8 (Store.acc 78898%num x))=true.
 { unfold priv in Priv. rewrite Same Priv. exact Bad. }
 have Off:=CSRPortPrivCheck.CSRPortPrivCheck.blocked_write x Width Ins.
 have Idle:CSRPortPlainOther.CSRPortPlainOther.disabled (Some x).
 { right. have A:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes v). have B:=proj1 Oper.
   unfold x in B,Off |- *. rewrite A B. unfold CSRPortIssueEnable.CSRPortIssueEnable.control in Off. by rewrite Off. }
 have Invalid:FixedCSRAllowed.FixedCSRAllowed.invalid y (CSRPortLegalBits.CSRPortLegalBits.mapped f).
 { rewrite /FixedCSRAllowed.FixedCSRAllowed.invalid. unfold denied in Bad. by rewrite Bad. }
 apply (idle v b i y Idle). right.
 exact (CSRPortInvalidForms.CSRPortInvalidForms.actual u f (proj2 Fetch) Invalid).
Qed.
Definition decoded accept y w x past :=
 (CSRPortPlainOther.CSRPortPlainOther.unrelated y -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x)) /\
 (forall f,fetched f y -> packet f x /\ CSRPortPlainFrame.CSRPortPlainFrame.frame x y /\
   CSRPortSelectors.CSRPortSelectors.aligned x y /\ priv x y /\
   (denied y=false -> FixedCSRXLen.FixedCSRXLen.rv64 y /\
   CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past))).
Theorem route_window accept b i choices inputs result init start xs final rest y w x past :
 generated_lo_run choices inputs=Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 i<64 -> common b i -> decoded accept y w x past -> covered b i (w::x::past) ->
 routed accept b i y w x past.
Proof.
 move=> Run Init At Log N G [Inactive Enabled] Short.
 have [p [s0 [j [u [Earlier [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [k [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [z [s2 [a [v [_ [V [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Other|[f Fetch]].
 - left. have Idle:=Inactive Other. rewrite V in Idle |- *.
   apply (idle SV b i y Idle). case:Other=>[Off|Bad];first by left.
   right. move=> g. by rewrite (Bad g).
 have [Packet [Frame [[Same [L W]] [Priv Legal]]]]:=Enabled f Fetch.
 have M:Store.acc 78923%num x=Store.acc 79019%num x.
 { rewrite V. exact (proj2 (CSRPortIssueEnable.CSRPortIssueEnable.strobes SV)). }
 case:(which b y L)=>[Miss|[sup Addr]].
 - left. exact (foreign _ _ _ _ _ Fetch Miss W L Same M).
 case Bad:(denied y).
 - left. have [_ [_ [_ [_ [Width _]]]]]:=Frame.
   rewrite V Y in Same Priv |- *. rewrite V in Width. rewrite Y in Fetch Bad.
   exact (denied_quiet SV SU b i f (actions v EvX) Fetch Same Width Priv Bad).
 have [Mode GPR]:=Legal Bad.
 have Src:=operand_source Run Init At Log f Fetch Packet.
 case Sel:(selected b sup i).
 - exact (accepted Run Init At Log _ _ _ _ _ N Sel Fetch Packet Addr Mode Frame Priv Bad GPR Src Short).
 destruct sup;rewrite /selected G /= in Sel;last discriminate Sel.
 left. exact (supervisor_keeps _ _ _ _ _ N G Sel Fetch Addr W M Same).
Qed.
End RFJointIRQOrigin.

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
From NutFixed Require Import CSRPortQueueDecode CSRPortOwnedOperation CSRPortQueuePush CSRPortQueueRead
 CSRPortDecoderPaths CSRPortDecoderOverride CSRPortDecoderFault CSRPortOpcode CSRPortTransaction
 CSRPortIssueOrigin CSRPortIssueRegisters CSRPortIssueCapture CSRPortReferenceAddress DUTAdd64Cone.
From NutFixed Require Import CSRPortPlainFrame CSRPortPlainRead CSRPortQueuePacket CSRPortPlainMatch
 CSRPortReadSources.
From NutFixed Require FixedCSRXLen.
From NutFixed Require Import CSRPortNonzero CSRPortSelectors.
From NutFixed Require Import CSRPortPlainAccess.
From NutFixed Require Import EventPortSignals.
From NutFixed Require Import RFPortObservation RFPortRun CSRPortTransactionSlim CSRPortLegalBits RFPortJointIRQInduction RFPortJointIRQDispatch
 RFPortJointIRQRules RFPortJointIRQStep RFPortJointMode RFPortJointThree RFPortJointCycle RFPortJoint
 CSRPortPlainIdle CSRPortEventOwnership CSRPortNoForeign CSRPortPlainWalk CSRPortEventRequests.
Module RFJointIRQClosure.
Import CSRPortSelectors.CSRPortSelectors CSRPortQueueRead.CSRPortQueueRead
 CSRPortQueuePush.CSRPortQueuePush.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault
 CSRPortQueueDecode.CSRPortQueueDecode CSRPortOwnedOperation.CSRPortOwnedOperation
 CSRPortTransaction.CSRPortTransaction CSRPortPlainFrame.CSRPortPlainFrame
 CSRPortPlainRead.CSRPortPlainRead CSRPortReadSources.CSRPortReadSources
 CSRPortPlainMatch.CSRPortPlainMatch.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem packed_frame inputs result init start xs f :
 generated_lo_run choices inputs = Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 size xs < R.input_count inputs -> i0 = ResetExecution.ResetExecution.P.cycle_sample inputs (size xs) ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f y ->
 Store.acc 8366%num x <> zeros 7 ->
 frame x y /\ aligned x y /\ CSRPortTransactionSlim.CSRPortTransactionSlim.packet f x.
Proof.
 move=> Run Init Trace Bound Sample EX Mid WB Fetch.
 have [Frame _] := evidence v w u inputs result init start xs f Run Init Trace Bound Sample EX Mid WB Fetch.
 have [issue [Past [Saved [Code Continue]]]] := owned v w u f init start xs Init Trace EX WB Fetch.
 have [packet [p [Origin [Fields [Pattern [U Rest]]]]]] :=
   CSRPortQueueDecode.CSRPortQueueDecode.decode _ _ _ _ _ _ Init Past Code.
 move=> NZ.
 have [ph [states [st [te [Snapshot Eq]]]]]:=source_snapshot _ _ _ _ _ _ Origin.
 subst packet.
 have FromIssue:fresh Func issue = C.fit (Fuint 7) (decoded Op p (C.current_values st)).
 { change (C.fit (Fuint 7) (Store.acc (output Op) issue) =
           C.fit (Fuint 7) (decoded Op p (C.current_values st))). by rewrite Fields. }
 have Live:C.fit (Fuint 7) (decoded Op p (C.current_values st)) <> zeros 7.
 { move=> Zero. apply NZ. exact (Logic.eq_trans (Saved Func) (Logic.eq_trans FromIssue Zero)). }
 have [K Value]:=CSRPortNonzero.CSRPortNonzero.operating Snapshot p f Pattern Live.
 have Fnc:fresh Func issue = from_nat 7 (f3 f).
 { rewrite FromIssue Value. apply dut_fit_at_width. exact (size_from_nat _ _). }
 have Packed:=CSRPortQueuePacket.CSRPortQueuePacket.packed _ _ _ _ _ _ _ Origin Fields Pattern K Fnc.
 have Link : Store.acc 76035%num x = C.fit (Fuint 64) (CSRPortIssueCapture.CSRPortIssueCapture.held Inst x) :=
   NutFixed.CheckerWiring.path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have Word : Store.acc 76035%num x = fresh Inst issue.
 { rewrite Link (Saved Inst). unfold fresh. cbn [CSRPortIssueRegisters.CSRPortIssueRegisters.width]. apply fitted_twice. }
 have Src: Store.acc 8355%num x = sext 52 (CSRPortReferenceAddress.CSRPortReferenceAddress.address (instruction (Store.acc 76035%num x))).
 { rewrite Word. exact (Logic.eq_trans (Saved Right) (proj1 Packed)). }
 have [_ [Addr _]]:=align v w u f (operands u WB) Fetch.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [Root _]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
 have Same: Store.acc 78898%num x = Store.acc 19671%num y.
 { unfold lane_store in Src,Addr |- *. by rewrite Root Src projected Addr. }
 have Len:size (Store.acc 19671%num y) = 12 by rewrite Addr /CSRPortReferenceAddress.CSRPortReferenceAddress.address size_extract.
 split;first exact Frame. split.
 - split; first exact Same. split;first exact Len.
   have [En Fix]:=CSRPortIssueEnable.CSRPortIssueEnable.strobes Snap. have X:=proj1 (operands v EX).
   unfold lane_store in X |- *. rewrite En X. exact (CSRPortPlainMatch.CSRPortPlainMatch.control_width x).
 - exact (conj Src (Logic.eq_trans (Saved Func) Fnc)).
Qed.
End Triple.
Import LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun RFJointIRQOrigin.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Definition before choices accept start path final :=
 forall u tail,RFObservation.logged choices start path final (u::tail) ->
 RFJointCycle.all_before accept tail.
Definition mode choices accept :=
 fun start path (_ _:C.circuit_state) final x y =>
 before choices accept start path final ->
 CSRPortData.CSRPortData.active y 11610%num=true ->
 CSRPortLegalBits.CSRPortLegalBits.privilege_prior x y.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Short:windows choices inputs (fun start path _ _ final _ _=>before choices accept start path final).
Hypothesis Modes:windows choices inputs (mode choices accept).
Theorem actual start xs final rest y w x past :
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 decoded accept y w x past.
Proof.
 move=> Init Full Log.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 subst x w y.
 have [Translation Active]:=CSRPortEventOwnership.CSRPortEventOwnership.derive _ _ Events
   _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 split.
 - move=> Other. apply (CSRPortPlainIdle.CSRPortPlainIdle.idle (PCPortRegisters.PCPortRegisters.snap v)).
   exact (CSRPortNoForeign.CSRPortNoForeign.inactive v wv uv inputs result start p rest
     Run Along Init Seq Exec Ew Translation Other).
 move=> f Fetch.
 have NZ:Store.acc 8366%num (lane_store v)<>zeros 7 by rewrite (Active f Fetch);destruct f;discriminate.
 have [Bound [At _]]:=CSRPortPlainWalk.CSRPortPlainWalk.timing _ _ _ _ _ _ Run Seq.
 have [Frame [Aligned Packet]]:=packed_frame v wv uv inputs result _ start p f
   Run Init Exec Bound At Ev Ew Eu Fetch NZ.
 have Prev:=Short _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 have Rel:=Modes _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu Prev (proj1 Fetch).
 refine (conj Packet (conj Frame (conj Aligned (conj Rel _)))).
 move=> _. split.
 - have H:=RFJointMode.startup _ _ _ Run.
   rewrite Full in H. have Prior:RFJointMode.high xs.
   { destruct xs;first exact Logic.I. exact H. }
   exact (proj2 (proj1 (RFJointMode.history _ _ _ _ _ _ Init Log Prior)) ltac:(discriminate)).
 have D:=RFObservation.append _ _ _ _ _ c final _ Tail ltac:(by rewrite !size_rcons) (view_root uv).
 exact (Prev _ _ D).
Qed.
Theorem common_reduction (Valid:RFJoint.proved accept) b sup:
 CheckerRows.CheckerRows.property (RFJointIRQLedger.line b sup) choices (R.observation_phase inputs) (C.final_state result)
 <-> RFJointIRQInduction.on_check b sup choices inputs result (RFJointIRQInduction.outside b).
Proof.
 apply (RFJointIRQInduction.scope _ Valid _ _ _ _ _ Run).
 move=> start stores state Init Log Root On i N G.
 refine (RFJointIRQDispatch.prefix_progress _ Valid _ _ _ _ _ _ _ Run Init N _ stores _ _ [::] Log
   (Logic.eq_sym (cats0 _))).
 move=> xs final rest y w x past Window At Prior.
 exact (route_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Init At Window N G
   (actual _ _ _ _ _ _ _ _ Init At Window) Prior).
Qed.
End Actual.
End RFJointIRQClosure.

Definition irq_origin_audit :=
 (@RFJointIRQOrigin.operand_source,
  @RFJointIRQOrigin.which,
  @RFJointIRQOrigin.foreign,
  @RFJointIRQOrigin.idle,
  @RFJointIRQOrigin.denied_quiet,
  @RFJointIRQOrigin.route_window,
  @RFJointIRQClosure.packed_frame,
  @RFJointIRQClosure.actual,
  @RFJointIRQClosure.common_reduction).
Print Assumptions irq_origin_audit.
