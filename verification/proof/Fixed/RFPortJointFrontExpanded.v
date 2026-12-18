From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointRecognized RFPortJointZeroFetch RFPortJointThree
 RFPortJointEventEnable RFPortJointWBResult CSRPortEventClear CSRPortEventTrace
 CSRPortEventRequests CSRPortPlainWalk RFPortJointTrapFree RFPortJointTrapDrop RFPortJointFaultBlock CSRPortData.
From NutFixed Require Import RFPortJointAlternate RFPortJointKindClass RFPortJointKindInverse
 RFPortJointEnableWitness CSRPortDecoderTable.
From NutFixed Require Import RFPortJointNoDestination RFPortJointNotAtom CSRPortAtomInverse RFPortJointPrimeGuard RFPortJointZeroPage RFPortJointDiscard RFPortJointCompactZero RFPortJointGateReject.
From NutFixed Require Import RFPortJointReportClass RFPortJointReportClear RFPortJointReportPermit RFPortJointPrimeClass RFPortJointStackClass RFPortJointJumpDenied RFPortJointNotCustom RFPortJointHint.
Module RFJointFrontExpanded.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition leftover u x older:=
 writer u=None -> is_zero (Store.acc 75730%num u)=false -> RFJointWBResolution.silent x=false ->
 forall issue f pkt n owner r, RFJointPCOrigin.packet older issue f pkt n owner ->
 List.In r CSRPortDecoderTable.CSRPortDecoderTable.aKind ->
 RFJointKindInverse.writing r -> RFJointKindInverse.matched (Store.acc 83858%num pkt) r ->
 CSRPortAtomInverse.CSRPortAtomInverse.leaf_ok r=false -> RFJointNotCustom.custom r=false -> RFJointKindClass.force_zero r=false ->
 (RFJointNoDestination.normal r=false /\ RFJointPrimeGuard.forced r=false) ->
 ~ RFJointDiscard.zero_field (Store.acc 83858%num pkt) ->
 RFJointCompactZero.known r=false -> RFJointReportClass.load r=false -> RFJointPrimeClass.load r=false -> RFJointStackClass.family r=false -> RFJointHint.hint r=false ->
 (RFJointGateReject.conditional r -> RFJointJumpDenied.denied r u) ->
 RFJointAlternate.handled x older.
Lemma resolve choices inputs result start xs states u w x older rest:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs -> samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) -> RFJointActive.valid u ->
 CSRPortEventRequests.CSRPortEventRequests.checked x u (CSRPortEventTrace.CSRPortEventTrace.origin older) ->
 Store.acc 75994%num x=[::true] -> RFJointFaultBlock.blocks u x=false ->
 (writer u=None \/ is_zero (Store.acc 75730%num u)=true) -> leftover u x older -> RFJointAlternate.handled x older.
Proof.
 move=> Run Init Along Whole Full Valid Checked EX Blocks Condition Pending.
 have [p [s1 [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Full.
 have [q [s0 [j [wv [Log _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 case Silent:(RFJointWBResolution.silent x);first exact (or_introl (or_introl Silent)).
 case Live:(is_zero (Store.acc 8363%num x)).
 - left. left. by rewrite /RFJointWBResolution.silent Live.
 have [issue [f [pkt [n [owner [r [Origin [Member [Writing Match]]]]]]]]]:=
   RFJointEnableWitness.actual _ _ _ _ _ _ _ Init Log Live.
 case Z:(RFJointKindClass.force_zero r).
 - right. exists issue,f,pkt,n,owner. exact (conj Origin (RFJointKindClass.zero _ _ Match Z)).
 - have Legal:=RFJointNotAtom.actual choices inputs start xs states rest u w x older f pkt r
      Init Along Whole Full (proj1 (proj2 Origin)) Match.
   have Standard:=RFJointNotCustom.actual choices inputs start xs states rest u w x older f pkt r
      Init Along Whole Full (proj1 (proj2 Origin)) Match.
   have Fetch:=RFJointZeroPage.ok _ _ _ _ _ _ _ _ _ Init Full Checked Valid Live.
   have No:writer u=None by case:Condition=>[H|Bad];[exact H|rewrite Fetch in Bad].
   case Prime:(RFJointPrimeGuard.forced r).
   + exfalso. exact (RFJointPrimeGuard.proven choices start xs states u w x older issue f pkt n owner r Full Valid No Fetch Origin Match Prime).
   case Neither:(RFJointNoDestination.normal r).
   2:{ case Compact:(RFJointCompactZero.known r).
       - have C0:=RFJointCompactZero.proven choices start xs states u w x older issue f pkt n owner r Full Valid No Fetch Origin Match Compact.
         left. right. exists issue,f,pkt,n,owner. exact (conj Origin C0).
       have Remaining: ~RFJointDiscard.zero_field (Store.acc 83858%num pkt) -> RFJointAlternate.handled x older.
       { move=> NZ.
         have Clear:=RFJointReportClear.clear choices start xs states u w x older issue f pkt n owner
               Full Checked Valid EX Fetch Origin.
         have Permit:=fun z=>RFJointReportPermit.allowed choices start xs states u w x older issue f pkt n owner z
               Full Valid Fetch Origin Clear Blocks.
         case Alias:(RFJointHint.hint r).
         - have Suppress:=RFJointHint.resolve choices start xs states u w x older issue f pkt n owner r
              Full Valid No Fetch Origin Match Alias.
           right. exists issue,f,pkt,n,owner. exact (conj Origin Suppress).
         case StackCase:(RFJointStackClass.family r).
         - have Values:=RFJointStackClass.resolve choices start xs states u w x older issue f pkt n owner r
               Full Valid No Fetch Origin Match StackCase Permit.
           left. right. exists issue,f,pkt,n,owner. exact (conj Origin Values).
         case LoadP:(RFJointPrimeClass.load r).
         - have [z [MemberZ Off]]:=RFJointPrimeClass.actual choices start xs states u w x older issue f pkt n owner r
               Full Valid No Fetch Origin Match LoadP.
           exfalso. exact (RFJointReportPermit.allowed choices start xs states u w x older issue f pkt n owner z
               Full Valid Fetch Origin Clear Blocks MemberZ Off).
         case Load:(RFJointReportClass.load r).
         - have [z [MemberZ Off]]:=RFJointReportClass.actual choices start xs states u w x older issue f pkt n owner r
               Full Valid No Fetch Origin Match NZ Load.
           exfalso. exact (RFJointReportPermit.allowed choices start xs states u w x older issue f pkt n owner z
               Full Valid Fetch Origin Clear Blocks MemberZ Off).
         exact (Pending No Fetch Silent _ _ _ _ _ _ Origin Member Writing Match Legal Standard Z (conj Neither Prime) NZ Compact Load LoadP StackCase Alias
           (fun Guard=>RFJointJumpDenied.actual choices inputs result start xs states rest u w (x::older) r
             Run Init Whole Full
             (RFJointGateReject.actual choices start xs states u w x older issue f pkt n owner r Full Valid No Fetch Origin Match NZ Guard))). }
       case A:(extract 1 0 (Store.acc 83858%num pkt)==[::true;true]).
       - case B:(extract 11 7 (Store.acc 83858%num pkt)==zeros 5).
         + right. exists issue,f,pkt,n,owner. exact (conj Origin (or_introl (conj (eqP A) (eqP B)))).
         + apply Remaining. move=> [_ E]. exact (elimF eqP B E).
       - apply Remaining. move=> [E _]. exact (elimF eqP A E). }
   have Discard:=RFJointNoDestination.proven _ _ _ _ _ _ _ _ _ _ _ _ _ _ Full Valid No Fetch Origin Match Neither.
   right. exists issue,f,pkt,n,owner. exact (conj Origin (or_introl Discard)).
Qed.
Definition remaining u x older :=
 if rd u (RFJointDestinationISA.format u)==0 then
   RFJointFaultBlock.blocks u x=false ->
   (writer u=None \/ is_zero (Store.acc 75730%num u)=true) -> leftover u x older
 else RFJointFaultBlock.blocks u x=false.
Section Coverage.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T * seq bits)) (req:RFJoint.rule).
Definition command :=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 remaining u x older /\
 forall lane row,List.In lane lanes -> index lane=rd u (RFJointDestinationISA.format u) ->
    writer u=Some row -> selected lane u=Some (row_data row) -> wrote (index lane) w=true ->
    req lane u w (x::older).
Theorem reduce result : generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
   (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 command -> RFJointAlternate.command choices inputs req.
Proof.
 move=> Run Along Raw Source start xs states u w x older rest Init Full Log Live Fire Own EX.
 have [Front Rule]:=Source _ _ _ _ _ _ _ _ Init Full Log Live Fire Own EX.
 split;last exact Rule.
 unfold RFJointAlternate.fronts. unfold remaining in Front.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 have D:=RFObservation.append _ _ _ _ _ c states _ Tail ltac:(by rewrite !size_rcons) (view_root uv).
 have Need:=Raw _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 rewrite X in D.
 have Checked:=Need w older D.
 have Al:=CSRPortEventRequests.CSRPortEventRequests.derive _ _ Raw _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 have Relations:RFJointFaultBlock.consistent (lane_store v) (lane_store uv).
 { have Active:=Live. rewrite U in Active.
   have [_ [_ [_ [_ [LD [ST [_ [_ [_ [_ [LP SP]]]]]]]]]]]:=proj1 Checked (negbT Active).
   exact (conj LD (conj ST (conj LP SP))). }
 case Dst:(rd u (RFJointDestinationISA.format u)==0) in Front |- *.
 - have Zero:=eqP Dst.
   have Rest:(writer u=None \/ is_zero (Store.acc 75730%num u)=true) -> RFJointAlternate.handled x older.
   { case B:(RFJointFaultBlock.blocks u x).
     2:{ move=> Condition.
         have Gate:CSRPortEventRequests.CSRPortEventRequests.checked x u (CSRPortEventTrace.CSRPortEventTrace.origin older)
           by rewrite X U.
         exact (resolve choices inputs result start xs states u w x older rest Run Init Along Full Log Live Gate EX B Condition (Front B Condition)). }
     move=> _. left. rewrite X U in B. rewrite U in Live. rewrite X in EX |- *.
     unfold RFJointFaultBlock.blocks in B.
     move/orP:B=>[/andP[/eqP Unit Mem]|/andP[/eqP Unit Trap]].
     - exact (RFJointFaultBlock.dropped (RFStorage.snapshot v) _ older Relations EX Unit Mem).
     - exact (RFJointTrapDrop.control v wv uv older Al EX Live Trap Unit). }
   case Found:(writer u)=>[row|];last exact (Rest (or_introl Found)).
   case E:(is_zero (Store.acc 75730%num u)).
   + exact (Rest (or_intror E)).
   + left. apply (RFJointZeroFetch.inferred _ _ _ _ _ _ _ _ _ Init Log Live Zero).
     * by rewrite Found.
     * exact E.
 - have NZ:rd u (RFJointDestinationISA.format u)<>0:=elimF eqP Dst.
   unfold RFJointRecognized.fronts. rewrite Dst.
   rewrite U in Live NZ Front. rewrite X in EX Front.
   split.
   + rewrite X. case Ref:(CSRPortData.CSRPortData.active (lane_store uv) 19315%num).
     * exact (RFJointFaultBlock.allowed (RFStorage.snapshot v) _ Relations Ref Front).
     * exact (RFJointTrapFree.permitted v wv uv Al EX Ref).
   move=> issue f pkt n src [Issued [Push [Pos _]]].
   have [_ NotNop]:=RFJointWBResult.required (RFStorage.snapshot uv) NZ.
   have Pass:=RFJointEventEnable.granted (RFStorage.snapshot uv) _ _ Live EX NotNop Checked.
   rewrite /CSRPortEventTrace.CSRPortEventTrace.origin Issued
     (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push in Pass.
   have [q [s2 [j [mid [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have [r [prev2 [k [ev [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
   have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
     (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
   subst pkt. exact (CSRPortEventClear.CSRPortEventClear.clear snap true Pass).
Qed.
End Coverage.
Print Assumptions reduce.
End RFJointFrontExpanded.
