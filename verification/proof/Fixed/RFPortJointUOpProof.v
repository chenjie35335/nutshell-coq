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
From NutFixed Require Import RFPortJointRecognized RFPortJointUOpKind RFPortJointUOpTags RFPortJointUOpSlot
 RFPortJointUOpOwner RFPortJointBus RFPortJointLiteral RFPortJointFormat RFPortJointI RFPortLink RFPortJointWBResult
 RFPortJointOperands RFPortJointImmediateOps RFPortJointGranted RFPortJointGrant RFPortJointLoadGrant CSRPortLoggedPacket
 RFPortJointPCTransport PCPortReference CSRPortThreeView EventPortSignals
 CSRPortPCResolved CSRPortPCResolvedViews.
Module RFJointUOpProof.
Import RFJointUOpKind.
Definition typ (b:bool):=if b then RFUpper.AUIPC else RFUpper.LUI.
Lemma cases out:List.In out outputs ->
 RFUpper.output (typ (pc out))=out /\ RFJointUOpTags.fu out=0 /\ RFJointUOpTags.op out=64.
Proof. unfold outputs. move=> [<-|[<-|[]]];repeat split. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem actual choices inputs start xs states u w x older lane row :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x ->
 RFJointRecognized.fronts u x older ->
 List.In lane lanes -> index lane=RFJointTicket.rd u (RFJointDestinationISA.format u) ->
 RFJointSignatureOne.writer u=Some row -> selected lane u=Some (row_data row) ->
 wrote (index lane) w=true -> row_data row \in outputs ->
 CSRPortPCResolved.CSRPortPCResolved.ordered (w::x::older) ->
 RFJointImmediateOps.rules lane u w (x::older).
Proof.
 move=> Init Log Valid Fire Own Front In Id Writer Sel Hit RR Seq.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
   by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [FU [ALU MDU]]:=RFJointUOpSlot.decoded choices inputs start xs states u w x older row Init Log Valid Fire NZ Writer RR (proj2 Front).
 have [Lit [Right [issue [Issued [K A]]]]]:=RFJointUOpOwner.decoded choices inputs start xs states u w x older row Init Log Valid NZ Writer RR (proj2 Front).
 have [Out [Unit Fn]]:=cases _ (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ RR).
 rewrite Unit in FU. rewrite Fn in ALU.
 have Output:selected lane u=Some (RFUpper.output (typ (pc (row_data row)))) by rewrite Out.
 have [ii [f0 [pkt [n0 [src0 [Orig Eq]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Valid NZ.
 have Size:size (Store.acc 19145%num u)=32 by rewrite Eq size_low.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [pp [sp [ip [u1 [_ [_ [stp [te1 [Snap Eq1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Ref:=RFJointLiteral.actual Snap RFJointFormat.Upper 52564%num ltac:(by rewrite Eq1) ltac:(by rewrite Eq1).
 rewrite Eq1 in Ref.
 have Data:=Logic.eq_trans (Logic.eq_sym Right) (Logic.eq_sym Ref).
 do 8 left. right. apply (RFUpper.commit _ _ _ _ (typ (pc (row_data row))) x Output Hit Own FU ALU). left.
 case E:(pc (row_data row)) in K |- *.
 - have Present:Store.acc 8408%num x<>zeros 64.
   { rewrite X. have Live:=Valid. rewrite U in Live NZ.
     have [Nonzero NotNop]:=RFJointWBResult.required (RFStorage.snapshot uv) NZ.
     have [Commit _]:=CSRPortThreeView.CSRPortThreeView.committed v wv uv Live NotNop.
     move=> Zero. apply Nonzero. rewrite Commit.
     have Wire:=path_value (RFStorage.snapshot v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
     unfold lane_store in Zero |- *. rewrite Wire Zero. reflexivity. }
   have [_ Compare]:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Seq.
   have [other [f [pk [n [src [[Pulse _] [WB [_ [_ Bus]]]]]]]]]:=
      RFJointPCTransport.transport _ _ _ _ _ _ _ _ _ Init Log Valid Present.
   rewrite Issued in Pulse. have Same:=Some_inj Pulse. subst other.
   have EqA:=RFJointI.alias Snap. rewrite Eq1 RFJointOperands.T.fit_uint_low in EqA.
   have Alias:=path_value Snap _ _ _ _ PCPortReference.PCPortReference.arch_chain. rewrite Eq1 in Alias.
   split.
   + change (Store.acc 76117%num x=low 64 (Store.acc 11602%num u)).
     rewrite (Bus K) Alias -Compare WB RFJointOperands.T.fit_uint_low. by rewrite (low_low _ (leqnn 64)).
   + exact (Logic.eq_trans Data EqA).
 - have Hazard:=RFJointGranted.actual choices _ start xs states u w x older false Init Log Valid.
   have [stalls [tail [Cut Empty]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Issued.
   have Need:RFJointBus.access 0 false w [::] x older.
   { exists stalls,issue,tail. split;first exact Cut. split;first exact Issued. split;first exact K. split.
     - change (to_nat (Store.acc 8499%num issue)=0). by rewrite A.
     - exact (conj (RFJointLoadGrant.running _ _ Hit) (RFJointGrant.issued _ _ _ Hazard _ _ _ Cut Empty Issued)). }
   exact (conj (RFJointBus.bus choices _ start xs states u w [::] x older false false 0 Init Log Need) Data).
Qed.
Print Assumptions actual.
End RFJointUOpProof.
