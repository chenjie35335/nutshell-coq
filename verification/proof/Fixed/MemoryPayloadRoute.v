From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import TLBAddressQueueMemory TLBAddressQueuePorts TLBPairedQueue TLBWalkLink
 CheckerRows RFPortObservation RFPortStorage RFPortJointWindow RFPortJointZeroPath ForwardNodes TLBAddressQueue.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import CheckerWiring.
From NutFixed Require Import MemoryPayloadBus.
From NutFixed Require Import MemoryPayloadAccept.
Module MemoryPayloadRoute.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MemoryPayloadBus.
Definition base0:=zeros 28++[::true;true].
Definition base1:=zeros 30++[::true].
Definition slice i v:=@Eprim_unop VarOrder.T (Uextr 31 i) (ref v).
Lemma nodes:
 [&& hit 3532%num (bin Bxor (ref 56%num) (num 30 base0)),
 hit 3530%num (bin Bxor (ref 56%num) (num 31 base1)),
 hit 3531%num (slice 28 3532%num),
 hit 3529%num (slice 30 3530%num) &
 check_wire S.table S.base 56%num 32].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp S.table S.base LoFormalCircuit.LoFormalCircuit.eval_module.
Definition different w a b:=C.fit (Fuint 32) (LoFirrtl.ebinop_op Bxor (Fuint 32) (Fuint w) a b).
Definition eqz w x:=C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint w) (Fuint 1) x [::false]).
Definition region a:=C.fit (Fuint 1) (LoFirrtl.ebinop_op Bor (Fuint 1) (Fuint 1)
 (eqz 4 (extract 31 28 (different 30 a base0))) (eqz 2 (extract 31 30 (different 31 a base1)))).
Definition channel b s:=match b with
 |Route=>region (Store.acc 56%num s)
 |First=>C.fit (Fuint 64) (Store.acc 273%num s)
 |Second=>C.fit (Fuint 64) (Store.acc 36%num s) end.
Fixpoint sample_before b xs:=match xs with
 |[::]=>zeros (width b)
 |s::past=>if MemoryPayloadAccept.on b s then channel b s else sample_before b past end.
Definition replay xs:=
 if is_zero (sample_before Route xs) then sample_before Second xs else sample_before First xs.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma request:Store.acc 3437%num s=region (Store.acc 56%num s).
Proof.
 have /andP[A /andP[B /andP[D /andP[E T]]]]:=nodes.
 have /andP[G /andP[H /andP[I _]]]:=MemoryPayloadBus.control.
 have [TA VA]:=read snap _ _ A Logic.eq_refl.
 have [TB VB]:=read snap _ _ B Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary value_ref value_literal in VA.
 rewrite /bin /ref LoExpressionFacts.value_binary value_ref value_literal in VB.
 cbn [bin ref num LoFirrtl.type_of_fexpr] in TA,TB,VA,VB.
 rewrite (wire snap _ _ T) in TA TB VA VB.
 change (Store.acc 3532%num s=different 30 (Store.acc 56%num s) base0) in VA.
 change (Store.acc 3530%num s=different 31 (Store.acc 56%num s) base1) in VB.
 have [TD VD]:=read snap _ _ D Logic.eq_refl.
 have [TE VE]:=read snap _ _ E Logic.eq_refl.
 change (TE.vtyp 3531%num te=Fuint 4) in TD.
 change (TE.vtyp 3529%num te=Fuint 2) in TE.
 change (Store.acc 3531%num s=C.fit (Fuint 4) (extract 31 28 (Store.acc 3532%num s))) in VD.
 change (Store.acc 3529%num s=C.fit (Fuint 2) (extract 31 30 (Store.acc 3530%num s))) in VE.
 have [TH VH]:=read snap _ _ H Logic.eq_refl.
 have [TI VI]:=read snap _ _ I Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary value_ref value_literal in VH.
 rewrite /bin /ref LoExpressionFacts.value_binary value_ref value_literal in VI.
 cbn [bin ref blank num LoFirrtl.type_of_fexpr] in TH,TI,VH,VI.
 rewrite TD in VH. rewrite TE in VI.
 change (TE.vtyp 3528%num te=Fuint 1) in TH.
 change (TE.vtyp 3527%num te=Fuint 1) in TI.
 have [_ Out]:=read snap _ _ G Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in Out.
 cbn [LoFirrtl.type_of_fexpr] in Out. rewrite TH TI in Out.
 rewrite Out VH VI VD VE VA VB (fit_at_width _ _ (size_extract 31 28 _))
   (fit_at_width _ _ (size_extract 31 30 _)). reflexivity.
Qed.
Lemma pin b:C.fit (Fuint (width b)) (sample b s)=channel b s.
Proof. destruct b;try reflexivity. cbn [sample width channel]. by rewrite request /region fit_idempotent. Qed.
End Runtime.
Theorem recorded choices start xs states past:
 RFObservation.logged choices start xs states past ->returned past=replay past.
Proof.
 move=> Log. have All:forall b,latest b past=sample_before b past.
 { move=> b. induction Log as [|p prev tail i final st Before IH Eval Root];first reflexivity.
   have [v _]:=ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Eval.
   rewrite (ActualFlatEdgeView.view_root v) in Root. have Eq:=Some_inj Root. subst st.
   have Snap:=RFStorage.snapshot v.
   cbn [latest sample_before]. by rewrite (MemoryPayloadAccept.gate_value Snap b) (pin Snap b) IH. }
 by rewrite /returned /replay !All.
Qed.
Theorem received choices init initial xs states r past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs states (r::past) ->
 Store.acc 3605%num r=replay past.
Proof.
 move=> Init Log.
 have [p [st [i [v [Earlier _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 exact (Logic.eq_trans (MemoryPayloadBus.consumed choices _ initial Init _ _ _ _ Log)
   (recorded _ _ _ _ _ Earlier)).
Qed.
Print Assumptions received.
End MemoryPayloadRoute.
