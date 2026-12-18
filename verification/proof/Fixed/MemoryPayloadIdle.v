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
From NutFixed Require Import MemoryPayloadAccept LSUResponseStateTypes.
Module MemoryPayloadIdle.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane ForwardNodes.CSRRead.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Lemma network:
 [&& hit 80646%num (bin (Bcomp Beq) (atv 80458%num) (num 2 (zeros 2))),
 hit 80645%num (bin Band (atv 80174%num) (atv 80646%num)),
 hit 80644%num (bin (Bcomp Beq) (atv 80187%num) blank),
 hit 80643%num (bin Band (atv 80645%num) (atv 80644%num)),
 hit 80642%num (bin (Bcomp Beq) (atv 80186%num) blank),
 hit 80470%num (bin Band (atv 80643%num) (atv 80642%num)) &
 CheckerWiring.chain S.table S.base CheckerWiring.regs 1 80196%num 80470%num [::18216]].
Proof. vm_compute;reflexivity. Qed.
Lemma valid:check_wire S.table S.base 80174%num 1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma pair a b c:hit a (bin Band (atv b) (atv c)) ->
 TE.vtyp b te=Fuint 1 ->TE.vtyp c te=Fuint 1 ->
 TE.vtyp a te=Fuint 1 /\ Store.acc a s=[::lsb (Store.acc b s) && lsb (Store.acc c s)].
Proof.
 move=> H TB TC. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr bin ForwardNodes.CSRRead.ref] in T,V.
 rewrite TB TC in T V. split;first exact T.
 change (Store.acc a s=C.fit (Fuint 1) (andB (zext 0 (Store.acc b s)) (zext 0 (Store.acc c s)))) in V.
 by rewrite V !zext0 MemoryPayloadAccept.active.
Qed.
Theorem request a b:Store.acc 80458%num s=[::a;b] ->
 Store.acc 80196%num s=[::true] -> a=false /\ b=false.
Proof.
 move=> State Request.
 have /andP[A /andP[B /andP[D /andP[E /andP[G /andP[H I]]]]]]:=network.
 have [T46 V46]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V46.
 cbn [LoFirrtl.type_of_fexpr bin ForwardNodes.CSRRead.ref] in T46,V46.
 change (TE.vtyp 80646%num te=Fuint 1) in T46.
 have TS:=LSUResponseStateTypes.LSUResponseStateTypes.typed snap 80458%num (Fuint 2)
   ltac:(unfold LSUResponseStateTypes.LSUResponseStateTypes.targets;cbn [List.In];tauto).
 rewrite TS State in V46.
 have [T45 V45]:=pair _ _ _ B (wire snap _ _ valid) T46.
 have [T44 _]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 have [T43 V43]:=pair _ _ _ E T45 T44.
 have [T42 _]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 have [T70 V70]:=pair _ _ _ H T43 T42.
 rewrite (CheckerWiring.path_value snap _ _ _ _ I) V70 V43 V45 MemoryPayloadAccept.unit in Request.
 change ([::((lsb (Store.acc 80174%num s) && lsb (Store.acc 80646%num s)) &&
   lsb (Store.acc 80644%num s)) && lsb (Store.acc 80642%num s)]=[::true]) in Request.
 injection Request as Hit.
 have /andP[/andP[/andP[_ Need] _] _]:=Hit.
 rewrite V46 in Need.
 destruct a,b;[discriminate Need|discriminate Need|discriminate Need|by split].
Qed.
End Runtime.
Print Assumptions request.
End MemoryPayloadIdle.
