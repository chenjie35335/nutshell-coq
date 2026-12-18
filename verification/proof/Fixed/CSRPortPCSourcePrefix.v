From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import FixedCSRCommon RFPortJointRegisterLinkTypes RFPortJointJumpTags RFPortJointJumpKind.
From NutFixed Require Import RFPortJointJumpLink.
From NutFixed Require Import CSRPortPCRemap.
Module CSRPortPCPlainOp.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins FixedCSRCommon.FixedCSRCommon RFJointJumpLink.
Import CSRPortPCRemap.CSRPortPCRemap.
Lemma fixed n a b c:n \in ops ->form n=[::false;true;false] -> target n a b c=n.
Proof.
 move=> In Plain.
 have H:((n==88)||(n==90))=false.
 { unfold form in Plain. by injection Plain. }
 have [A B]:=proj1 (Bool.orb_false_iff _ _) H. by rewrite /target A B.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary V.check_value_target V.run_value_flow.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem routed n:n \in ops ->
 TE.vtyp 85420%num te=Fuint 7 ->
 Store.acc 85420%num s=from_nat 7 n ->
 seen (from_nat 7 n)=form n /\ exists k,seen (from_nat 7 k)=form n /\ Store.acc 85458%num s=from_nat 7 k /\ (form n=[::false;true;false] -> k=n).
Proof.
 move=> Good Ty Actual.
 have Ta:=RFJointRegisterLinkTypes.typed snap 85474%num (Fuint 1) ltac:(by left).
 have [Ya [worda [_ Ea]]]:=S.nodes snap _ _ (find_member _ m85474).
 have Wa:size (Store.acc 85474%num s)= 1 by rewrite Ea -Ya Ta T.fit_uint_low size_low.
 have [a Aa]:=bit _ Wa.
 have Tb:=RFJointRegisterLinkTypes.typed snap 85468%num (Fuint 1) ltac:(by right;left).
 have [Yb [wordb [_ Eb]]]:=S.nodes snap _ _ (find_member _ m85468).
 have Wb:size (Store.acc 85468%num s)= 1 by rewrite Eb -Yb Tb T.fit_uint_low size_low.
 have [b Ab]:=bit _ Wb.
 have Tc:=RFJointRegisterLinkTypes.typed snap 85464%num (Fuint 1) ltac:(by right;right;left).
 have [Yc [wordc [_ Ec]]]:=S.nodes snap _ _ (find_member _ m85464).
 have Wc:size (Store.acc 85464%num s)= 1 by rewrite Ec -Yc Tc T.fit_uint_low size_low.
 have [c Ac]:=bit _ Wc.
 have Facts:V.frontier_facts te s (seed n a b c).
 { constructor;first exact (conj Ty Actual). constructor;first exact (conj Ta Aa).
   constructor;first exact (conj Tb Ab). constructor;first exact (conj Tc Ac). constructor. }
 have Eq:=equations snap _ checked.
 have /andP [/andP [H /eqP Bit] /eqP Raw]:=allP (CSRPortPCRemap.CSRPortPCRemap.values a b c) n Good.
 split;first exact Raw.
 exists (target n a b c). split;first exact Bit.
 split;last exact (fixed n a b c Good).
 exact (V.checked_value_target_sound (seed n a b c) RFJointJumpLink.nodes 85458%num
   (from_nat 7 (target n a b c)) choices phase [::] te s Facts Eq H).
Qed.
End Run.
End CSRPortPCPlainOp.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
Import NutFixed.FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutFixed Require Import EventPortSignals EventPortDelay.
From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import CSRPortDecoderOverride CSRPortDecoderFault RFPortLoadHistoryPattern RFPortLoadReference.
From NutFixed Require Import RFPortJointJumpTags RFPortJointJumpKind RFPortJointJumpLink RFPortJointLoadFUClear.
Import NutFixed.CSRPortPCRemap.
Module CSRPortPCTagOverride.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderOverride.CSRPortDecoderOverride.
Import CSRPortPCRemap.CSRPortPCRemap.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma ordinary_unit p :
 Store.acc (ubase p) s=zeros 3 ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear p s ->
 decoded FunctionalUnit p s=zeros 3.
Proof.
 move=> Raw Clean.
 have [Ord _]:=RFJointLoadFUClear.normal snap p Clean.
 change (is_zero (Store.acc (uctl p) s)=true) in Ord.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 unfold ref in E1.
 rewrite value_mux !value_ref value_literal in E1.
 cbn [L.type_of_fexpr ref zero] in E1.
 rewrite TU in E1.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 by rewrite (unit_value snap) E1 Ord Raw.
Qed.
Theorem controls p k :
 p=true -> k \in ops ->
 Store.acc (fbase p) s=from_nat 7 k ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear p s ->
 exists n,seen (from_nat 7 n)=form k /\ (form k=[::false;true;false] -> n=k) /\ decoded Op p s=from_nat 7 n.
Proof.
 move=> Port Good F Clear.
 have [_ OrdF]:=CSRPortDecoderFault.CSRPortDecoderFault.normal snap p Clear.
 change (is_zero (Store.acc (fctl p) s)=true) in OrdF.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E2. unfold ref in E4.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T2,E2,E4.
 rewrite TF in T2,E2. rewrite TA T2 in E4.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 rewrite OrdF F in E2.
 have A:=fit_at_width 7 (from_nat 7 k) (size_from_nat _ _).
 change (Store.acc (tmp p) s=C.fit (Fuint 7) (zext 0 (from_nat 7 k))) in E2.
 rewrite zext0 A in E2.
 subst p.
 have [Plain [n [Bit [Link Stay]]]]:=CSRPortPCPlainOp.routed snap k Good T2 E2.
 change (Store.acc (alt true) s=from_nat 7 n) in Link.
 have Dn:=fit_at_width 7 _ (size_from_nat 7 n).
 rewrite (function_value snap) E4 Link E2.
 case:(is_zero (Store.acc (alu true) s)).
 - exists k. split;first exact Plain. split;first by [].
   change (C.fit (Fuint 7) (C.fit (Fuint 7) (zext 0 (from_nat 7 k)))=from_nat 7 k). by rewrite zext0 !A.
 exists n. split;first exact Bit. split;first exact Stay.
 change (C.fit (Fuint 7) (C.fit (Fuint 7) (zext 0 (from_nat 7 n)))=from_nat 7 n). by rewrite zext0 !Dn.
Qed.
End Runtime.
End CSRPortPCTagOverride.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoInputKeys NutProof.LoEvalInputs NutProof.LoExpressionFacts NutProof.LoRunPrefixSamples NutProof.LoRootInstances NutProof.LoRFRegisterFacts NutProof.LoRFInitializationFacts NutProof.TLBRegisterProjection NutProof.X0ConnectionEquations NutProof.ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
Import NutFixed.CSRPortQueueRead NutFixed.CSRPortQueuePush NutFixed.CSRPortOpcode NutFixed.CSRPortDecoderPaths NutFixed.CSRPortDecoderTable NutFixed.DUTAdd64Cone.

From NutFixed Require Import RFPortJointKindInverse CSRPortPriority CSRPortDecoderOverride.
From NutFixed Require Import RFPortJointField.
From NutFixed Require Import RFPortJointWBEvaluate CSRPortDecoderFault.
From NutFixed Require Import CSRPortPCIndirectHit.
From NutFixed Require Import CSRPortPCPattern CSRPortPCShortKind CSRPortPCCompactReg RFPortJointWBPriority.
Module CSRPortPCTagTable.
Import CSRPortPriority.CSRPortPriority RFJointKindInverse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
Import CSRPortPCShortKind.CSRPortPCShortKind CSRPortPCCompactReg.CSRPortPCCompactReg.
Definition test:=zext 32 (CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.test_bits).
Definition literal_i:=zext 32 (CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.value_bits).
Import CSRPortPCPattern.CSRPortPCPattern.
Definition query f:=zext 32 (padded (test_bits f)).
Definition literal_f f:=zext 32 (padded (value_bits f)).
Definition tag (f:op):=match f with
 |BEQ|BEQZ=>16|BNE|BNEZ=>17|BLT=>20|BGE=>21|BLTU=>22|BGEU=>23|JAL|CJ=>88 end.
Definition index_of (f:op):=match f with
 |BEQ|BEQZ=>0|BNE|BNEZ=>1|BLT=>2|BGE=>3|BLTU=>4|BGEU=>5|_=>0 end.
Lemma lookup f:RFJointWBEvaluate.evaluate (query f) (literal_f f) aFunctionend aFunction=Some (from_nat 7 (tag f)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma other:RFJointWBEvaluate.evaluate test literal_i aFunctionend aFunction=Some (from_nat 7 90).
Proof. vm_compute;reflexivity. Qed.
Lemma indirect b:
 RFJointWBPriority.evaluate (selector (formed b)) 11 7 (zeros 5) (opcode (formed b))
    aFunctionend aFunction=Some (from_nat 7 90).
Proof. destruct b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp aFunction aFunctionend.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma standard f:
 CSRPortPCPattern.CSRPortPCPattern.matches f (Store.acc 83858%num s) ->
 Store.acc 86120%num s=from_nat 7 (tag f).
Proof.
 move=> H. have Size:size (query f)=64 by destruct f;reflexivity.
 refine (RFJointWBEvaluate.priority (query f) Size choices phase s te 83858%num aFunctionend
   (wire snap _ _ (wires true)) aFunction _ _ _ H (lookup f)).
 move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true Function _ M)).
Qed.
Lemma full:
 CSRPortPCIndirectHit.CSRPortPCIndirectHit.matches (Store.acc 83858%num s) ->
 Store.acc 86120%num s=from_nat 7 90.
Proof.
 move=> H. have Size:size test=64 by reflexivity.
 refine (RFJointWBEvaluate.priority test Size choices phase s te 83858%num aFunctionend
   (wire snap _ _ (wires true)) aFunction _ _ _ H other).
 move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true Function _ M)).
Qed.
Lemma small b:
 CSRPortPCShortKind.CSRPortPCShortKind.matches (formed b) (Store.acc 83858%num s) ->
 extract 11 7 (Store.acc 83858%num s)<>zeros 5 ->
 Store.acc 86120%num s=from_nat 7 90.
Proof.
 move=> H NZ. have Size:size (selector (formed b))=64 by destruct b;reflexivity.
 refine (RFJointWBPriority.priority (selector (formed b)) 11 7 (zeros 5) Size choices phase s te 83858%num aFunctionend
   (wire snap _ _ (wires true)) Logic.eq_refl NZ aFunction _ _ _ H (indirect b)).
 move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true Function _ M)).
Qed.
End Run.
Lemma lookup_fu f:RFJointWBEvaluate.evaluate (query f) (literal_f f) aFUend aFU=Some (zeros 3).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma other_fu:RFJointWBEvaluate.evaluate test literal_i aFUend aFU=Some (zeros 3).
Proof. vm_compute;reflexivity. Qed.
Lemma indirect_fu b:
 RFJointWBPriority.evaluate (selector (formed b)) 11 7 (zeros 5) (opcode (formed b))
    aFUend aFU=Some (zeros 3).
Proof. destruct b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp aFU aFUend.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma standard_fu f:
 CSRPortPCPattern.CSRPortPCPattern.matches f (Store.acc 83858%num s) ->
 Store.acc 86123%num s=zeros 3.
Proof.
 move=> H. have Size:size (query f)=64 by destruct f;reflexivity.
 refine (RFJointWBEvaluate.priority (query f) Size choices phase s te 83858%num aFUend
   (wire snap _ _ (wires true)) aFU _ _ _ H (lookup_fu f)).
 move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true FU _ M)).
Qed.
Lemma full_fu:
 CSRPortPCIndirectHit.CSRPortPCIndirectHit.matches (Store.acc 83858%num s) ->
 Store.acc 86123%num s=zeros 3.
Proof.
 move=> H. have Size:size test=64 by reflexivity.
 refine (RFJointWBEvaluate.priority test Size choices phase s te 83858%num aFUend
   (wire snap _ _ (wires true)) aFU _ _ _ H other_fu).
 move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true FU _ M)).
Qed.
Lemma small_fu b:
 CSRPortPCShortKind.CSRPortPCShortKind.matches (formed b) (Store.acc 83858%num s) ->
 extract 11 7 (Store.acc 83858%num s)<>zeros 5 ->
 Store.acc 86123%num s=zeros 3.
Proof.
 move=> H NZ. have Size:size (selector (formed b))=64 by destruct b;reflexivity.
 refine (RFJointWBPriority.priority (selector (formed b)) 11 7 (zeros 5) Size choices phase s te 83858%num aFUend
   (wire snap _ _ (wires true)) Logic.eq_refl NZ aFU _ _ _ H (indirect_fu b)).
 move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true FU _ M)).
Qed.
End Run.
End CSRPortPCTagTable.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoInputKeys NutProof.LoEvalInputs NutProof.LoExpressionFacts NutProof.LoRunPrefixSamples NutProof.LoRootInstances NutProof.LoRFRegisterFacts NutProof.LoRFInitializationFacts NutProof.TLBRegisterProjection NutProof.X0ConnectionEquations NutProof.ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortEventQueuePaths CSRPortEventTrace CSRPortData.
From NutFixed Require Import CSRPortEventPacket CSRPortEventIRQSlices CSRPortVectorBits CSRPortAsyncBits EventPortVector.
From NutFixed Require Import CSRPortEventPacked CSRPortEventClear CSRPortTrapPulse MemoryDataRequest EventPortCommit
 CSRPortPCPatternCodec CSRPortDecoderFault.
Module CSRPortPCSilent.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventTrace.CSRPortEventTrace CSRPortEventQueuePaths.CSRPortEventQueuePaths CSRPortData.CSRPortData
 CSRPortEventPacket.CSRPortEventPacket EventPortVector.EventPortVector.
Import CSRPortEventIRQSlices.CSRPortEventIRQSlices.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortEventPacked.CSRPortEventPacked.
Lemma off xs:foldr orb false xs=false -> forall b,List.In b xs -> b=false.
Proof.
 induction xs as [|j tail IH].
 - move=> _ a [].
 move=> E a Member. have [H Q]:=proj1 (Bool.orb_false_iff j (foldr orb false tail)) E.
 destruct Member as [<-|In];first exact H.
 exact (IH Q a In).
Qed.
Lemma unpack (w:bits):size w= 12 ->
 (forall l:CSRPortEventIRQSlices.CSRPortEventIRQSlices.lane,extract (index l) (index l) w=[::false]) -> w=zeros 12.
Proof.
 move=> W Q.
 destruct w as [|b0 w];first discriminate W.
 destruct w as [|b1 w];first discriminate W.
 destruct w as [|b2 w];first discriminate W.
 destruct w as [|b3 w];first discriminate W.
 destruct w as [|b4 w];first discriminate W.
 destruct w as [|b5 w];first discriminate W.
 destruct w as [|b6 w];first discriminate W.
 destruct w as [|b7 w];first discriminate W.
 destruct w as [|b8 w];first discriminate W.
 destruct w as [|b9 w];first discriminate W.
 destruct w as [|b10 w];first discriminate W.
 destruct w as [|b11 w];first discriminate W.
 destruct w as [|j w];last discriminate W.
 have F0:=Q L0. change ([::b0]=[::false]) in F0. injection F0 as Z0. subst b0.
 have F1:=Q L1. change ([::b1]=[::false]) in F1. injection F1 as Z1. subst b1.
 have F2:=Q L2. change ([::b2]=[::false]) in F2. injection F2 as Z2. subst b2.
 have F3:=Q L3. change ([::b3]=[::false]) in F3. injection F3 as Z3. subst b3.
 have F4:=Q L4. change ([::b4]=[::false]) in F4. injection F4 as Z4. subst b4.
 have F5:=Q L5. change ([::b5]=[::false]) in F5. injection F5 as Z5. subst b5.
 have F6:=Q L6. change ([::b6]=[::false]) in F6. injection F6 as Z6. subst b6.
 have F7:=Q L7. change ([::b7]=[::false]) in F7. injection F7 as Z7. subst b7.
 have F8:=Q L8. change ([::b8]=[::false]) in F8. injection F8 as Z8. subst b8.
 have F9:=Q L9. change ([::b9]=[::false]) in F9. injection F9 as Z9. subst b9.
 have F10:=Q L10. change ([::b10]=[::false]) in F10. injection F10 as Z10. subst b10.
 have F11:=Q L11. change ([::b11]=[::false]) in F11. injection F11 as Z11. subst b11.
 reflexivity.
Qed.
Lemma slice {choices phase states st te} (snap:S.snapshot choices phase states st te) p l:
 let s:=C.current_values st in
 value (flag l) (Some (s,p))=false ->
 extract (index l) (index l) (C.fit (Fuint 12) (Store.acc 76694%num s))=[::false].
Proof.
 move=> s H. rewrite /value /picked /data free position in H.
 have M:=slice_member l p. unfold line,CSRPortDecoderFault.CSRPortDecoderFault.ref in M.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ M) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (typed snap p) (path_value snap _ _ _ _ (route p)) in V.
 have Z:=CSRPortEventClear.CSRPortEventClear.off _ H.
 unfold s in Z |- *. rewrite V in Z.
 have W:size (extract (index l) (index l) (C.fit (Fuint 12) (Store.acc 76694%num (C.current_values st))))= 1
   by rewrite size_extract subnn.
 have F:=fit_at_width _ _ W.
 have Same:C.fit (Fuint 1) (C.fit (Fuint 1)
   (extract (index l) (index l) (C.fit (Fuint 12) (Store.acc 76694%num (C.current_values st)))))=[::false].
 { destruct l;exact Z. }
 by rewrite !F in Same.
Qed.
Section Steps.
Context {choices init start xs states past}
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs states past).
Context {phase sample final} (u:edge_view choices phase states sample final).
Local Notation x:=(lane_store u).
Local Notation d:=(origin past).
Lemma irq: foldr orb false (Store.acc 78542%num x)=false ->
 forall l:CSRPortEventIRQSlices.CSRPortEventIRQSlices.lane,value (flag l) d=false.
Proof.
 move=> Q.
 unfold lane_store in Q. rewrite (CSRPortAsyncBits.CSRPortAsyncBits.pack78542 (ActualEdgeSnapshot.snap u)) in Q.
 have E76011:active x 76011%num=value Flag11 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76011.
 have F0:value (flag L0) d=false.
 { change (value Flag11 d=false). rewrite -E76011. apply (off _ Q). by left. }
 have E76010:active x 76010%num=value Flag10 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76010.
 have F1:value (flag L1) d=false.
 { change (value Flag10 d=false). rewrite -E76010. apply (off _ Q). do 1 right;by left. }
 have E76009:active x 76009%num=value Flag9 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76009.
 have F2:value (flag L2) d=false.
 { change (value Flag9 d=false). rewrite -E76009. apply (off _ Q). do 2 right;by left. }
 have E76008:active x 76008%num=value Flag8 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76008.
 have F3:value (flag L3) d=false.
 { change (value Flag8 d=false). rewrite -E76008. apply (off _ Q). do 3 right;by left. }
 have E76007:active x 76007%num=value Flag7 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76007.
 have F4:value (flag L4) d=false.
 { change (value Flag7 d=false). rewrite -E76007. apply (off _ Q). do 4 right;by left. }
 have E76006:active x 76006%num=value Flag6 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76006.
 have F5:value (flag L5) d=false.
 { change (value Flag6 d=false). rewrite -E76006. apply (off _ Q). do 5 right;by left. }
 have E76005:active x 76005%num=value Flag5 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76005.
 have F6:value (flag L6) d=false.
 { change (value Flag5 d=false). rewrite -E76005. apply (off _ Q). do 6 right;by left. }
 have E76004:active x 76004%num=value Flag4 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76004.
 have F7:value (flag L7) d=false.
 { change (value Flag4 d=false). rewrite -E76004. apply (off _ Q). do 7 right;by left. }
 have E76003:active x 76003%num=value Flag3 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76003.
 have F8:value (flag L8) d=false.
 { change (value Flag3 d=false). rewrite -E76003. apply (off _ Q). do 8 right;by left. }
 have E76002:active x 76002%num=value Flag2 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76002.
 have F9:value (flag L9) d=false.
 { change (value Flag2 d=false). rewrite -E76002. apply (off _ Q). do 9 right;by left. }
 have E76001:active x 76001%num=value Flag1 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76001.
 have F10:value (flag L10) d=false.
 { change (value Flag1 d=false). rewrite -E76001. apply (off _ Q). do 10 right;by left. }
 have E76000:active x 76000%num=value Flag0 d:=
   CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76000.
 have F11:value (flag L11) d=false.
 { change (value Flag0 d=false). rewrite -E76000. apply (off _ Q). do 11 right;by left. }
 move=> l. destruct l;[exact F0|exact F1|exact F2|exact F3|exact F4|exact F5|exact F6|exact F7|exact F8|exact F9|exact F10|exact F11].
Qed.
Lemma quiet:Store.acc 75994%num x=[::true] -> is_zero (Store.acc 77895%num x)=true ->
 CSRPortEventClear.CSRPortEventClear.pass d.
Proof.
 move=> En No. have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.pulse (ActualEdgeSnapshot.snap u).
 change (active x 77895%num=((foldr orb false (Store.acc 78466%num x) ||
    foldr orb false (Store.acc 78542%num x)) && active x 75994%num)) in Pulse.
 rewrite /active No En in Pulse.
 have Both:foldr orb false (Store.acc 78466%num x) || foldr orb false (Store.acc 78542%num x)=false.
 { rewrite -[LHS]andbT. exact (Logic.eq_sym Pulse). }
 have [S0 A0]:=proj1 (Bool.orb_false_iff _ _) Both.
 rewrite (@synchronous _ _ _ _ _ _ Init Log _ _ _ u) in S0.
 have Access:value Flag26 d=false.
 { apply (off _ S0). right;by left. }
 have Page:value Flag15 d=false.
 { apply (off _ S0). do 12 right;by left. }
 have Async:=irq A0.
 case Eq:(origin past)=>[[pkt p]|];last exact I.
 have [ph [st [te [ends [Snap Same]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Eq.
 rewrite Eq in Access Page Async.
 subst pkt. split;last exact (conj Access Page).
 apply unpack;first by rewrite fit_uint_low size_low.
 move=> l. exact (slice Snap p l (Async l)).
Qed.
Theorem clean:Store.acc 75994%num x=[::true] ->is_zero (Store.acc 77895%num x)=true ->
 CSRPortPCPatternCodec.CSRPortPCPatternCodec.clean past.
Proof.
 move=> En No issue f pkt Issued Push Index.
 have Pass:=quiet En No. rewrite /origin Issued (positioned _ _ Index) Push in Pass.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Log.
 subst pkt. exact (CSRPortEventClear.CSRPortEventClear.clear Snap true Pass).
Qed.
End Steps.
End CSRPortPCSilent.


From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct RFPortCSRHistory RFPortJointFormatRef CSRPortPCBitsControl CSRPortPCOffsetHistory CSRPortPCOffsetPair CSRPortPCOffsetWord CSRPortPCResident CSRPortHistoryExtras CSRPortPCObserved CSRPortPCPulse PCPortQueue.
From NutFixed Require Import CSRPortPCPattern CSRPortPCPatternGate CSRPortPCPatternKind CSRPortPCOperands CSRPortDecoderFault CSRPortPCCompactBits CSRPortPCCompactPath CSRPortQueueRead CSRPortQueuePush CSRPortPCOffsetControl.
From NutFixed Require Import CSRPortPCCompactReg CSRPortPCShortKind CSRPortPCSmallFormat CSRPortPCOverride CSRPortPCIndirectSlot CSRPortPCSubstitute CSRPortPCDestination.
From NutFixed Require Import CSRPortPCIndirectHit CSRPortPCIndirectKind.
From NutFixed Require Import CSRPortPCCompactReg CSRPortPCShortKind CSRPortPCIndirectSlot CSRPortPCSubstitute CSRPortPCResident CSRPortPCPattern CSRPortPCIndirectHit RFPortCSRHistory CSRPortIssueRegisters CSRPortPCSlot CSRPortPCWordValid CSRPortPCPatternKind CSRPortQueueRead CSRPortQueuePush CSRPortPCOffsetWord CSRPortHistoryExtras CSRPortIFUJumpGate.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations.

Import NutFixed.FixedNutCoreModel.
Import NutProof.ParameterizedRFTransitionCone NutProof.IndexedRegisterFrames NutProof.LoRFRegisterFacts NutProof.TLBRegisterProjection NutProof.X0ConnectionEquations.
Import NutFixed.UpdatedStatic.
Import NutFixed.CheckerRows NutFixed.CheckerWiring NutFixed.ForwardNodes NutFixed.DUTAdd64Cone.
Import NutProof.ValueFlowCertificates NutProof.LoExpressionFacts.
Import NutFixed.RFPortJointNoAGates.
Import NutFixed.RFPortJointClockPins NutFixed.RFPortJointPageTypes NutFixed.RFPortJointBits.
Import NutFixed.FixedCSRCommon NutFixed.RFPortJointRegisterLinkTypes NutFixed.RFPortJointJumpTags NutFixed.RFPortJointJumpKind.
Import NutFixed.RFPortJointJumpLink.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortAdd RFPortCompare DUTAdd64Actual.
Module CSRPortPCBranchPredicate.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFAdd ForwardNodes.
Definition predicate n left right:=nth false[::left==right;~~(left==right);(to_Z left <?to_Z right)%Z;~~(to_Z left <?to_Z right)%Z;(to_Zpos left <?to_Zpos right)%Z;~~(to_Zpos left <?to_Zpos right)%Z]n.
Lemma xor_zero_eq left right:size left=size right ->is_zero(xorB left right)=(left==right).
Proof.
 elim:left right=>[|bit left IH][|other right]Width;try discriminate Width;first reflexivity.
 have Tail:size left=size right by injection Width.
 rewrite xorB_cons is_zero_cons(IH right Tail). destruct bit,other;reflexivity.
Qed.
Definition function_code n:=nth 16 [::16;17;20;21;22;23] n.
Lemma fold_or_zero word : foldr orb false word= ~~is_zero word.
Proof.
 induction word as[|bit tail IH];first reflexivity.
 rewrite /= IH. destruct bit;reflexivity.
Qed.
Definition positions:=[::17516;17520;17521;17522;17523;17524;17525;17526;17527;17528;17529;17530;17531].
Definition nodes:seq C.stmt:=[::lo_module_0_stmt_17516;lo_module_0_stmt_17520;lo_module_0_stmt_17521;lo_module_0_stmt_17522;lo_module_0_stmt_17523;lo_module_0_stmt_17524;lo_module_0_stmt_17525;lo_module_0_stmt_17526;lo_module_0_stmt_17527;lo_module_0_stmt_17528;lo_module_0_stmt_17529;lo_module_0_stmt_17530;lo_module_0_stmt_17531].
Definition seed n (e s u:bool):=[::(76115%num,(Fuint 7,from_nat 7 (function_code n)));
  (81024%num,(Fuint 1,[::~~e]));(81018%num,(Fuint 1,[::s]));(81016%num,(Fuint 1,[::u]))].
Definition answer n e s u:=nth false [::e;~~e;s;~~s;u;~~u] n.
Lemma certificate n e s u:n<6 ->
 ValueFlowCertificates.ValueFlowCertificates.check_value_target 80788%num [::answer n e s u]
    (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (seed n e s u) nodes).
Proof.
 move=> B. destruct n as [|[|[|[|[|[|n]]]]]];try discriminate B;
 destruct e,s,u;vm_compute;reflexivity.
Qed.
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds InList).
Qed.
Theorem equations {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (view_types view)
 (C.current_values (view_state view))) nodes.
Proof.
 apply List.Forall_forall. move=> st InList.
 have Tag := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags InList.
 have Present := member st InList. destruct st; try discriminate Tag.
 apply view_nodes. apply snode_is_pending. exact Present.
Qed.
Lemma m81025:check_node dictionary lo_module_0_stmt_17460.
Proof. vm_compute;reflexivity. Qed.
Lemma m81024:check_node dictionary lo_module_0_stmt_17515.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dictionary TE.vtyp S.table.
Section Actual.
Context {choices phase previous inputs states}(view:edge_view choices phase previous inputs states).
Local Notation x:=(lane_store view).
Theorem actual n:n<6 ->
 Store.acc 76115%num x=from_nat 7 (function_code n) ->
 Store.acc 80788%num x=[::predicate n (Store.acc 76117%num x) (Store.acc 76116%num x)].
Proof.
 move=> Bound Function.
 have FuncType:=D.type7 view 76115%num ltac:(by left).
 have LeftType:=D.type64 view 76117%num ltac:(by left).
 have RightType:=D.type64 view 76116%num ltac:(right;by left).
 have LeftConnection:=ActualFlatEdgeView.view_connections view 76117%num(@Eref VarOrder.T 75913%num)
 ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have RightConnection:=ActualFlatEdgeView.view_connections view 76116%num(@Eref VarOrder.T 75911%num)
 ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have LeftSize:=add64_connection_width _ _ _ _ _ _ _ _ LeftConnection LeftType.
 have RightSize:=add64_connection_width _ _ _ _ _ _ _ _ RightConnection RightType.
 have Types:=DUTComparisonViewOutput.required_types view.
 have AdderType:TE.vtyp 81006%num (view_types view)=Fuint 65.
 { unfold DUTAdd64SelectionTypes.add64_required_types in Types.
   do 10(apply proj2 in Types). exact(proj1 Types). }
 have Bit:extract 6 6 (from_nat 7 (function_code n))=[::false].
 { destruct n as [|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 have [Unsigned Signed]:=DUTComparisonCore.comparison_core choices phase [::] (view_types view) x
  (Store.acc 76117%num x) (Store.acc 76116%num x) (from_nat 7 (function_code n))
  (DUTComparisonViewOutput.driver_equations view) (DUTComparisonNodeEvaluation.core_equations view)
  FuncType LeftType RightType AdderType Function Bit Logic.eq_refl Logic.eq_refl LeftSize RightSize.
 have [TS TU]:=DUTComparisonViewOutput.comparison_types view.
 have Snap:=ActualEdgeSnapshot.snap view.
 have [_ Vx]:=node_legacy _ _ _ _ _ _ _ (S.nodes Snap _ _ (find_member _ m81025)) Logic.eq_refl.
 rewrite value_binary !value_ref in Vx. cbn [LoFirrtl.type_of_fexpr] in Vx.
 rewrite LeftType RightType in Vx.
 have [Ti Vi]:=node_legacy _ _ _ _ _ _ _ (S.nodes Snap _ _ (find_member _ m81024)) Logic.eq_refl.
 change (TE.vtyp 81024%num (view_types view)=Fuint 1) in Ti.
 have Equal:size (Store.acc 76117%num x)=size (Store.acc 76116%num x) by rewrite LeftSize RightSize.
 have XW:size (xorB (Store.acc 76117%num x) (Store.acc 76116%num x))=64 by rewrite size_xorB LeftSize RightSize maxnn.
 change (Store.acc 81025%num x=C.fit (Fuint 64)
   (xorB (zext 0 (Store.acc 76117%num x)) (zext 0 (Store.acc 76116%num x)))) in Vx.
 rewrite !zext0 (fit_at_width 64 _ XW) in Vx.
 change (Store.acc 81024%num x=C.fit (Fuint 1) [::foldr orb false (Store.acc 81025%num x)]) in Vi.
 rewrite fold_or_zero Vx (xor_zero_eq _ _ Equal) in Vi.
 pose left:=Store.acc 76117%num x. pose right:=Store.acc 76116%num x.
 have Facts:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types view) x
   (seed n (left==right) (to_Z left <?to_Z right)%Z (to_Zpos left <?to_Zpos right)%Z).
 { constructor;first exact (conj FuncType Function).
   constructor;first exact (conj Ti Vi).
   constructor;first exact (conj TS Signed).
   constructor;first exact (conj TU Unsigned). constructor. }
 exact (ValueFlowCertificates.ValueFlowCertificates.checked_value_target_sound
   _ _ _ _ choices phase [::] (view_types view) x Facts (equations view)
   (certificate n _ _ _ Bound)).
Qed.
End Actual.
End CSRPortPCBranchPredicate.

From NutFixed Require Import CSRPortIFUJumpGate.
Module CSRPortPCTagHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCCompactReg.CSRPortPCCompactReg CSRPortPCDestination.CSRPortPCDestination
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition title b x:=let v:=C.fit (Fuint 7) (Store.acc 8366%num x) in
 extract 3 3 v=[::~~b] /\ extract 4 4 v=[::true] /\ extract 6 6 v=[::~~b].
Lemma bit h v:exists q,extract h h v=[::q].
Proof.
 have W:size (extract h h v)= 1 by rewrite size_extract subnn.
 destruct (extract h h v) as [|j [|y z]];try discriminate W. by exists j.
Qed.
Lemma mark b x:
 CSRPortPCRemap.CSRPortPCRemap.seen (C.fit (Fuint 7) (Store.acc 8366%num x))=[::~~b;true;~~b] ->
 title b x.
Proof.
 rewrite /title /CSRPortPCRemap.CSRPortPCRemap.seen.
 set v:=C.fit (Fuint 7) (Store.acc 8366%num x). have [a A]:=bit 3 v. have [d D]:=bit 4 v. have [e E]:=bit 6 v.
 rewrite A D E. move=> [-> -> ->]. exact (conj Logic.eq_refl (conj Logic.eq_refl Logic.eq_refl)).
Qed.
Definition kind u test:=match CSRPortPCDestination.CSRPortPCDestination.route u with
 |Here=>is_zero (Store.acc 75730%num u)=false /\
    exists f,CSRPortPCSlot.CSRPortPCSlot.row u=Some f /\ CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=test
 |Offset=>exists f,CSRPortPCSlot.CSRPortPCSlot.row u=Some f /\ CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=test
 |Jump|Call|Indirect=>test=false
 |_=>False end.
Definition selector u:=if CSRPortPCSlot.CSRPortPCSlot.row u is Some f then CSRPortPCTagTable.index_of f else 0.
Definition decision x u:=CSRPortPCBranchPredicate.predicate (selector u) (Store.acc 76117%num x) (Store.acc 76116%num x).
Lemma bounded u:selector u<6.
Proof. rewrite /selector. case:(CSRPortPCSlot.CSRPortPCSlot.row u)=>[op|];last reflexivity. by destruct op. Qed.
Theorem tagged choices init start xs final u w x past test:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->is_zero (Store.acc 77895%num x)=true ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->kind u test -> Store.acc 8367%num x=zeros 3 /\ title test x /\
 (test=true ->Store.acc 80788%num x=[::decision x u]).
Proof.
 move=> Init Log Live Silent Fire Cat.
 have Gate:=CSRPortPCIndirectSlot.CSRPortPCIndirectSlot.actual u.
 have Class: ((CSRPortPCDestination.CSRPortPCDestination.route u=Offset \/ is_zero (Store.acc 75730%num u)=false) /\ exists f,CSRPortPCSlot.CSRPortPCSlot.row u=Some f /\ CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=test)
   \/ (test=false /\ ((~~is_zero (Store.acc 65038%num u))=true \/ exists b,~~is_zero (Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.port b) u))).
 { unfold kind in Cat. case Tgt:(CSRPortPCDestination.CSRPortPCDestination.route u) in Gate Cat |- *.
   - left. exact (conj (or_intror (proj1 Cat)) (proj2 Cat)).
   - left. exact (conj (or_introl Logic.eq_refl) Cat).
   - right. split;first exact Cat. right. exists true. exact Gate.
   - right. split;first exact Cat. right. exists false. exact Gate.
   - right. split;first exact Cat. left. exact Gate.
   - exact (False_ind _ Cat).
   exact (False_ind _ Cat). }
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x. have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have SnapU:=ActualEdgeSnapshot.snap uv.
 have Normal:is_zero (Store.acc 75730%num (lane_store uv))=false.
 { case E:(is_zero (Store.acc 75730%num (lane_store uv)));last reflexivity.
   have N:=CSRPortPCSubstitute.CSRPortPCSubstitute.substituted SnapU Live E.
   destruct Class as [[Offset0 _]|[_ [Wide|[b On]]]].
   - case:Offset0=>[Offset0|Fetch];last by rewrite E in Fetch.
     have [Y _]:=CSRPortPCWordValid.CSRPortPCWordValid.active xv wv uv Live Offset0.
     rewrite E in Y. discriminate Y.
   - have Hit:=CSRPortPCIndirectHit.CSRPortPCIndirectHit.lift SnapU (from_nat 32 19) Wide N. discriminate Hit.
   have [Hit _]:=CSRPortPCCompactReg.CSRPortPCCompactReg.actual SnapU b (from_nat 32 19) On N.
   have B:=CSRPortPCShortKind.CSRPortPCShortKind.length _ _ Hit. destruct b;discriminate B. }
 have [_ Enable]:=EventPortCommit.EventPortCommit.commit_capture xv wv uv Live.
 have No:=@CSRPortPCSilent.clean _ _ _ _ _ _ Init Pre _ _ _ xv Enable Silent.
 have Clear:=No _ _ _ Issued Push Index.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
 have Match:Store.acc 86123%num (C.current_values st)=zeros 3 /\ exists k, k \in CSRPortPCRemap.CSRPortPCRemap.ops /\
  Store.acc 86120%num (C.current_values st)=from_nat 7 k /\
  CSRPortPCRemap.CSRPortPCRemap.form k=[::~~test;true;~~test] /\
  (test=true ->k=CSRPortPCBranchPredicate.function_code (selector (lane_store uv))).
 { destruct Class as [[Off [op [Row Eq]]]|[Tag [Wide|[b On]]]].
   - have Hit:=CSRPortPCPattern.CSRPortPCPattern.lift SnapU op _ (CSRPortPCSlot.CSRPortPCSlot.hit_row _ _ Row) Word.
     split;first exact (CSRPortPCTagTable.standard_fu Snap op Hit).
     exists (CSRPortPCTagTable.tag op). split;first by destruct op.
     split;first exact (CSRPortPCTagTable.standard Snap op Hit).
     split;first by rewrite -Eq;destruct op.
     rewrite /selector Row -Eq. destruct op;move=> Valid;try discriminate Valid;reflexivity.
   - have Hit:=CSRPortPCIndirectHit.CSRPortPCIndirectHit.lift SnapU _ Wide Word.
     split;first exact (CSRPortPCTagTable.full_fu Snap Hit).
     exists 90. split;first reflexivity. split;first exact (CSRPortPCTagTable.full Snap Hit).
     rewrite Tag. split;first reflexivity. by discriminate.
   have [Hit NZ]:=CSRPortPCCompactReg.CSRPortPCCompactReg.actual SnapU b _ On Word.
   split;first exact (CSRPortPCTagTable.small_fu Snap b Hit NZ).
   exists 90. split;first reflexivity. split;first exact (CSRPortPCTagTable.small Snap b Hit NZ).
   rewrite Tag. split;first reflexivity. by discriminate. }
 have [Raw [k [OK [Tag [Name Selected]]]]]:=Match.
 have Dec:=CSRPortPCTagOverride.ordinary_unit Snap true Raw Clear.
 have [n [Bits [SameTag Func]]]:=CSRPortPCTagOverride.controls Snap true k Logic.eq_refl OK Tag Clear.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Index _ _ Pre.
 have IE:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ xv Pre.
 have B:Store.acc 8366%num (lane_store xv)=C.fit (Fuint 7) (Store.acc (output Op) issue):=
   IE CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 have Width:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ (size_from_nat 7 n).
 have Unit:Store.acc 8367%num (lane_store xv)=C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue):=
   IE CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 split;first by rewrite Unit (Fields FunctionalUnit) Dec.
 split;first (apply mark; by rewrite B (Fields Op) Func !Width Bits Name).
 move=> Taken. apply (CSRPortPCBranchPredicate.actual xv _ (bounded _)).
 have Path:=CheckerWiring.path_value
   (ActualEdgeSnapshot.snap xv) _ _ _ _ CSRPortIFUJumpGate.CSRPortIFUJumpGate.p76115.
 have Id:n=k by apply SameTag;rewrite Name Taken.
 change (Store.acc 76115%num (lane_store xv)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store xv))) in Path.
 by rewrite Path B (Fields Op) Func !Width Id (Selected Taken).
Qed.
End CSRPortPCTagHistory.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations.

From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts DecoderMaskProjection.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef.
From NutFixed Require Import CSRPortPCPattern CSRPortPCDestination.
From NutProof Require Import DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPCSlot CSRPortPCPatternKind.
Module CSRPortPCDecisionGate.
Import CSRRead CSRPortPCDestination.CSRPortPCDestination CSRPortPCPattern.CSRPortPCPattern CSRPortPCSlot.CSRPortPCSlot.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Definition cmp_id f:VarOrder.T:=match f with
 | BEQ=>65028%num
 | BNE=>65004%num
 | BLT=>64978%num
 | BGE=>64952%num
 | BLTU=>64926%num
 | BGEU=>64900%num
 | BEQZ=>56178%num
 | BNEZ=>56121%num
 | _=>0%num end.
Lemma combined s n c p q:
 (is_zero (Store.acc n s)=true \/ is_zero (Store.acc c s)=true) ->
 q<>Offset ->choose s n (choose s c p q) q<>Offset.
Proof.
 move=> [Off|Off] Q.
 - exact (low_gate s n _ q Off Q).
 exact (other s n _ q (low_gate s c p q Off Q) Q).
Qed.
Definition incompatible f g:=
 andB (padded (value_bits f)) (padded (test_bits g)) != andB (padded (value_bits g)) (padded (test_bits f)).
Lemma pairs f g:f=g \/ incompatible f g.
Proof. destruct f,g;first [left;reflexivity|right;vm_compute;reflexivity]. Qed.
Section Read.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation led:=(C.current_values state).
Lemma match_at f:enabled led (gate_id f)=true ->
 padded (value_bits f)==low 32 (andB (Store.acc 19145%num led) (padded (test_bits f))).
Proof.
 move=> Hit. rewrite /enabled (CSRPortPCPattern.CSRPortPCPattern.compare snap f) in Hit.
 case E:(padded (value_bits f)==low 32 (andB (Store.acc 19145%num led) (padded (test_bits f)))) in Hit |- *;[reflexivity|discriminate Hit].
Qed.
Lemma unique f g:enabled led (gate_id f)=true ->enabled led (gate_id g)=true ->f=g.
Proof.
 move=> F G. have [Same|Different]:=pairs f g;first exact Same.
 have M:size (padded (test_bits f))=32 by destruct f;reflexivity.
 have N:size (padded (test_bits g))=32 by destruct g;reflexivity.
 exfalso. exact (negP (DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _ M N Different (match_at f F)) (match_at g G)).
Qed.
Theorem taken f:row led=Some f ->CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 CSRPortPCDestination.CSRPortPCDestination.route led=Offset ->is_zero (Store.acc (cmp_id f) led)=false.
Proof.
 pose s:=led. move=> Row Branch Target.
 have F:=hit_row s f Row.
 have skip g:CSRPortPCPatternKind.CSRPortPCPatternKind.branch g=false -> is_zero (Store.acc (gate_id g) s)=true.
 { move=> Jump. case Test:(is_zero (Store.acc (gate_id g) s));first reflexivity.
   have Same:=unique f g F (negbT Test). by rewrite -Same Branch in Jump. }
 have H65191:=skip JAL Logic.eq_refl.
 have H56275:=skip CJ Logic.eq_refl.
 case Fail:(is_zero (Store.acc (cmp_id f) led));last reflexivity.
 have Blocks g:is_zero (Store.acc (gate_id g) s)=true \/ is_zero (Store.acc (cmp_id g) s)=true.
 { case Test:(is_zero (Store.acc (gate_id g) s));first by left.
   right. by rewrite -(unique f g F (negbT Test)). }
 have H56254:=disabled snap.
 have PHere:Here<>Offset by discriminate.
 have PIndirect:Indirect<>Offset by discriminate.
 have PJump:Jump<>Offset by discriminate.
 have PCall:Call<>Offset by discriminate.
 have PSupervisor:Supervisor<>Offset by discriminate.
 have PMachine:Machine<>Offset by discriminate.
 pose g65261:=choose s 65265%num Offset Here.
 pose g65109:=choose s 65191%num g65261 Here.
 have Pg65109:g65109<>Offset:=low_gate s 65191%num g65261 Here H65191 PHere.
 pose g65110:=choose s 65116%num Indirect g65109.
 have Pg65110:g65110<>Offset:=other s 65116%num Indirect g65109 PIndirect Pg65109.
 pose g65017:=choose s 65038%num g65110 g65109.
 have Pg65017:g65017<>Offset:=other s 65038%num g65110 g65109 Pg65110 Pg65109.
 pose g65030:=choose s 65032%num Offset g65017.
 pose g65018:=choose s 65028%num g65030 g65017.
 pose g64991:=choose s 65014%num g65018 g65017.
 have Pg64991:g64991<>Offset:=combined s 65014%num 65028%num g65030 g65017 (Blocks BEQ) Pg65017.
 pose g65006:=choose s 65008%num Offset g64991.
 pose g64992:=choose s 65004%num g65006 g64991.
 pose g64965:=choose s 64988%num g64992 g64991.
 have Pg64965:g64965<>Offset:=combined s 64988%num 65004%num g65006 g64991 (Blocks BNE) Pg64991.
 pose g64980:=choose s 64982%num Offset g64965.
 pose g64966:=choose s 64978%num g64980 g64965.
 pose g64939:=choose s 64962%num g64966 g64965.
 have Pg64939:g64939<>Offset:=combined s 64962%num 64978%num g64980 g64965 (Blocks BLT) Pg64965.
 pose g64954:=choose s 64956%num Offset g64939.
 pose g64940:=choose s 64952%num g64954 g64939.
 pose g64913:=choose s 64936%num g64940 g64939.
 have Pg64913:g64913<>Offset:=combined s 64936%num 64952%num g64954 g64939 (Blocks BGE) Pg64939.
 pose g64928:=choose s 64930%num Offset g64913.
 pose g64914:=choose s 64926%num g64928 g64913.
 pose g64887:=choose s 64910%num g64914 g64913.
 have Pg64887:g64887<>Offset:=combined s 64910%num 64926%num g64928 g64913 (Blocks BLTU) Pg64913.
 pose g64902:=choose s 64904%num Offset g64887.
 pose g64888:=choose s 64900%num g64902 g64887.
 pose g56273:=choose s 64884%num g64888 g64887.
 have Pg56273:g56273<>Offset:=combined s 64884%num 64900%num g64902 g64887 (Blocks BGEU) Pg64887.
 pose g56258:=choose s 56275%num Offset g56273.
 have Pg56258:g56258<>Offset:=low_gate s 56275%num Offset g56273 H56275 Pg56273.
 pose g56239:=choose s 56254%num Offset g56258.
 have Pg56239:g56239<>Offset:=low_gate s 56254%num Offset g56258 H56254 Pg56258.
 pose g56223:=choose s 56241%num Jump g56239.
 have Pg56223:g56223<>Offset:=other s 56241%num Jump g56239 PJump Pg56239.
 pose g56161:=choose s 56219%num Call g56223.
 have Pg56161:g56161<>Offset:=other s 56219%num Call g56223 PCall Pg56223.
 pose g56162:=choose s 56178%num Offset g56161.
 pose g56104:=choose s 56163%num g56162 g56161.
 have Pg56104:g56104<>Offset:=combined s 56163%num 56178%num Offset g56161 (Blocks BEQZ) Pg56161.
 pose g56105:=choose s 56121%num Offset g56104.
 pose g45342:=choose s 56106%num g56105 g56104.
 have Pg45342:g45342<>Offset:=combined s 56106%num 56121%num Offset g56104 (Blocks BNEZ) Pg56104.
 pose g45343:=choose s 45354%num g45342 Supervisor.
 have Pg45343:g45343<>Offset:=other s 45354%num g45342 Supervisor Pg45342 PSupervisor.
 pose g45113:=choose s 45344%num g45343 g45342.
 have Pg45113:g45113<>Offset:=other s 45344%num g45343 g45342 Pg45343 Pg45342.
 pose g45114:=choose s 45128%num Machine g45113.
 have Pg45114:g45114<>Offset:=other s 45128%num Machine g45113 PMachine Pg45113.
 pose g19528:=choose s 45115%num g45114 g45113.
 have Pg19528:g19528<>Offset:=other s 45115%num g45114 g45113 Pg45114 Pg45113.
 exfalso. exact (Pg19528 Target).
Qed.
End Read.
End CSRPortPCDecisionGate.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
Import NutFixed.FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRTypePath.
Module CSRPortPCDecisionTypes.
Definition leaves : seq VarOrder.T := [::11538%num;11540%num;11542%num;11544%num;11546%num;11548%num;11550%num;11552%num;11554%num;11556%num;11558%num;11560%num;11562%num;11564%num;11566%num;11568%num;11570%num;11572%num;11574%num;11576%num;11578%num;11580%num;11582%num;11584%num;11586%num;11588%num;11590%num;11592%num;11594%num;11596%num;11598%num;11600%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26415;lo_module_0_stmt_26416;lo_module_0_stmt_26417;lo_module_0_stmt_26418;lo_module_0_stmt_26419;lo_module_0_stmt_26420;lo_module_0_stmt_26421;lo_module_0_stmt_26422;lo_module_0_stmt_26423;lo_module_0_stmt_26424;lo_module_0_stmt_26425;lo_module_0_stmt_26426;lo_module_0_stmt_26427;lo_module_0_stmt_26428;lo_module_0_stmt_26429;lo_module_0_stmt_26430;lo_module_0_stmt_26431;lo_module_0_stmt_26432;lo_module_0_stmt_26433;lo_module_0_stmt_26434;lo_module_0_stmt_26435;lo_module_0_stmt_26436;lo_module_0_stmt_26437;lo_module_0_stmt_26438;lo_module_0_stmt_26439;lo_module_0_stmt_26440;lo_module_0_stmt_26441;lo_module_0_stmt_26442;lo_module_0_stmt_26443;lo_module_0_stmt_26444;lo_module_0_stmt_26445;lo_module_0_stmt_26446;lo_module_0_stmt_48190;lo_module_0_stmt_48191;lo_module_0_stmt_48192;lo_module_0_stmt_48193;lo_module_0_stmt_48194;lo_module_0_stmt_48195;lo_module_0_stmt_48196;lo_module_0_stmt_48197;lo_module_0_stmt_48198;lo_module_0_stmt_48199;lo_module_0_stmt_48200;lo_module_0_stmt_48201;lo_module_0_stmt_48202;lo_module_0_stmt_48203;lo_module_0_stmt_48204;lo_module_0_stmt_48205;lo_module_0_stmt_48206;lo_module_0_stmt_48207;lo_module_0_stmt_48208;lo_module_0_stmt_48209;lo_module_0_stmt_48210;lo_module_0_stmt_48211;lo_module_0_stmt_48212;lo_module_0_stmt_48213;lo_module_0_stmt_48214;lo_module_0_stmt_48215;lo_module_0_stmt_48216;lo_module_0_stmt_48217;lo_module_0_stmt_48218;lo_module_0_stmt_48219;lo_module_0_stmt_48220;lo_module_0_stmt_48221;lo_module_0_stmt_48242;lo_module_0_stmt_48243;lo_module_0_stmt_48244;lo_module_0_stmt_48245;lo_module_0_stmt_48246;lo_module_0_stmt_48247;lo_module_0_stmt_48248;lo_module_0_stmt_48249;lo_module_0_stmt_48250;lo_module_0_stmt_48251;lo_module_0_stmt_48252;lo_module_0_stmt_48253;lo_module_0_stmt_48254;lo_module_0_stmt_48255;lo_module_0_stmt_48256;lo_module_0_stmt_48257;lo_module_0_stmt_48258;lo_module_0_stmt_48259;lo_module_0_stmt_48260;lo_module_0_stmt_48261;lo_module_0_stmt_48262;lo_module_0_stmt_48263;lo_module_0_stmt_48264;lo_module_0_stmt_48265;lo_module_0_stmt_48266;lo_module_0_stmt_48267;lo_module_0_stmt_48268;lo_module_0_stmt_48269;lo_module_0_stmt_48270;lo_module_0_stmt_48271;lo_module_0_stmt_48272;lo_module_0_stmt_48273].
Definition positions : seq nat := [::26415;26416;26417;26418;26419;26420;26421;26422;26423;26424;26425;26426;26427;26428;26429;26430;26431;26432;26433;26434;26435;26436;26437;26438;26439;26440;26441;26442;26443;26444;26445;26446;48190;48191;48192;48193;48194;48195;48196;48197;48198;48199;48200;48201;48202;48203;48204;48205;48206;48207;48208;48209;48210;48211;48212;48213;48214;48215;48216;48217;48218;48219;48220;48221;48242;48243;48244;48245;48246;48247;48248;48249;48250;48251;48252;48253;48254;48255;48256;48257;48258;48259;48260;48261;48262;48263;48264;48265;48266;48267;48268;48269;48270;48271;48272;48273].
Definition required : seq (VarOrder.T * nat) := [::(56181%num,64);(56124%num,64)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>CheckerSnapshot.CheckerSnapshot.lookup v CheckerSnapshot.CheckerSnapshot.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : FixedCSRTypePath.FixedCSRTypePath.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := FixedCSRTypePath.FixedCSRTypePath.infer CheckerSnapshot.CheckerSnapshot.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := FixedCSRTypePath.FixedCSRTypePath.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env CheckerSnapshot.CheckerSnapshot.table TE.vtyp FixedCSRTypePath.FixedCSRTypePath.infer FixedCSRTypePath.FixedCSRTypePath.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (member _ Incl))). }
 have Base : FixedCSRTypePath.FixedCSRTypePath.agrees leaves te CheckerSnapshot.CheckerSnapshot.base.
 { move=> v H0. exact (CheckerSnapshot.CheckerSnapshot.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := FixedCSRTypePath.FixedCSRTypePath.infer_sound te ss leaves CheckerSnapshot.CheckerSnapshot.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (FixedCSRTypePath.FixedCSRTypePath.available _ _ Av)). exact (eqP Verified).
Qed.
End CSRPortPCDecisionTypes.

From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortShiftRef RFPortCompare.
Module CSRPortPCDecisionReference.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCBranchPredicate CSRPortPCDecisionGate CSRPortPCPattern.CSRPortPCPattern.
Definition operation n:=nth Beq[::Beq;Bneq;Blt;Bgeq;Blt;Bgeq]n.
Definition operand_type n:=if (n==2)||(n==3)then Fsint 64 else Fuint 64.

Definition compare n left right:=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp(operation n))(operand_type n)(operand_type n)(low 64 left)(low 64 right)).
Lemma ge_not_lt a b:(a>=?b)%Z=~~(a<?b)%Z.
Proof. rewrite Z.geb_leb. apply Bool.eq_true_iff_eq. rewrite Z.leb_le Bool.negb_true_iff Z.ltb_ge. reflexivity. Qed.
Lemma compare_0 left right:compare 0 left right=[::CSRPortPCBranchPredicate.predicate 0(low 64 left)(low 64 right)].
Proof.
 change(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(low 64 left)(low 64 right))=[::CSRPortPCBranchPredicate.predicate 0(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 reflexivity.
Qed.
Lemma compare_1 left right:compare 1 left right=[::CSRPortPCBranchPredicate.predicate 1(low 64 left)(low 64 right)].
Proof.
 change(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(low 64 left)(low 64 right))=[::CSRPortPCBranchPredicate.predicate 1(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 reflexivity.
Qed.
Lemma compare_2 left right:compare 2 left right=[::CSRPortPCBranchPredicate.predicate 2(low 64 left)(low 64 right)].
Proof.
 change(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_sbcmp Blt(sext 0(low 64 left))(sext 0(low 64 right)))=[::CSRPortPCBranchPredicate.predicate 2(low 64 left)(low 64 right)]).
 rewrite !sext0.
 cbn[LoFirrtl.binop_sbcmp].
 rewrite !size_low maxnn subnn !sext0.
 change([::sltB(low 64 left)(low 64 right)]=[::(to_Z(low 64 left)<?to_Z(low 64 right))%Z]).
 rewrite(@to_Z_sltB_eqn (low 64 left)(low 64 right) ltac:(by rewrite !size_low)). reflexivity.
Qed.
Lemma compare_3 left right:compare 3 left right=[::CSRPortPCBranchPredicate.predicate 3(low 64 left)(low 64 right)].
Proof.
 change(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_sbcmp Bgeq(sext 0(low 64 left))(sext 0(low 64 right)))=[::CSRPortPCBranchPredicate.predicate 3(low 64 left)(low 64 right)]).
 rewrite !sext0.
 cbn[LoFirrtl.binop_sbcmp].
 rewrite !size_low maxnn subnn !sext0.
 change([::sgeB(low 64 left)(low 64 right)]=[::~~(to_Z(low 64 left)<?to_Z(low 64 right))%Z]).
 rewrite(@to_Z_sgeB_eqn (low 64 left)(low 64 right) ltac:(by rewrite !size_low))ge_not_lt. reflexivity.
Qed.
Lemma compare_4 left right:compare 4 left right=[::CSRPortPCBranchPredicate.predicate 4(low 64 left)(low 64 right)].
Proof.
 change(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Blt(low 64 left)(low 64 right))=[::CSRPortPCBranchPredicate.predicate 4(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 change([::ltB(low 64 left)(low 64 right)]=[::(to_Zpos(low 64 left)<?to_Zpos(low 64 right))%Z]).
 by rewrite to_Zpos_ltB_eqn.
Qed.
Lemma compare_5 left right:compare 5 left right=[::CSRPortPCBranchPredicate.predicate 5(low 64 left)(low 64 right)].
Proof.
 change(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bgeq(low 64 left)(low 64 right))=[::CSRPortPCBranchPredicate.predicate 5(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 change([::geB(low 64 left)(low 64 right)]=[::~~(to_Zpos(low 64 left)<?to_Zpos(low 64 right))%Z]).
 rewrite(@to_Zpos_geB_eqn (low 64 left)(low 64 right) ltac:(by rewrite !size_low))ge_not_lt. reflexivity.
Qed.
Theorem compare_math n left right:n<6 ->compare n left right=[::CSRPortPCBranchPredicate.predicate n(low 64 left)(low 64 right)].
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact(compare_0 left right).
 - exact(compare_1 left right).
 - exact(compare_2 left right).
 - exact(compare_3 left right).
 - exact(compare_4 left right).
 - exact(compare_5 left right).
Qed.
Lemma loc70347:check_node dictionary lo_module_0_stmt_32597.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70346:check_node dictionary lo_module_0_stmt_32598.
Proof. vm_compute;reflexivity. Qed.
Lemma loc65028:check_node dictionary lo_module_0_stmt_32599.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70365:check_node dictionary lo_module_0_stmt_32576.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70364:check_node dictionary lo_module_0_stmt_32577.
Proof. vm_compute;reflexivity. Qed.
Lemma loc65004:check_node dictionary lo_module_0_stmt_32578.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70385:check_node dictionary lo_module_0_stmt_32553.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70383:check_node dictionary lo_module_0_stmt_32554.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70384:check_node dictionary lo_module_0_stmt_32555.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70382:check_node dictionary lo_module_0_stmt_32556.
Proof. vm_compute;reflexivity. Qed.
Lemma loc64978:check_node dictionary lo_module_0_stmt_32557.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70405:check_node dictionary lo_module_0_stmt_32530.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70403:check_node dictionary lo_module_0_stmt_32531.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70404:check_node dictionary lo_module_0_stmt_32532.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70402:check_node dictionary lo_module_0_stmt_32533.
Proof. vm_compute;reflexivity. Qed.
Lemma loc64952:check_node dictionary lo_module_0_stmt_32534.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70423:check_node dictionary lo_module_0_stmt_32509.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70422:check_node dictionary lo_module_0_stmt_32510.
Proof. vm_compute;reflexivity. Qed.
Lemma loc64926:check_node dictionary lo_module_0_stmt_32511.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70441:check_node dictionary lo_module_0_stmt_32351.
Proof. vm_compute;reflexivity. Qed.
Lemma loc70440:check_node dictionary lo_module_0_stmt_32487.
Proof. vm_compute;reflexivity. Qed.
Lemma loc64900:check_node dictionary lo_module_0_stmt_32488.
Proof. vm_compute;reflexivity. Qed.
Lemma loc56180:check_node dictionary lo_module_0_stmt_48222.
Proof. vm_compute;reflexivity. Qed.
Lemma loc56178:check_node dictionary lo_module_0_stmt_48223.
Proof. vm_compute;reflexivity. Qed.
Lemma loc56123:check_node dictionary lo_module_0_stmt_48274.
Proof. vm_compute;reflexivity. Qed.
Lemma loc56121:check_node dictionary lo_module_0_stmt_48275.
Proof. vm_compute;reflexivity. Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Definition lhs s f:=low 64 (Store.acc (match f with BEQZ=>56181%num|BNEZ=>56124%num|_=>30773%num end) s).
Definition rhs s f:=match f with BEQZ|BNEZ=>zeros 64|_=>low 64 (Store.acc 50550%num s) end.
Section Current.
Context {choices phase previous inputs states}(v:edge_view choices phase previous inputs states).
Local Notation te:=(view_types v).
Local Notation u:=(lane_store v).
Lemma ref_BEQ: Store.acc 65028%num u=[::CSRPortPCBranchPredicate.predicate 0 (lhs u BEQ) (rhs u BEQ)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [TL VL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70347%num 30773%num
   (S.nodes snap _ _ (find_member _ loc70347)) (RFShift64.wide_type v 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [TR VR]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70346%num 50550%num
   (S.nodes snap _ _ (find_member _ loc70346)) (RFShift64.wide_type v 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc65028)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL TR VL VR in Eq.
 change (Store.acc 65028%num u=compare 0 (Store.acc 30773%num u) (Store.acc 50550%num u)) in Eq.
 rewrite (compare_0 _ _) in Eq. exact Eq.
Qed.
Lemma ref_BNE: Store.acc 65004%num u=[::CSRPortPCBranchPredicate.predicate 1 (lhs u BNE) (rhs u BNE)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [TL VL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70365%num 30773%num
   (S.nodes snap _ _ (find_member _ loc70365)) (RFShift64.wide_type v 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [TR VR]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70364%num 50550%num
   (S.nodes snap _ _ (find_member _ loc70364)) (RFShift64.wide_type v 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc65004)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL TR VL VR in Eq.
 change (Store.acc 65004%num u=compare 1 (Store.acc 30773%num u) (Store.acc 50550%num u)) in Eq.
 rewrite (compare_1 _ _) in Eq. exact Eq.
Qed.
Lemma ref_BLT: Store.acc 64978%num u=[::CSRPortPCBranchPredicate.predicate 2 (lhs u BLT) (rhs u BLT)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [UTL UVL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70385%num 30773%num
   (S.nodes snap _ _ (find_member _ loc70385)) (RFShift64.wide_type v 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have SizeL:size (Store.acc 70385%num u)=64 by rewrite UVL size_low.
 have [TL VL]:=ReferenceComparisonArithmetic.sint_cast choices phase [::] te u 70383%num 70385%num
   (S.nodes snap _ _ (find_member _ loc70383)) UTL SizeL.
 rewrite UVL in VL.
 have [UTR UVR]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70384%num 50550%num
   (S.nodes snap _ _ (find_member _ loc70384)) (RFShift64.wide_type v 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have SizeR:size (Store.acc 70384%num u)=64 by rewrite UVR size_low.
 have [TR VR]:=ReferenceComparisonArithmetic.sint_cast choices phase [::] te u 70382%num 70384%num
   (S.nodes snap _ _ (find_member _ loc70382)) UTR SizeR.
 rewrite UVR in VR.
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc64978)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL TR VL VR in Eq.
 change (Store.acc 64978%num u=compare 2 (Store.acc 30773%num u) (Store.acc 50550%num u)) in Eq.
 rewrite (compare_2 _ _) in Eq. exact Eq.
Qed.
Lemma ref_BGE: Store.acc 64952%num u=[::CSRPortPCBranchPredicate.predicate 3 (lhs u BGE) (rhs u BGE)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [UTL UVL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70405%num 30773%num
   (S.nodes snap _ _ (find_member _ loc70405)) (RFShift64.wide_type v 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have SizeL:size (Store.acc 70405%num u)=64 by rewrite UVL size_low.
 have [TL VL]:=ReferenceComparisonArithmetic.sint_cast choices phase [::] te u 70403%num 70405%num
   (S.nodes snap _ _ (find_member _ loc70403)) UTL SizeL.
 rewrite UVL in VL.
 have [UTR UVR]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70404%num 50550%num
   (S.nodes snap _ _ (find_member _ loc70404)) (RFShift64.wide_type v 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have SizeR:size (Store.acc 70404%num u)=64 by rewrite UVR size_low.
 have [TR VR]:=ReferenceComparisonArithmetic.sint_cast choices phase [::] te u 70402%num 70404%num
   (S.nodes snap _ _ (find_member _ loc70402)) UTR SizeR.
 rewrite UVR in VR.
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc64952)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL TR VL VR in Eq.
 change (Store.acc 64952%num u=compare 3 (Store.acc 30773%num u) (Store.acc 50550%num u)) in Eq.
 rewrite (compare_3 _ _) in Eq. exact Eq.
Qed.
Lemma ref_BLTU: Store.acc 64926%num u=[::CSRPortPCBranchPredicate.predicate 4 (lhs u BLTU) (rhs u BLTU)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [TL VL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70423%num 30773%num
   (S.nodes snap _ _ (find_member _ loc70423)) (RFShift64.wide_type v 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [TR VR]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70422%num 50550%num
   (S.nodes snap _ _ (find_member _ loc70422)) (RFShift64.wide_type v 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc64926)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL TR VL VR in Eq.
 change (Store.acc 64926%num u=compare 4 (Store.acc 30773%num u) (Store.acc 50550%num u)) in Eq.
 rewrite (compare_4 _ _) in Eq. exact Eq.
Qed.
Lemma ref_BGEU: Store.acc 64900%num u=[::CSRPortPCBranchPredicate.predicate 5 (lhs u BGEU) (rhs u BGEU)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [TL VL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70441%num 30773%num
   (S.nodes snap _ _ (find_member _ loc70441)) (RFShift64.wide_type v 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [TR VR]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 70440%num 50550%num
   (S.nodes snap _ _ (find_member _ loc70440)) (RFShift64.wide_type v 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc64900)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL TR VL VR in Eq.
 change (Store.acc 64900%num u=compare 5 (Store.acc 30773%num u) (Store.acc 50550%num u)) in Eq.
 rewrite (compare_5 _ _) in Eq. exact Eq.
Qed.
Lemma ref_BEQZ: Store.acc 56178%num u=[::CSRPortPCBranchPredicate.predicate 0 (lhs u BEQZ) (rhs u BEQZ)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [TL VL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 56180%num 56181%num
   (S.nodes snap _ _ (find_member _ loc56180)) (CSRPortPCDecisionTypes.widths snap 56181%num 64 ltac:(vm_compute;reflexivity)).
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc56178)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL VL in Eq.
 change (Store.acc 56178%num u=C.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (low 64 (Store.acc 56181%num u)) [::false])) in Eq.
 cbn[LoFirrtl.binop_bcmp] in Eq.
 rewrite size_low in Eq.
 change (Store.acc 56178%num u=C.fit (Fuint 1) [::CSRPortPCBranchPredicate.predicate 0 (zext 0 (low 64 (Store.acc 56181%num u))) (zeros 64)]) in Eq.
 rewrite zext0 in Eq. exact Eq.
Qed.
Lemma ref_BNEZ: Store.acc 56121%num u=[::CSRPortPCBranchPredicate.predicate 1 (lhs u BNEZ) (rhs u BNEZ)].
Proof.
 have snap:=ActualEdgeSnapshot.snap v.
 have [TL VL]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] te u 56123%num 56124%num
   (S.nodes snap _ _ (find_member _ loc56123)) (CSRPortPCDecisionTypes.widths snap 56124%num 64 ltac:(vm_compute;reflexivity)).
 have [_ Eq]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (find_member _ loc56121)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Eq.
 cbn[LoFirrtl.type_of_fexpr] in Eq.
 rewrite TL VL in Eq.
 change (Store.acc 56121%num u=C.fit (Fuint 1) (LoFirrtl.binop_bcmp Bneq (low 64 (Store.acc 56124%num u)) [::false])) in Eq.
 cbn[LoFirrtl.binop_bcmp] in Eq.
 rewrite size_low in Eq.
 change (Store.acc 56121%num u=C.fit (Fuint 1) [::CSRPortPCBranchPredicate.predicate 1 (zext 0 (low 64 (Store.acc 56124%num u))) (zeros 64)]) in Eq.
 rewrite zext0 in Eq. exact Eq.
Qed.

Lemma not_taken f:
 CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 is_zero (Store.acc (cmp_id f) u)=true ->
 CSRPortPCBranchPredicate.predicate (CSRPortPCTagTable.index_of f) (lhs u f) (rhs u f)=false.
Proof.
 move=> Branch Active.
 have Actual:Store.acc (cmp_id f) u=[::CSRPortPCBranchPredicate.predicate (CSRPortPCTagTable.index_of f) (lhs u f) (rhs u f)].
 { destruct f;try discriminate Branch.
   - exact ref_BEQ.
   - exact ref_BNE.
   - exact ref_BLT.
   - exact ref_BGE.
   - exact ref_BLTU.
   - exact ref_BGEU.
   - exact ref_BEQZ.
   - exact ref_BNEZ.
 }
 rewrite Actual in Active.
 by case Flag:(CSRPortPCBranchPredicate.predicate _ _ _) in Active |- *.
Qed.
Theorem compared f:CSRPortPCSlot.CSRPortPCSlot.row u=Some f ->
 CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 CSRPortPCDestination.CSRPortPCDestination.route u=CSRPortPCDestination.CSRPortPCDestination.Offset ->
 CSRPortPCBranchPredicate.predicate (CSRPortPCTagTable.index_of f) (lhs u f) (rhs u f)=true.
Proof.
 move=> Row Branch Target.
 have Active:=CSRPortPCDecisionGate.taken (ActualEdgeSnapshot.snap v) f Row Branch Target.
 have Actual:Store.acc (cmp_id f) u=[::CSRPortPCBranchPredicate.predicate (CSRPortPCTagTable.index_of f) (lhs u f) (rhs u f)].
 { destruct f;try discriminate Branch.
   - exact ref_BEQ.
   - exact ref_BNE.
   - exact ref_BLT.
   - exact ref_BGE.
   - exact ref_BLTU.
   - exact ref_BGEU.
   - exact ref_BEQZ.
   - exact ref_BNEZ.
 }
 change (is_zero (Store.acc (cmp_id f) u)=false) in Active.
 rewrite Actual in Active.
 by case Flag:(CSRPortPCBranchPredicate.predicate _ _ _) in Active |- *.
Qed.
End Current.
End CSRPortPCDecisionReference.

Module CSRPortPCDecisionInputs.
Import CSRPortPCPattern.CSRPortPCPattern.
Definition left_id f:VarOrder.T:=match f with BEQZ=>56167%num|BNEZ=>56110%num|_=>26367%num end.
Definition right_number f u:=match f with
 | BEQZ|BNEZ=>0 | _=>to_nat (Store.acc 50496%num u) end.
Definition issued f u past:=exists issue, RFCSRIssue.issued past=Some issue /\
 Store.acc 8503%num issue=[::false] /\ Store.acc 8502%num issue=[::false] /\
 to_nat (Store.acc 8499%num issue)=to_nat (Store.acc (left_id f) u) /\
 to_nat (Store.acc 8498%num issue)=right_number f u.
End CSRPortPCDecisionInputs.


From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortCSRHistory NutFixed.RFPortJointFormatRef NutFixed.CSRPortPCBitsControl NutFixed.CSRPortPCOffsetHistory NutFixed.CSRPortPCOffsetPair NutFixed.CSRPortPCOffsetWord NutFixed.CSRPortPCResident NutFixed.CSRPortHistoryExtras NutFixed.CSRPortPCObserved NutFixed.CSRPortPCPulse NutFixed.PCPortQueue.


Import NutFixed.CSRPortPCPattern NutFixed.CSRPortPCPatternGate NutFixed.CSRPortPCPatternKind NutFixed.CSRPortPCOperands NutFixed.CSRPortDecoderFault NutFixed.CSRPortPCCompactBits NutFixed.CSRPortPCCompactPath NutFixed.CSRPortQueueRead NutFixed.CSRPortQueuePush NutFixed.CSRPortPCOffsetControl.


From NutFixed Require Import CSRPortPCCompactReg CSRPortPCShortKind CSRPortPCSmallFormat CSRPortPCOverride
 CSRPortPCBlankLink CSRPortPCBlankPath CSRPortPCIndirectSlot CSRPortPCSubstitute CSRPortPCDestination.
From NutFixed Require Import CSRPortPCIndirectHit CSRPortPCIndirectKind CSRPortPCIndirectRS CSRPortPCShortRS
 RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueFields RFPortForwardDecode.
Module CSRPortPCOperandRS.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCCompactReg.CSRPortPCCompactReg CSRPortPCDestination.CSRPortPCDestination.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition takes (k:kind):=match k with Jump|Call|Indirect=>true|_=>false end.
Theorem index choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->Store.acc 8367%num x=zeros 3 ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->takes (CSRPortPCDestination.CSRPortPCDestination.route u)=true ->
 exists issue, RFCSRIssue.issued past=Some issue /\
 Store.acc 8503%num issue=[::false] /\
 to_nat (Store.acc 8499%num issue)=to_nat (Store.acc 26367%num u).
Proof.
 move=> Init Log Live Unit0 Fire Ind.
 have Gate:=CSRPortPCIndirectSlot.CSRPortPCIndirectSlot.actual u.
 have Class:(~~is_zero (Store.acc 65038%num u))=true \/ exists b,~~is_zero (Store.acc (port b) u).
 { case:(CSRPortPCDestination.CSRPortPCDestination.route u) in Gate Ind;try discriminate Ind.
   - right. exists true. exact Gate.
   - right. exists false. exact Gate.
   left. exact Gate. }
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x. have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have SnapU:=ActualEdgeSnapshot.snap uv.
 have Normal:is_zero (Store.acc 75730%num (lane_store uv))=false.
 { case E:(is_zero (Store.acc 75730%num (lane_store uv)));last reflexivity.
   have N:=CSRPortPCSubstitute.CSRPortPCSubstitute.substituted SnapU Live E.
   destruct Class as [Wide|[b On]].
   - have Hit:=CSRPortPCIndirectHit.CSRPortPCIndirectHit.lift SnapU (from_nat 32 19) Wide N. discriminate Hit.
   have [Hit _]:=CSRPortPCCompactReg.CSRPortPCCompactReg.actual SnapU b (from_nat 32 19) On N.
   have B:=CSRPortPCShortKind.CSRPortPCShortKind.length _ _ Hit. destruct b;discriminate B. }
 have No:=CSRPortPCOverride.CSRPortPCOverride.clean _ _ _ _ _ _ Old ltac:(by rewrite Unit0).
 have Clear:=No _ _ _ Issued Push Index.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
 have K:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Index _ _ Pre RFPortForwardQueueRead.RFPortForwardQueueRead.Kind1.
 have J:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Index _ _ Pre RFPortForwardQueueRead.RFPortForwardQueueRead.Src1.
 change (Store.acc 8503%num issue=C.fit (Fuint 1) (Store.acc 3349%num (C.current_values st))) in K.
 change (Store.acc 8499%num issue=C.fit (Fuint 5) (Store.acc 3345%num (C.current_values st))) in J.
 exists issue. split;first exact Issued.
 rewrite K J.
 have Link h l:Store.acc 26367%num (lane_store uv)=extract h l (Store.acc 19145%num (lane_store uv)) ->
  h+1<=32 -> size (extract h l (Store.acc 83858%num (C.current_values st)))=5 ->
  to_nat (C.fit (Fuint 5) (extract h l (Store.acc 83858%num (C.current_values st))))=
  to_nat (Store.acc 26367%num (lane_store uv)).
 { move=> Loc Bound Width. rewrite Loc.
   unfold lane_store in Word |- *.
   by rewrite Word (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width) /extract (low_low _ Bound). }
 destruct Class as [Wide|[b On]].
 - have Hit:=CSRPortPCIndirectHit.CSRPortPCIndirectHit.lift SnapU _ Wide Word.
   have Kind:=CSRPortPCIndirectKind.CSRPortPCIndirectKind.actual Snap Clear Hit.
   have B:=CSRPortPCIndirectKind.CSRPortPCIndirectKind.length _ Hit.
   have [Left Reg]:=RFForwardDecode.packet Snap true Kind B.
   change (Store.acc 3349%num (C.current_values st)=[::false]) in Left.
   change (Store.acc 3345%num (C.current_values st)=extract 19 15 (Store.acc 83858%num (C.current_values st))) in Reg.
   rewrite Left Reg. split;first reflexivity.
   apply (Link _ _ (CSRPortPCIndirectRS.CSRPortPCIndirectRS.full_index SnapU Live (negbTE Wide)) Logic.eq_refl).
   by rewrite size_extract.
 have [Hit NZ]:=CSRPortPCCompactReg.CSRPortPCCompactReg.actual SnapU b _ On Word.
 have Kind:=CSRPortPCSmallFormat.CSRPortPCSmallFormat.actual Snap _ Clear Hit (fun _=>NZ).
 have Tag:Store.acc 85433%num (C.current_values st)=from_nat 4 4 by destruct b;exact Kind.
 have [Left Reg]:=CSRPortPCShortRS.CSRPortPCShortRS.actual Snap _ Hit ltac:(by destruct b) NZ Tag.
 rewrite Left Reg. split;first reflexivity.
 have Ref:Store.acc 26367%num (lane_store uv)=extract 11 7 (Store.acc 19145%num (lane_store uv)).
 { destruct b.
   - exact (CSRPortPCIndirectRS.CSRPortPCIndirectRS.call_index SnapU Live (negbTE On)).
   exact (CSRPortPCIndirectRS.CSRPortPCIndirectRS.jump_index SnapU Live (negbTE On)). }
 apply (Link _ _ Ref Logic.eq_refl). by rewrite size_extract.
Qed.
End CSRPortPCOperandRS.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoVerification firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalVerification firrtl.LoFormalNodeEquations.

Import NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone NutProof.DecoderMaskSemantics.
Import NutFixed.FixedNutCoreModel.
Import NutFixed.FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointSignatureBits
 RFPortJointSignatureConflict RFPortJointSignatureExtras RFPortJointNonwriter RFPortJointNonwriterMask RFPortJointOverlaps.
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import RFPortJointOffRows ForwardNodes RFPortJointRS1Mux RFPortJointDestinationPick RFPortJointDestFull RFPortJointDestTrace.
From NutFixed Require Import RFPortJointRightNonwriter RFPortJointRightNonwriterMask RFPortJointRightOffRows
 RFPortJointRightSignatureFlags RFPortJointRS2Mux RFPortJointCompressedIndex RFPortJointDestPrime
 RFPortJointBits RFPortJointDestBits.
Module CSRPortPCDecisionIndex.
Import RFJointSignature RFJointSignatureMask RFJointDestinationPick CSRPortPCPattern.CSRPortPCPattern.
Definition key f:=match f with
 | BEQ=>Row 0%num 65014%num 65014%num 75126%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true]
 | BNE=>Row 0%num 64988%num 64988%num 75127%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true]
 | BLT=>Row 0%num 64962%num 64962%num 75128%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true]
 | BGE=>Row 0%num 64936%num 64936%num 75129%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true]
 | BLTU=>Row 0%num 64910%num 64910%num 75130%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true]
 | BGEU=>Row 0%num 64884%num 64884%num 75131%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true]
 | BEQZ=>Row 0%num 56163%num 56163%num 75713%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]
 | BNEZ=>Row 0%num 56106%num 56106%num 75714%num Direct [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true]
 | _=>Row 0%num 65014%num 65014%num 75126%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true] end.
Lemma present f:List.In (key f) RFJointRightNonwriter.others.
Proof. destruct f.
 - do 26 right;by left.
 - do 25 right;by left.
 - do 24 right;by left.
 - do 23 right;by left.
 - do 22 right;by left.
 - do 21 right;by left.
 - do 26 right;by left.
 - do 11 right;by left.
 - do 10 right;by left.
 - do 26 right;by left.
Qed.
Lemma mapped f:CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 gate (key f)=CSRPortPCPattern.CSRPortPCPattern.gate_id f.
Proof. destruct f;move=> B;try discriminate B;reflexivity. Qed.
Lemma included x:eligible x -> RFJointRightSignatureFlags.permits x.
Proof.
 move=> /orP [A|B];apply/orP;first by left.
 right. have E:map gate RFJointRightNonwriter.others =
   [::53286%num;57044%num]++map gate RFJointNonwriter.others by reflexivity.
 by rewrite E mem_cat B orbT.
Qed.
Lemma distinct f: all (fun b=>(gate b==gate (key f)) ||
 (andB (padded (literal (key f))) (padded (pattern_bits b)) !=
    andB (padded (literal b)) (padded (pattern_bits (key f))))) RFJointRightNonwriter.others.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque columns RFJointRightNonwriter.others lo_module_0_stmts TE.vtyp.
Section Run.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma selected f x: is_zero (Store.acc (gate (key f)) s)=false ->
 RFJointRightSignatureFlags.permits x -> ForwardNodes.CSRRead.enabled s x=(x==gate (key f)).
Proof.
 move=> X Valid. unfold ForwardNodes.CSRRead.enabled.
 case E:(x==gate (key f));first by rewrite (elimT eqP E) X.
 move/orP:Valid=>[W|O].
 - have [b [Eq B]]:=proj1 (List.in_map_iff gate columns x) (N.mem_to_list_in _ _ W).
   subst x. case Y:(is_zero (Store.acc (gate b) s));first reflexivity.
   by rewrite (RFJointRightOffRows.excluded snap b (key f) B (present f) Y) in X.
 have [b [Eq B]]:=proj1 (List.in_map_iff gate RFJointRightNonwriter.others x) (N.mem_to_list_in _ _ O).
 subst x. case Y:(is_zero (Store.acc (gate b) s));first reflexivity.
 have Test:=N.all_list_member _ _ _ _ (distinct f) B.
 rewrite E orFb in Test.
 have P:=RFJointRightNonwriterMask.from_gate snap (key f) (present f) X.
 have Q:=RFJointRightNonwriterMask.from_gate snap b B Y.
 have Width:size (padded (pattern_bits b))=32:=eqP (N.all_list_member _ _ _ _ RFJointRightOffRows.sizes B).
 have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _
    (elimT eqP (N.all_list_member _ _ _ _ RFJointRightOffRows.sizes (present f))) Width Test P.
 exact (False_ind _ ((elimT negP No) Q)).
Qed.
Definition compact f:=CSRPortPCPatternKind.CSRPortPCPatternKind.compressed f.
Lemma full_slice f:compact f=false ->
 pick (gate (key f)) None RFJointDestFull.first=Some (19,15) /\
 pick (gate (key f)) None RFJointRS2Mux.first=Some (24,20).
Proof. destruct f;move=> H;try discriminate H;split;vm_compute;reflexivity. Qed.
Lemma short_slice f:compact f=true -> CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 pick (gate (key f)) None RFJointDestPrime.first=Some (9,7).
Proof. destruct f;move=> H B;try discriminate H;try discriminate B;vm_compute;reflexivity. Qed.
Lemma standard f: is_zero (Store.acc 11610%num s)=false ->
 is_zero (Store.acc (gate (key f)) s)=false ->compact f=false ->
 Store.acc 26367%num s=extract 19 15 (Store.acc 19145%num s) /\
 Store.acc 50496%num s=extract 24 20 (Store.acc 19145%num s).
Proof.
 move=> Live On Wide. have [A B]:=full_slice f Wide.
 have /and4P [L _ _ _]:=RFJointDestinationPick.checked.
 have /andP [_ R2]:=RFJointRS2Mux.skeleton.
 split.
 - by rewrite (RFJointRS1Mux.actual snap Live)
    (route s _ (fun x G=>selected f x On (included x G)) 5 None RFJointDestFull.first L) A.
 by rewrite (RFJointRS2Mux.actual snap Live)
    (RFJointRS2Mux.route s _ (fun x=>selected f x On) 5 None RFJointRS2Mux.first R2) B.
Qed.
Import ForwardNodes.ForwardNodes CSRRead RFJointBits RFJointDestBits RFJointDestTrace RFJointDestPrime.
Lemma compact_read x:hit x (bin Bcat (num 2 [::true;false]) (ref 56156%num)) ->
 let ss0:=C.current_values state in
 is_zero (Store.acc 11610%num ss0)=false -> Store.acc x ss0=output ss0 3 (zeros 3) RFJointDestPrime.first++[::true;false].
Proof.
 cbn zeta. move=> H1 Live.
 have /andP[/andP[/andP[/andP[/andP[/andP[H First] G] A] Second] J] B]:=skeleton.
 have Seed:=raw snap _ _ _ _ H.
 have One:=calculate snap 3 75683%num _ first Seed First.
 rewrite first_uses_only_cuts in One.
 have M:=choose snap 3 75680%num 11610%num 75681%num None _ (zeros 3) G One Logic.eq_refl.
 have On:CSRRead.enabled (C.current_values state) 11610%num=true by rewrite /CSRRead.enabled Live.
 rewrite On in M.
 have Wire:=alias snap _ _ _ _ A M.
 exact (proj1 (proj2 (RFJointCompressedIndex.prime_src snap _ H1 _ Wire))).
Qed.
Lemma short f: is_zero (Store.acc 11610%num s)=false ->
 is_zero (Store.acc (RFJointSignature.gate (key f)) s)=false ->compact f=true -> CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 Store.acc (CSRPortPCDecisionInputs.left_id f) s=extract 9 7 (Store.acc 19145%num s)++[::true;false].
Proof.
 move=> Live On Small Branch.
 have H:hit (CSRPortPCDecisionInputs.left_id f) (bin Bcat (num 2 [::true;false]) (ref 56156%num)).
 { destruct f;try discriminate Small;try discriminate Branch;vm_compute;reflexivity. }
 have /and4P [_ _ L _]:=RFJointDestinationPick.checked.
 by rewrite (compact_read _ H Live)
    (RFJointDestinationPick.route s _ (fun x G=>selected f x On (included x G)) 3 None RFJointDestPrime.first L) (short_slice f Small Branch).
Qed.
End Run.
End CSRPortPCDecisionIndex.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations.

Import NutFixed.FixedNutCoreModel.
Import NutProof.ParameterizedRFTransitionCone NutProof.IndexedRegisterFrames NutProof.LoRFRegisterFacts NutProof.TLBRegisterProjection NutProof.X0ConnectionEquations.
Import NutFixed.UpdatedStatic.
Import NutFixed.CheckerRows NutFixed.CheckerWiring NutFixed.ForwardNodes NutFixed.DUTAdd64Cone.
Import NutProof.ValueFlowCertificates NutProof.LoExpressionFacts.
From NutProof Require Import ValueFlowTypedTargets TypeFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate RFPortForwardDecode.
Module CSRPortPCDecisionFields.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFCSRFormat RFForwardDecode.
Definition initial p := [::((pick p 85433%num 84048%num),(Fuint 4,from_nat 4 1))].
Lemma regctrl p :
 VT.check_typed_value_target (pick p 85455%num 84070%num) (Fuint 1) [::false] (V.run_value_flow (initial p) (controls p)) &&
 V.check_value_target (pick p 85728%num 84343%num) [::false] (V.run_value_flow (initial p) (controls p)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma kind2 p : V.check_value_target (pick p 85378%num 83992%num) [::false] (V.run_value_flow (initial p) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma select2 p : V.check_value_target (pick p 85726%num 84341%num) [::true] (V.run_value_flow (initial p) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma mid p:check_type_targets [::pick p 85734%num 84349%num] (Fuint 5) result.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma normal p:hit (pick p 85733%num 84348%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (ref (pick p 83858%num 83813%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma mux2 p:hit (pick p 85725%num 84340%num) (gate (ref (pick p 85479%num 84094%num)) (ref (pick p 85734%num 84349%num)) (ref (pick p 85733%num 84348%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs controls control path5.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem left p (small:bool) :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 1 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;~~small] ->
 Store.acc (pick p 3349%num 2921%num) s=[::false] /\
 Store.acc (pick p 3345%num 2913%num) s=(if small then C.fit (Fuint 5) (Store.acc (pick p 85737%num 84352%num) s) else extract 19 15 (Store.acc (pick p 83858%num 83813%num) s)).
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (initial p).
 { constructor;first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 have Eq:=equations snap _ (actual p).
 have /andP [X Y]:=regctrl p.
 have [TK K]:=VT.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] te s Facts Eq X.
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Y.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 p))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 have Lit:Store.acc (pick p 85479%num 84094%num) s=[::small] by rewrite V2;destruct small.

 have [_ S1]:=read snap _ _ (n85361 p) Logic.eq_refl.
 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (n85718 p))).
 have [TT T0]:=read snap _ _ (n85453 p) Logic.eq_refl.
 have [_ A1]:=read snap _ _ (n85357 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in A1.
 rewrite /gate T.value_mux !T.value_ref in T0.
 cbn [ref gate num E.type_of_fexpr] in S1,TT,T0,A1.
 rewrite TK K in S1.
 rewrite (alternative snap p) TR in TT T0.
 rewrite TT in A1. rewrite Z in A1.
 split.
 - rewrite (path_value snap _ _ _ _ (kind p)) S1.
   by case:(is_zero (Store.acc (pick p 85456%num 84071%num) s)).
 - rewrite (path_value snap _ _ _ _ (index p)) A1 T0 Lit R1.
   destruct small;cbn -[C.fit extract];rewrite ?zext0 ?T.fit_idempotent.
   + reflexivity.
   apply T.fit_at_width. by rewrite size_extract.
Qed.
Theorem right p (small:bool) :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 1 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;~~small] ->
 Store.acc (pick p 85378%num 83992%num) s=[::false] /\ Store.acc (pick p 85374%num 83988%num) s=(if small then C.fit (Fuint 5) (Store.acc (pick p 85734%num 84349%num) s) else extract 24 20 (Store.acc (pick p 83858%num 83813%num) s)).
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (initial p).
 { constructor;first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 have Eq:=equations snap _ (RFCSRFormat.valid p).
 split;first exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq (kind2 p)).
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq (select2 p).
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 p))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 have Lit:Store.acc (pick p 85479%num 84094%num) s=[::small] by rewrite V2;destruct small.

 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (normal p))).
 have [_ M]:=read snap _ _ (mux2 p) Logic.eq_refl.
 have [_ X]:=read snap _ _ (RFCSRImmediate.n85356 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref in M.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in X.
 cbn [ref gate num E.type_of_fexpr] in M,X.
 rewrite (types snap _ _ (mid p)) TR Lit R1 in M.
 rewrite (types snap _ _ (t85707 p)) Z M in X.
 rewrite X. destruct small;cbn -[C.fit extract];rewrite ?zext0 ?T.fit_idempotent.
 - reflexivity.
 apply T.fit_at_width. by rewrite size_extract.
Qed.
End Runtime.
End CSRPortPCDecisionFields.

From NutFixed Require Import RFPortJointCMRightArms RFPortJointCMRightSelector RFPortJointCMRightBus
 RFPortJointCRightTable RFPortJointCompressedRFTable RFPortJointCompressedRFArms RFPortJointCompressedRFBus
 RFPortJointCompressedRFSelector RFPortJointWBPrime RFPortCSRInputs.
Module CSRPortPCDecisionDecode.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFForwardDecode.
Import CSRPortPCTagTable CSRPortPCPattern.CSRPortPCPattern CSRPortPCPatternKind.CSRPortPCPatternKind.
Lemma cls f: branch f=true ->compressed f=true ->
 RFJointWBEvaluate.evaluate (query f) (literal_f f) RFJointCompressedRFTable.bottom RFJointCompressedRFTable.table=Some (from_nat 4 6) /\
 RFJointWBEvaluate.evaluate (query f) (literal_f f) RFJointCRightTable.bottom RFJointCRightTable.table=Some (from_nat 3 0).
Proof. destruct f;move=> B H;try discriminate B;try discriminate H;split;vm_compute;reflexivity. Qed.
Lemma arrow:hit 85734%num (ref 85735%num).
Proof. vm_compute;reflexivity. Qed.
Definition expect1 f word:=if compressed f then extract 9 7 word++[::true;false] else extract 19 15 word.
Definition expect2 f word:=if compressed f then zeros 5 else extract 24 20 word.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem packet {choices phase states st te} (snap:S.snapshot choices phase states st te) f:
 let s:=C.current_values st in
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 matches f (Store.acc 83858%num s) -> branch f=true ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=expect1 f (Store.acc 83858%num s) /\
 C.fit (Fuint 1) (Store.acc 3348%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3344%num s)=expect2 f (Store.acc 83858%num s).
Proof.
 move=> s Clear Hit Branch.
 have [Tag [Bits _]]:=CSRPortPCPatternKind.CSRPortPCPatternKind.actual snap f Clear Hit.
 rewrite Branch in Tag.
 have [K I]:=CSRPortPCDecisionFields.left snap true (compressed f) Tag Bits.
 have [L J]:=CSRPortPCDecisionFields.right snap true (compressed f) Tag Bits.
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=(if compressed f then C.fit (Fuint 5) (Store.acc 85737%num s) else extract 19 15 (Store.acc 83858%num s))) in I.
 change (Store.acc 85378%num s=[::false]) in L.
 change (Store.acc 85374%num s=(if compressed f then C.fit (Fuint 5) (Store.acc 85734%num s) else extract 24 20 (Store.acc 83858%num s))) in J.
 have R:=path_value snap _ _ _ _ (RFCSRInputs.rkind true).
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rsource true).
 change (Store.acc 3348%num s=C.fit (Fuint 1) (Store.acc 85378%num s)) in R.
 change (Store.acc 3344%num s=C.fit (Fuint 5) (Store.acc 85374%num s)) in A.
 rewrite K I R A L J /expect1 /expect2.
 split;first reflexivity.
 case Small:(compressed f);last first.
 { rewrite !T.fit_idempotent.
   split;first (apply T.fit_at_width;by rewrite size_extract).
   split;first reflexivity. apply T.fit_at_width. by rewrite size_extract. }
 have [Ctl1 Ctl2]:=cls f Branch Small.
 have Sz:size (query f)=64 by destruct f;reflexivity.
 have First:=RFJointCompressedRFTable.selected snap _ _ _ Sz Hit Ctl1.
 have Second:=RFJointCRightTable.selected snap _ _ _ Sz Hit Ctl2.
 have One:=RFJointCompressedRFArms.actual snap 6 (or_intror (or_intror (or_introl Logic.eq_refl))) First.
 have Two:=RFJointCMRightArms.actual snap 0 (or_introl Logic.eq_refl) Second.
 have [Ty Mid]:=read snap _ _ arrow Logic.eq_refl.
 rewrite /ref T.value_ref in Mid. cbn [E.type_of_fexpr] in Mid.
 change (TE.vtyp 85734%num te=TE.vtyp 85735%num te) in Ty.
 have Width:TE.vtyp 85734%num te=Fuint 5:=RFCSRFormat.types snap _ _ (CSRPortPCDecisionFields.mid true).
 rewrite -Ty Width Two in Mid.
 rewrite One Mid !T.fit_idempotent.
 split;last by split.
 change (C.fit (Fuint 5) (extract 9 7 (Store.acc 83858%num s)++[::true;false])=extract 9 7 (Store.acc 83858%num s)++[::true;false]).
 apply T.fit_at_width. by rewrite size_cat size_extract.
Qed.
End CSRPortPCDecisionDecode.
Module CSRPortPCDecisionIssue.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCPattern.CSRPortPCPattern CSRPortPCDecisionInputs CSRPortPCDecisionDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma normal f:CSRPortPCPatternKind.CSRPortPCPatternKind.compressed f=false ->
 left_id f= 26367%num /\ forall u, right_number f u=to_nat (Store.acc 50496%num u).
Proof. destruct f;move=> Full;try discriminate Full;by split. Qed.
Lemma prime f:CSRPortPCPatternKind.CSRPortPCPatternKind.compressed f=true -> CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 forall u,right_number f u=0.
Proof. destruct f;move=> Short B;try discriminate Short;try discriminate B;by move=> u. Qed.
Lemma trim (b:bits) (h l:nat):h+1<=32 -> extract h l (low 32 b)=extract h l b.
Proof. move=> Bound. by rewrite /extract (low_low _ Bound). Qed.
Theorem issue choices init start xs final u w x past op:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->Store.acc 8367%num x=zeros 3 ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->
 is_zero (Store.acc 75730%num u)=false ->
 CSRPortPCSlot.CSRPortPCSlot.row u=Some op ->
 CSRPortPCPatternKind.CSRPortPCPatternKind.branch op=true ->
 CSRPortPCDecisionInputs.issued op u past.
Proof.
 move=> Init Log Live Unit0 Fire Normal Row Branch.
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x. have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [at_issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have SnapU:=ActualEdgeSnapshot.snap uv.
 have No:=CSRPortPCOverride.CSRPortPCOverride.clean _ _ _ _ _ _ Old ltac:(by rewrite Unit0).
 have Clear:=No _ _ _ Issued Push Index.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
 change (Store.acc 19145%num (lane_store uv)=low 32 (Store.acc 83858%num (C.current_values st))) in Word.
 have On:=CSRPortPCSlot.CSRPortPCSlot.hit_row _ _ Row.
 have Hit:=CSRPortPCPattern.CSRPortPCPattern.lift SnapU op _ On Word.
 have [K [I [L J]]]:=CSRPortPCDecisionDecode.packet Snap op Clear Hit Branch.
 have FF:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Index _ _ Pre.
 have DD:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Index _ _ Pre.
 have K0:Store.acc 8503%num at_issue=[::false]:=Logic.eq_trans (FF RFPortForwardQueueRead.RFPortForwardQueueRead.Kind1) K.
 have L0:Store.acc 8502%num at_issue=[::false]:=Logic.eq_trans (DD CSRPortQueueRead.CSRPortQueueRead.SrcKind) L.
 have I0:Store.acc 8499%num at_issue=expect1 op (Store.acc 83858%num (C.current_values st)):=
   Logic.eq_trans (FF RFPortForwardQueueRead.RFPortForwardQueueRead.Src1) I.
 have J0:Store.acc 8498%num at_issue=expect2 op (Store.acc 83858%num (C.current_values st)):=
   Logic.eq_trans (DD CSRPortQueueRead.CSRPortQueueRead.RfSrc) J.
 have En:is_zero (Store.acc (RFJointSignature.gate (CSRPortPCDecisionIndex.key op)) (lane_store uv))=false.
 { rewrite (CSRPortPCDecisionIndex.mapped op Branch). exact (negbTE On). }
 exists at_issue. split;first exact Issued. split;first exact K0. split;first exact L0.
 rewrite I0 J0 /expect1 /expect2. case Short:(CSRPortPCPatternKind.CSRPortPCPatternKind.compressed op).
 - have Ref:=CSRPortPCDecisionIndex.short SnapU op Live En Short Branch.
   change (Store.acc (left_id op) (lane_store uv)=extract 9 7 (Store.acc 19145%num (lane_store uv))++[::true;false]) in Ref.
   split.
   + rewrite Word (trim _ 9 7 (Logic.eq_refl true)) in Ref.
     exact (f_equal to_nat (Logic.eq_sym Ref)).
   exact (Logic.eq_sym (prime op Short Branch (lane_store uv))).
 have [A B]:=normal op Short.
 have [Ref1 Ref2]:=CSRPortPCDecisionIndex.standard SnapU op Live En Short.
 change (Store.acc 26367%num (lane_store uv)=extract 19 15 (Store.acc 19145%num (lane_store uv))) in Ref1.
 change (Store.acc 50496%num (lane_store uv)=extract 24 20 (Store.acc 19145%num (lane_store uv))) in Ref2.
 rewrite A (B (lane_store uv)).
 rewrite Word (trim _ 19 15 (Logic.eq_refl true)) in Ref1.
 rewrite Word (trim _ 24 20 (Logic.eq_refl true)) in Ref2.
 exact (conj (f_equal to_nat (Logic.eq_sym Ref1)) (f_equal to_nat (Logic.eq_sym Ref2))).
Qed.
End CSRPortPCDecisionIssue.


From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct RFPortJointFlushLine PCPortReference EventPortCommitRegisters CSRPortCommitReady CSRPortResetWarm CSRPortPCFlush CSRPortPCPulse CSRPortPCResolved CSRPortPCAdjacency CSRPortPCResolved77 CSRPortPCResolvedViews CSRPortPCProtocol CSRPortPCEntry CSRPortPCRedirect.
From NutFixed Require Import CSRPortPCObserved CSRPortPCFuture.
From NutFixed Require Import CSRPortIFUReadyEven CSRPortPCObservedFuture.
From NutFixed Require Import CSRPortIFUFutureEven CSRPortIFUQueueEven CSRPortIFUJumpTarget CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortPCRegular CSRPortPCEpcRule CSRPortPCEpcTarget CSRPortPCEpcAnchor CSRPortPCTrapRule CSRPortPCTrapStored CSRPortPCTrapMatch CSRPortPCSumWidth CSRPortData CSRPortStored.
From NutFixed Require Import RFPortJoint CSRPortPCDestination CSRPortPCStride CSRPortPCIndirectDispatch CSRPortPCBlankLink CSRPortPCJumpObserved CSRPortPCJumpSources CSRPortPCBranch CSRPortIFUActualChoice CSRPortPCOffsetControl CSRPortPCFlowCases CSRPortPCPatternCodec CSRPortPCJumpLeft CSRPortPCPatternKind CSRPortPCUniqueImmediate CSRPortPCSlot CSRPortIFUExecUnit CSRPortPCOverride CSRPortPCWordValid CSRPortPCDirect CSRPortPCCompactDecode RFPortJointCycle CSRPortPCIndirect.
From NutFixed Require Import CSRPortPCWarm.
From NutFixed Require Import CSRPortPhysical CSRPortAnchors CSRPortTrapHistory CSRPortPCFetchSuffix EventPortSources.
Module CSRPortPCReturnChoice.
Import ForwardNodes.ForwardNodes CSRRead CSRPortPCDestination.CSRPortPCDestination CSRPortPCPattern.CSRPortPCPattern.
Definition ready s k:=match k with Supervisor=>enabled s 45344%num |_=>true end.
Lemma safe s n p q: (enabled s n=true -> ready s p) ->ready s q ->ready s (choose s n p q).
Proof. rewrite /enabled /choose. case:(is_zero _);first by []. by move=> P _;apply P. Qed.
Theorem actual s:ready s (route s).
Proof.
 have PHere:ready s Here by reflexivity.
 have POffset:ready s Offset by reflexivity.

 have PMachine:ready s Machine by reflexivity.
 pose g65261:=choose s 65265%num Offset Here.
 have Pg65261:ready s g65261:=safe s 65265%num Offset Here (fun _=>POffset) PHere.
 pose g65109:=choose s 65191%num g65261 Here.
 have Pg65109:ready s g65109:=safe s 65191%num g65261 Here (fun _=>Pg65261) PHere.
 pose g65110:=choose s 65116%num Indirect g65109.
 pose g65017:=choose s 65038%num g65110 g65109.
 have P65110:enabled s 65038%num=true ->ready s g65110.
 { move=> H. exact (safe s 65116%num Indirect g65109 (fun _=>Logic.eq_refl) Pg65109). }
 have Pg65017:ready s g65017:=safe s 65038%num g65110 g65109 (P65110) Pg65109.
 pose g65030:=choose s 65032%num Offset g65017.
 have Pg65030:ready s g65030:=safe s 65032%num Offset g65017 (fun _=>POffset) Pg65017.
 pose g65018:=choose s 65028%num g65030 g65017.
 have Pg65018:ready s g65018:=safe s 65028%num g65030 g65017 (fun _=>Pg65030) Pg65017.
 pose g64991:=choose s 65014%num g65018 g65017.
 have Pg64991:ready s g64991:=safe s 65014%num g65018 g65017 (fun _=>Pg65018) Pg65017.
 pose g65006:=choose s 65008%num Offset g64991.
 have Pg65006:ready s g65006:=safe s 65008%num Offset g64991 (fun _=>POffset) Pg64991.
 pose g64992:=choose s 65004%num g65006 g64991.
 have Pg64992:ready s g64992:=safe s 65004%num g65006 g64991 (fun _=>Pg65006) Pg64991.
 pose g64965:=choose s 64988%num g64992 g64991.
 have Pg64965:ready s g64965:=safe s 64988%num g64992 g64991 (fun _=>Pg64992) Pg64991.
 pose g64980:=choose s 64982%num Offset g64965.
 have Pg64980:ready s g64980:=safe s 64982%num Offset g64965 (fun _=>POffset) Pg64965.
 pose g64966:=choose s 64978%num g64980 g64965.
 have Pg64966:ready s g64966:=safe s 64978%num g64980 g64965 (fun _=>Pg64980) Pg64965.
 pose g64939:=choose s 64962%num g64966 g64965.
 have Pg64939:ready s g64939:=safe s 64962%num g64966 g64965 (fun _=>Pg64966) Pg64965.
 pose g64954:=choose s 64956%num Offset g64939.
 have Pg64954:ready s g64954:=safe s 64956%num Offset g64939 (fun _=>POffset) Pg64939.
 pose g64940:=choose s 64952%num g64954 g64939.
 have Pg64940:ready s g64940:=safe s 64952%num g64954 g64939 (fun _=>Pg64954) Pg64939.
 pose g64913:=choose s 64936%num g64940 g64939.
 have Pg64913:ready s g64913:=safe s 64936%num g64940 g64939 (fun _=>Pg64940) Pg64939.
 pose g64928:=choose s 64930%num Offset g64913.
 have Pg64928:ready s g64928:=safe s 64930%num Offset g64913 (fun _=>POffset) Pg64913.
 pose g64914:=choose s 64926%num g64928 g64913.
 have Pg64914:ready s g64914:=safe s 64926%num g64928 g64913 (fun _=>Pg64928) Pg64913.
 pose g64887:=choose s 64910%num g64914 g64913.
 have Pg64887:ready s g64887:=safe s 64910%num g64914 g64913 (fun _=>Pg64914) Pg64913.
 pose g64902:=choose s 64904%num Offset g64887.
 have Pg64902:ready s g64902:=safe s 64904%num Offset g64887 (fun _=>POffset) Pg64887.
 pose g64888:=choose s 64900%num g64902 g64887.
 have Pg64888:ready s g64888:=safe s 64900%num g64902 g64887 (fun _=>Pg64902) Pg64887.
 pose g56273:=choose s 64884%num g64888 g64887.
 have Pg56273:ready s g56273:=safe s 64884%num g64888 g64887 (fun _=>Pg64888) Pg64887.
 pose g56258:=choose s 56275%num Offset g56273.
 have Pg56258:ready s g56258:=safe s 56275%num Offset g56273 (fun _=>POffset) Pg56273.
 pose g56239:=choose s 56254%num Offset g56258.
 have Pg56239:ready s g56239:=safe s 56254%num Offset g56258 (fun _=>POffset) Pg56258.
 pose g56223:=choose s 56241%num Jump g56239.
 have Pg56223:ready s g56223:=safe s 56241%num Jump g56239 (fun H=>Logic.eq_refl) Pg56239.
 pose g56161:=choose s 56219%num Call g56223.
 have Pg56161:ready s g56161:=safe s 56219%num Call g56223 (fun H=>Logic.eq_refl) Pg56223.
 pose g56162:=choose s 56178%num Offset g56161.
 have Pg56162:ready s g56162:=safe s 56178%num Offset g56161 (fun _=>POffset) Pg56161.
 pose g56104:=choose s 56163%num g56162 g56161.
 have Pg56104:ready s g56104:=safe s 56163%num g56162 g56161 (fun _=>Pg56162) Pg56161.
 pose g56105:=choose s 56121%num Offset g56104.
 have Pg56105:ready s g56105:=safe s 56121%num Offset g56104 (fun _=>POffset) Pg56104.
 pose g45342:=choose s 56106%num g56105 g56104.
 have Pg45342:ready s g45342:=safe s 56106%num g56105 g56104 (fun _=>Pg56105) Pg56104.
 pose g45343:=choose s 45354%num g45342 Supervisor.
 have Pg45343:enabled s 45344%num=true ->ready s g45343.
 { move=> H. exact (safe s 45354%num g45342 Supervisor (fun _=>Pg45342) H). }
 pose g45113:=choose s 45344%num g45343 g45342.
 have Pg45113:ready s g45113:=safe s 45344%num g45343 g45342 Pg45343 Pg45342.
 pose g45114:=choose s 45128%num Machine g45113.
 have Pg45114:ready s g45114:=safe s 45128%num Machine g45113 (fun _=>PMachine) Pg45113.
 pose g19528:=choose s 45115%num g45114 g45113.
 have Pg19528:ready s g19528:=safe s 45115%num g45114 g45113 (fun _=>Pg45114) Pg45113.
 exact Pg19528.
Qed.
End CSRPortPCReturnChoice.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import TLBExecution RFPortObservation RFPortProduct RFPortJointPCFetch
 DUTFrontendPipelineHistory FrontendPCTransport CSRPortPCBrIdxStore CSRPortPCBrIdxCapture.
From NutFixed Require Import CSRPortPCRegisters CSRPortPCCapture RFPortCSRHistory
 CSRPortPCForecast CSRPortPCForecastTransport CSRPortPCBrIdxFront.
From NutFixed Require Import RFPortJointPCOrigin CSRPortPCBrIdxHistory CSRPortPCBrIdxFields
 CSRPortPCPredFields CSRPortIFUIndexReplay CSRPortIFUIndexSource CSRPortPCIBFPorts
 CSRPortPCIBFForecast CSRPortIFUBranchAdvance EventPortSignals ActualEdgeSnapshot.
From NutFixed Require Import CSRPortPCReadyOrigin CSRPortPCBrIdxLink.
Module PCForwardMarker.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortIFUIndexSource.CSRPortIFUIndexSource.
Import CSRPortPCBrIdxLink.CSRPortPCBrIdxLink.
Lemma marker (a b:bits):
 lsb (C.fit (Fuint 4) [::~~(a==b);false;false;false])=false <-> a=b.
Proof.
 change (~~(a==b)=false <-> a=b). split.
 - move=> H0. have G:=negbT H0. rewrite negbK in G. exact (elimT eqP G).
 by move=> ->;rewrite eqxx.
Qed.
Theorem match_marker choices init start xs final x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (x::past) ->
 is_zero (Store.acc 7680%num x)=false ->
 size (Store.acc 8406%num x)= 39 /\
 (lsb (Store.acc 76079%num x)=false <->
 Store.acc 8406%num x=CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential x).
Proof.
 move=> Init Log NZ.
 have [issue [f [pkt [n [src [[Sel [Push [Pos [pre [post [Eq At]]]]]] [PC Inst]]]]]]]:=
   CSRPortPCReadyOrigin.CSRPortPCReadyOrigin.actual _ _ _ _ _ _ _ Init Log NZ.
 have [prefix [prev [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst x.
 have [B P]:=CSRPortPCBrIdxHistory.CSRPortPCBrIdxHistory.history _ _ _ _ Sel _ _ _ _ _ w Tail.
 have Q:=PCBrIdxFields.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Tail.
 have H:=PCPredFields.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Tail.
 change (Store.acc 8944%num issue=C.fit (Fuint 4) (Store.acc 3354%num pkt)) in Q.
 change (Store.acc 8976%num issue=C.fit (Fuint 39) (Store.acc 3386%num pkt)) in H.
 subst past.
 have [I J]:=CSRPortPCBrIdxHistory.CSRPortPCBrIdxHistory.intake _ _ _ post pkt _ _ At _ _ Tail.
 have [A [W [PN Here]]]:=seen _ _ _ post pkt _ _ At _ _ Tail.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have Field:=path_value Snap _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have Addr:=path_value Snap _ _ _ _ p8407.
 unfold lane_store in PC, Inst.
 rewrite Field in Inst.
 rewrite PC !fit_idempotent in Addr.
 split;first by rewrite P fit_uint_low size_low.
 rewrite Q I A !fit_idempotent in B.
 rewrite H J !fit_idempotent in P.
 rewrite B P /CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential
  /CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small /lane_store Inst W Addr.
 unfold CSRPortPCIBFPorts.CSRPortPCIBFPorts.put in PN,Here |- *.
 rewrite !PN !Here /expect /short /hit /CSRPortPCIBFPorts.CSRPortPCIBFPorts.put.
 case:(extract 1 0 (Store.acc 86768%num src)!=[::true;true]); apply marker.
Qed.
End PCForwardMarker.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchSteps CSRPortPCIBFForecast CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUBranchAdvance EventPortSignals EventPortDelay PCPortReference.
From NutFixed Require Import CSRPortPCResolved CSRPortPCResolvedViews CSRPortPCSumWidth CSRPortPCActualSize
 RFPortObservation CSRPortPCProtocol CSRPortPCBrIdxLink CSRPortPCBrIdxActual CSRPortIFUActualChoice
 CSRPortPCRedirect CSRPortPCObserved.
From NutFixed Require Import CSRPortPCPulse CSRPortPCSequential CSRPortPCReadyLink RFPortProduct CSRPortIFUBranchDecision.
From NutFixed Require Import CSRPortPCFixed.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import CSRPortData PCPortTypes RFPortJointImmWidths RFPortJointImmValue.
From NutFixed Require CSRPortParity CSRPortPCParity CSRPortBranchTypes CSRPortBranchSum CSRPortAlignSum.
From NutFixed Require Import CSRPortPCDestination.
Module PCReferenceMux.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData.

Definition loc:=[::37863;37903;38012;38056;38096;38100;38112;38118;38122;38132;38138;38142;38152;38158;38162;38172;38178;38182;38192;38198;38202;38212;48132;48149;48163;48179;48226;48234;48278;48286;59485;59492;59754;59761;85317;85318;85319;85320;85321;85322;85323;85324;85325].
Definition ops:=[::lo_module_0_stmt_37863;lo_module_0_stmt_37903;lo_module_0_stmt_38012;lo_module_0_stmt_38056;lo_module_0_stmt_38096;lo_module_0_stmt_38100;lo_module_0_stmt_38112;lo_module_0_stmt_38118;lo_module_0_stmt_38122;lo_module_0_stmt_38132;lo_module_0_stmt_38138;lo_module_0_stmt_38142;lo_module_0_stmt_38152;lo_module_0_stmt_38158;lo_module_0_stmt_38162;lo_module_0_stmt_38172;lo_module_0_stmt_38178;lo_module_0_stmt_38182;lo_module_0_stmt_38192;lo_module_0_stmt_38198;lo_module_0_stmt_38202;lo_module_0_stmt_38212;lo_module_0_stmt_48132;lo_module_0_stmt_48149;lo_module_0_stmt_48163;lo_module_0_stmt_48179;lo_module_0_stmt_48226;lo_module_0_stmt_48234;lo_module_0_stmt_48278;lo_module_0_stmt_48286;lo_module_0_stmt_59485;lo_module_0_stmt_59492;lo_module_0_stmt_59754;lo_module_0_stmt_59761;lo_module_0_stmt_85317;lo_module_0_stmt_85318;lo_module_0_stmt_85319;lo_module_0_stmt_85320;lo_module_0_stmt_85321;lo_module_0_stmt_85322;lo_module_0_stmt_85323;lo_module_0_stmt_85324;lo_module_0_stmt_85325].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.

Import CSRPortPCDestination.CSRPortPCDestination.
Definition moves k:=match k with Here=>false | _=>true end.
Section Snapshot.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Definition carries (e:fexpr VarOrder.T) k:=
 LoFirrtl.type_of_fexpr e te=Fuint 1 /\ C.value e s te=[::moves k].
Lemma lit k:carries (@Econst VarOrder.T (Fuint 1) [::moves k]) k.
Proof. by destruct k;split. Qed.
Lemma mux n c a b p q:
 List.In (@Snode VarOrder.T n (@Emux VarOrder.T (@Eref VarOrder.T c) a b)) ops ->
 LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T (@Eref VarOrder.T c) a b)=true ->
 carries a p -> carries b q -> carries (@Eref VarOrder.T n) (choose s c p q).
Proof.
 move=> Present Free [A X] [B Y].
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ Present)) Free.
 rewrite value_mux value_ref X Y in V.
 change (TE.vtyp n te=LoFirrtl.type_of_fexpr (@Emux VarOrder.T (@Eref VarOrder.T c) a b) te) in T.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite A B in T V.
 split;first exact T. rewrite value_ref V /choose.
 by case:(is_zero (Store.acc c s));case:(moves p);case:(moves q).
Qed.
Theorem selected:
 is_zero (Store.acc 11610%num s)=false ->
 is_zero (Store.acc 19315%num s)=true ->
 is_zero (Store.acc 19530%num s)=moves (route s).
Proof.
 move=> Live Clean.
 pose dag65262:=choose s 65265%num Offset Here.
 have H65262:carries (@Eref VarOrder.T 65262%num) dag65262:=mux 65262%num 65265%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false]) Offset Here ltac:(do 0 right;by left) Logic.eq_refl (lit Offset) (lit Here).
 pose dag65111:=choose s 65191%num dag65262 Here.
 have H65111:carries (@Eref VarOrder.T 65111%num) dag65111:=mux 65111%num 65191%num (@Eref VarOrder.T (65262%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) dag65262 Here ltac:(do 1 right;by left) Logic.eq_refl H65262 (lit Here).
 pose dag65112:=choose s 65116%num Indirect dag65111.
 have H65112:carries (@Eref VarOrder.T 65112%num) dag65112:=mux 65112%num 65116%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65111%num)) Indirect dag65111 ltac:(do 2 right;by left) Logic.eq_refl (lit Indirect) H65111.
 pose dag65019:=choose s 65038%num dag65112 dag65111.
 have H65019:carries (@Eref VarOrder.T 65019%num) dag65019:=mux 65019%num 65038%num (@Eref VarOrder.T (65112%num)) (@Eref VarOrder.T (65111%num)) dag65112 dag65111 ltac:(do 3 right;by left) Logic.eq_refl H65112 H65111.
 pose dag65031:=choose s 65032%num Offset dag65019.
 have H65031:carries (@Eref VarOrder.T 65031%num) dag65031:=mux 65031%num 65032%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65019%num)) Offset dag65019 ltac:(do 4 right;by left) Logic.eq_refl (lit Offset) H65019.
 pose dag65020:=choose s 65028%num dag65031 dag65019.
 have H65020:carries (@Eref VarOrder.T 65020%num) dag65020:=mux 65020%num 65028%num (@Eref VarOrder.T (65031%num)) (@Eref VarOrder.T (65019%num)) dag65031 dag65019 ltac:(do 5 right;by left) Logic.eq_refl H65031 H65019.
 pose dag64993:=choose s 65014%num dag65020 dag65019.
 have H64993:carries (@Eref VarOrder.T 64993%num) dag64993:=mux 64993%num 65014%num (@Eref VarOrder.T (65020%num)) (@Eref VarOrder.T (65019%num)) dag65020 dag65019 ltac:(do 6 right;by left) Logic.eq_refl H65020 H65019.
 pose dag65007:=choose s 65008%num Offset dag64993.
 have H65007:carries (@Eref VarOrder.T 65007%num) dag65007:=mux 65007%num 65008%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64993%num)) Offset dag64993 ltac:(do 7 right;by left) Logic.eq_refl (lit Offset) H64993.
 pose dag64994:=choose s 65004%num dag65007 dag64993.
 have H64994:carries (@Eref VarOrder.T 64994%num) dag64994:=mux 64994%num 65004%num (@Eref VarOrder.T (65007%num)) (@Eref VarOrder.T (64993%num)) dag65007 dag64993 ltac:(do 8 right;by left) Logic.eq_refl H65007 H64993.
 pose dag64967:=choose s 64988%num dag64994 dag64993.
 have H64967:carries (@Eref VarOrder.T 64967%num) dag64967:=mux 64967%num 64988%num (@Eref VarOrder.T (64994%num)) (@Eref VarOrder.T (64993%num)) dag64994 dag64993 ltac:(do 9 right;by left) Logic.eq_refl H64994 H64993.
 pose dag64981:=choose s 64982%num Offset dag64967.
 have H64981:carries (@Eref VarOrder.T 64981%num) dag64981:=mux 64981%num 64982%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64967%num)) Offset dag64967 ltac:(do 10 right;by left) Logic.eq_refl (lit Offset) H64967.
 pose dag64968:=choose s 64978%num dag64981 dag64967.
 have H64968:carries (@Eref VarOrder.T 64968%num) dag64968:=mux 64968%num 64978%num (@Eref VarOrder.T (64981%num)) (@Eref VarOrder.T (64967%num)) dag64981 dag64967 ltac:(do 11 right;by left) Logic.eq_refl H64981 H64967.
 pose dag64941:=choose s 64962%num dag64968 dag64967.
 have H64941:carries (@Eref VarOrder.T 64941%num) dag64941:=mux 64941%num 64962%num (@Eref VarOrder.T (64968%num)) (@Eref VarOrder.T (64967%num)) dag64968 dag64967 ltac:(do 12 right;by left) Logic.eq_refl H64968 H64967.
 pose dag64955:=choose s 64956%num Offset dag64941.
 have H64955:carries (@Eref VarOrder.T 64955%num) dag64955:=mux 64955%num 64956%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64941%num)) Offset dag64941 ltac:(do 13 right;by left) Logic.eq_refl (lit Offset) H64941.
 pose dag64942:=choose s 64952%num dag64955 dag64941.
 have H64942:carries (@Eref VarOrder.T 64942%num) dag64942:=mux 64942%num 64952%num (@Eref VarOrder.T (64955%num)) (@Eref VarOrder.T (64941%num)) dag64955 dag64941 ltac:(do 14 right;by left) Logic.eq_refl H64955 H64941.
 pose dag64915:=choose s 64936%num dag64942 dag64941.
 have H64915:carries (@Eref VarOrder.T 64915%num) dag64915:=mux 64915%num 64936%num (@Eref VarOrder.T (64942%num)) (@Eref VarOrder.T (64941%num)) dag64942 dag64941 ltac:(do 15 right;by left) Logic.eq_refl H64942 H64941.
 pose dag64929:=choose s 64930%num Offset dag64915.
 have H64929:carries (@Eref VarOrder.T 64929%num) dag64929:=mux 64929%num 64930%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64915%num)) Offset dag64915 ltac:(do 16 right;by left) Logic.eq_refl (lit Offset) H64915.
 pose dag64916:=choose s 64926%num dag64929 dag64915.
 have H64916:carries (@Eref VarOrder.T 64916%num) dag64916:=mux 64916%num 64926%num (@Eref VarOrder.T (64929%num)) (@Eref VarOrder.T (64915%num)) dag64929 dag64915 ltac:(do 17 right;by left) Logic.eq_refl H64929 H64915.
 pose dag64889:=choose s 64910%num dag64916 dag64915.
 have H64889:carries (@Eref VarOrder.T 64889%num) dag64889:=mux 64889%num 64910%num (@Eref VarOrder.T (64916%num)) (@Eref VarOrder.T (64915%num)) dag64916 dag64915 ltac:(do 18 right;by left) Logic.eq_refl H64916 H64915.
 pose dag64903:=choose s 64904%num Offset dag64889.
 have H64903:carries (@Eref VarOrder.T 64903%num) dag64903:=mux 64903%num 64904%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64889%num)) Offset dag64889 ltac:(do 19 right;by left) Logic.eq_refl (lit Offset) H64889.
 pose dag64890:=choose s 64900%num dag64903 dag64889.
 have H64890:carries (@Eref VarOrder.T 64890%num) dag64890:=mux 64890%num 64900%num (@Eref VarOrder.T (64903%num)) (@Eref VarOrder.T (64889%num)) dag64903 dag64889 ltac:(do 20 right;by left) Logic.eq_refl H64903 H64889.
 pose dag56276:=choose s 64884%num dag64890 dag64889.
 have H56276:carries (@Eref VarOrder.T 56276%num) dag56276:=mux 56276%num 64884%num (@Eref VarOrder.T (64890%num)) (@Eref VarOrder.T (64889%num)) dag64890 dag64889 ltac:(do 21 right;by left) Logic.eq_refl H64890 H64889.
 pose dag56260:=choose s 56275%num Offset dag56276.
 have H56260:carries (@Eref VarOrder.T 56260%num) dag56260:=mux 56260%num 56275%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56276%num)) Offset dag56276 ltac:(do 22 right;by left) Logic.eq_refl (lit Offset) H56276.
 pose dag56242:=choose s 56254%num Offset dag56260.
 have H56242:carries (@Eref VarOrder.T 56242%num) dag56242:=mux 56242%num 56254%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56260%num)) Offset dag56260 ltac:(do 23 right;by left) Logic.eq_refl (lit Offset) H56260.
 pose dag56225:=choose s 56241%num Jump dag56242.
 have H56225:carries (@Eref VarOrder.T 56225%num) dag56225:=mux 56225%num 56241%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56242%num)) Jump dag56242 ltac:(do 24 right;by left) Logic.eq_refl (lit Jump) H56242.
 pose dag56164:=choose s 56219%num Call dag56225.
 have H56164:carries (@Eref VarOrder.T 56164%num) dag56164:=mux 56164%num 56219%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56225%num)) Call dag56225 ltac:(do 25 right;by left) Logic.eq_refl (lit Call) H56225.
 pose dag56165:=choose s 56178%num Offset dag56164.
 have H56165:carries (@Eref VarOrder.T 56165%num) dag56165:=mux 56165%num 56178%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56164%num)) Offset dag56164 ltac:(do 26 right;by left) Logic.eq_refl (lit Offset) H56164.
 pose dag56107:=choose s 56163%num dag56165 dag56164.
 have H56107:carries (@Eref VarOrder.T 56107%num) dag56107:=mux 56107%num 56163%num (@Eref VarOrder.T (56165%num)) (@Eref VarOrder.T (56164%num)) dag56165 dag56164 ltac:(do 27 right;by left) Logic.eq_refl H56165 H56164.
 pose dag56108:=choose s 56121%num Offset dag56107.
 have H56108:carries (@Eref VarOrder.T 56108%num) dag56108:=mux 56108%num 56121%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56107%num)) Offset dag56107 ltac:(do 28 right;by left) Logic.eq_refl (lit Offset) H56107.
 pose dag45345:=choose s 56106%num dag56108 dag56107.
 have H45345:carries (@Eref VarOrder.T 45345%num) dag45345:=mux 45345%num 56106%num (@Eref VarOrder.T (56108%num)) (@Eref VarOrder.T (56107%num)) dag56108 dag56107 ltac:(do 29 right;by left) Logic.eq_refl H56108 H56107.
 pose dag45346:=choose s 45354%num dag45345 Supervisor.
 have H45346:carries (@Eref VarOrder.T 45346%num) dag45346:=mux 45346%num 45354%num (@Eref VarOrder.T (45345%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) dag45345 Supervisor ltac:(do 30 right;by left) Logic.eq_refl H45345 (lit Supervisor).
 pose dag45116:=choose s 45344%num dag45346 dag45345.
 have H45116:carries (@Eref VarOrder.T 45116%num) dag45116:=mux 45116%num 45344%num (@Eref VarOrder.T (45346%num)) (@Eref VarOrder.T (45345%num)) dag45346 dag45345 ltac:(do 31 right;by left) Logic.eq_refl H45346 H45345.
 pose dag45117:=choose s 45128%num Machine dag45116.
 have H45117:carries (@Eref VarOrder.T 45117%num) dag45117:=mux 45117%num 45128%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45116%num)) Machine dag45116 ltac:(do 32 right;by left) Logic.eq_refl (lit Machine) H45116.
 pose dag19538:=route s.
 have H19538:carries (@Eref VarOrder.T 19538%num) dag19538:=mux 19538%num 45115%num (@Eref VarOrder.T (45117%num)) (@Eref VarOrder.T (45116%num)) dag45117 dag45116 ltac:(do 33 right;by left) Logic.eq_refl H45117 H45116.
 pose dag19543:=choose s 19455%num Offset dag19538.
 have H19543:carries (@Eref VarOrder.T 19543%num) dag19543:=mux 19543%num 19455%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19538%num)) Offset dag19538 ltac:(do 34 right;by left) Logic.eq_refl (lit Offset) H19538.
 pose dag19541:=choose s 19449%num Offset dag19543.
 have H19541:carries (@Eref VarOrder.T 19541%num) dag19541:=mux 19541%num 19449%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19543%num)) Offset dag19543 ltac:(do 35 right;by left) Logic.eq_refl (lit Offset) H19543.
 pose dag19542:=choose s 19334%num Offset dag19538.
 have H19542:carries (@Eref VarOrder.T 19542%num) dag19542:=mux 19542%num 19334%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19538%num)) Offset dag19538 ltac:(do 36 right;by left) Logic.eq_refl (lit Offset) H19538.
 pose dag19540:=choose s 19328%num Offset dag19542.
 have H19540:carries (@Eref VarOrder.T 19540%num) dag19540:=mux 19540%num 19328%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19542%num)) Offset dag19542 ltac:(do 37 right;by left) Logic.eq_refl (lit Offset) H19542.
 pose dag19539:=choose s 19320%num dag19541 dag19540.
 have H19539:carries (@Eref VarOrder.T 19539%num) dag19539:=mux 19539%num 19320%num (@Eref VarOrder.T (19541%num)) (@Eref VarOrder.T (19540%num)) dag19541 dag19540 ltac:(do 38 right;by left) Logic.eq_refl H19541 H19540.
 pose dag19537:=choose s 19315%num dag19539 dag19538.
 have H19537:carries (@Eref VarOrder.T 19537%num) dag19537:=mux 19537%num 19315%num (@Eref VarOrder.T (19539%num)) (@Eref VarOrder.T (19538%num)) dag19539 dag19538 ltac:(do 39 right;by left) Logic.eq_refl H19539 H19538.
 pose dag19536:=choose s 11610%num dag19537 Here.
 have H19536:carries (@Eref VarOrder.T 19536%num) dag19536:=mux 19536%num 11610%num (@Eref VarOrder.T (19537%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) dag19537 Here ltac:(do 40 right;by left) Logic.eq_refl H19537 (lit Here).
 have [T36 V36]:=H19536.
 pose exc:=choose s 19320%num
  (choose s 19449%num Offset (choose s 19455%num Offset (route s)))
  (choose s 19328%num Offset (choose s 19334%num Offset (route s))).
 change (TE.vtyp 19536%num te=Fuint 1) in T36.
 change (Store.acc 19536%num s=
  [::moves (choose s 11610%num (choose s 19315%num exc (route s)) Here)]) in V36.
 have U:Store.acc 19536%num s=[::moves (route s)].
 { rewrite V36. rewrite /choose Live Clean. reflexivity. }
 have [T35 V35]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (member lo_module_0_stmt_85324 ltac:(do 41 right;by left))) Logic.eq_refl.
 rewrite value_ref in V35. cbn [LoFirrtl.type_of_fexpr] in T35,V35.
 rewrite T36 in T35 V35.
 have [T30 V30]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (member lo_module_0_stmt_85325 ltac:(do 42 right;by left))) Logic.eq_refl.
 change (TE.vtyp 19535%num te=Fuint 1) in T35.
 rewrite value_binary value_ref value_literal in V30.
 cbn [LoFirrtl.type_of_fexpr] in V30. rewrite T35 in V30.
 by rewrite V30 V35 U;case:(moves (route s)).
Qed.
End Snapshot.
End PCReferenceMux.

Module PCForwardRange.
Import CSRPortPCDestination.CSRPortPCDestination.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Import CSRPortPCSequential.CSRPortPCSequential RFObservation.
Definition path (x u:Store.t):=
 is_zero (Store.acc 75730%num u)=false /\
 is_zero (Store.acc 19315%num u)=true /\ CSRPortPCDestination.CSRPortPCDestination.route u=Here /\
 flag x 76463%num=false /\ is_zero (Store.acc 78351%num x)=true /\
 is_zero (Store.acc 77895%num x)=true /\ is_zero (Store.acc 78459%num x)=true /\
 (flag x 76119%num && flag x 80852%num)=false.
Definition allowed x u:=canonical (advance u) /\ lsb (Store.acc 76079%num x)=false.
Lemma reduce {choices phase states st te} (snap:S.snapshot choices phase states st te) x:
 let u:=C.current_values st in
 is_zero (Store.acc 11610%num u)=false ->path x u ->allowed x u ->
 CSRPortPCStride.CSRPortPCStride.regular x u /\ CSRPortPCStride.CSRPortPCStride.compatible x u.
Proof.
 move=> u Live [Normal [Clean [Here0 [NoF [NoS [NoT [NoR Idle]]]]]]] [Canon Clear].
 have Seq:is_zero (Store.acc 19530%num u)=false.
 { have E:=PCReferenceMux.selected snap Live Clean. unfold u in Here0. by rewrite Here0 in E. }
 split.
 - refine (conj Clean (conj Seq (or_introl (conj NoF (conj NoS (conj NoT (conj NoR _))))))).
   by rewrite Idle.
 split;first exact Canon.
 rewrite /CSRPortPCStride.CSRPortPCStride.four /CSRPortPCFixed.CSRPortPCFixed.four NoF NoS /=.
 by rewrite Normal;move=> Bad;discriminate Bad.
Qed.
Theorem actual choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->ordered (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->path x u ->
 (CSRPortPCObserved.CSRPortPCObserved.step x u <-> allowed x u).
Proof.
 move=> Init Log Prior Live Fire [Normal [Clean [Here0 [NoF [NoS [NoT [NoR Idle]]]]]]].
 have A:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Prior).
 have [p [prev [i [uv [Tail [U _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [Old [W _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.

 have [r [earlier [k [xv [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst u w x.
 have NZ:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have Seq:is_zero (Store.acc 19530%num (lane_store uv))=false.
 { have E:=PCReferenceMux.selected (ActualEdgeSnapshot.snap uv) Live Clean.
   change (is_zero (Store.acc 19530%num (lane_store uv))=PCReferenceMux.moves (CSRPortPCDestination.CSRPortPCDestination.route (lane_store uv))) in E.
   by rewrite Here0 in E. }
 have [Width Marker]:=PCForwardMarker.match_marker _ _ _ _ _ _ _ Init Old NZ.
 have Target:=CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual xv.
 change (CSRPortPCRedirect.CSRPortPCRedirect.execute (lane_store xv)=pc (address (lane_store xv))) in Target.
 rewrite /address NoF NoS NoT NoR /alu Idle in Target.
 have Align:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv Live.
 have Size:=CSRPortPCActualSize.CSRPortPCActualSize.actual xv wv uv Live Normal.
 have Word:=path_value (ActualEdgeSnapshot.snap xv) _ _ _ _ p76112.
 have Ref:Store.acc 19147%num (lane_store uv)=pc (put (Store.acc 8407%num (lane_store xv))).
 { rewrite A /CSRPortPCResolved.CSRPortPCResolved.head Align. unfold lane_store. by rewrite Word. }
 have L:size (put (Store.acc 8407%num (lane_store xv)))= 39 by rewrite /put fit_uint_low size_low.
 have Eq:low 39 (advance (lane_store uv))=sequential (lane_store xv).
 { rewrite /advance Ref (increment _ _ _ L Size) /sequential /CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc.
   unfold put. rewrite [C.fit (Fuint 39) (L.addB_ext _ _)]fit_uint_low.
   by case:(small (lane_store xv)). }
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Clean Seq Target.
 change (advance (lane_store uv)=pc (Store.acc 8406%num (lane_store xv)) <-> allowed (lane_store xv) (lane_store uv)).
 rewrite (same _ _ Width) Eq /allowed Marker. split.
 - by move=> [C0 E0];split;[exact C0|exact (Logic.eq_sym E0)].
 by move=> [C0 E0];split;[exact C0|exact (Logic.eq_sym E0)].
Qed.
End PCForwardRange.


From NutFixed Require Import CSRPortDelegation CSRPortModeConditions CSRPortTrapPulse
 CSRPortPhysical CSRPortStored CSRPortEventPacked CSRPortEventTrace CSRPortTrapDestination
 CSRPortData EventPortVector EventPortSources EventPortCommit ActualEdgeSnapshot.
From NutFixed Require Import CSRPortIFUTrapOwner CSRPortEventPacket CSRPortPCOverrideClean
 CSRPortDecoderFault CSRPortIFUIntrFlags.
Module PCTrapDelivery.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortDelegation.CSRPortDelegation
 CSRPortEventTrace.CSRPortEventTrace CSRPortEventPacked.CSRPortEventPacked
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition outgoing x past:=ex x (origin past).
Definition events x past:=
 (Store.acc 8367%num x=from_nat 3 3 -> silent (origin past)) /\ raised (outgoing x past)=true.
Lemma silence {choices init start prefix past phase older sample states}
 (v:edge_view choices phase older sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start prefix older past ->
 (Store.acc 8367%num (lane_store v)=from_nat 3 3 -> silent (origin past)) ->
 silent (origin past).
Proof.
 move=> Init Pre Fallback.
 case Unit:(Store.acc 8367%num (lane_store v)==from_nat 3 3).
 - exact (Fallback (eqP Unit)).
 case Origin:(origin past)=>[[pkt slot]|];last exact I.
 have Route:=CSRPortIFUTrapOwner.CSRPortIFUTrapOwner.source _ _ _ _ _ _ Init Pre _ _ _ v pkt slot Origin.
 have [ph [st [te [ss [Snap Eq]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Pre Origin.
 subst pkt. rewrite Route in Unit.
 have Clean:=CSRPortPCOverrideClean.CSRPortPCOverrideClean.ordinary Snap slot ltac:(by move=> H;rewrite H eqxx in Unit).
 have Off:=proj2 (CSRPortDecoderFault.CSRPortDecoderFault.normal Snap slot Clean).
 exact (proj1 (CSRPortIFUIntrFlags.CSRPortIFUIntrFlags.silent Snap slot Off)).
Qed.
Definition grant x z past phase s0 s1:=
 Store.acc 76658%num x=Store.acc 19164%num z /\
 (Store.acc 76658%num x=[::true;true] \/
  (cause (outgoing x past)=cause (physical z) /\
   CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RMedeleg phase (Some s0) s1)).
Lemma machine a:test (C.fit (Fuint 1) a) [::true;true]=false.
Proof.
 have [b Eq]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit a.
 rewrite Eq;by destruct b.
Qed.
Theorem delivery {choices init start prefix past p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 let x:=lane_store v in let z:=lane_store u in
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start prefix older past ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 is_zero (Store.acc 11610%num z)=false -> is_zero (Store.acc 19315%num z)=false ->
 active x 76042%num=false ->
 events x past ->grant x z past p1 s0 s1 ->
 is_zero (Store.acc 77895%num x)=false /\ CSRPortPCTrapStored.CSRPortPCTrapStored.delegated x z.
Proof.
 move=> x z Init Pre WB Live Fault Warm [Quiet Raised] [Mode Policy].
 have Silent:=silence v Init Pre Quiet.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have Sync:Store.acc 78466%num x=vector (outgoing x past):=@synchronous _ _ _ _ _ _ Init Pre _ _ _ v.
 have IRQ:CSRPortTrapPulse.CSRPortTrapPulse.irq x=false.
 { have Clear:=@asynchronous _ _ _ _ _ _ Init Pre _ _ _ v Silent.
   unfold CSRPortTrapPulse.CSRPortTrapPulse.irq,x. by rewrite Clear. }
 have [_ Armed]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have Valid:active x 75994%num=true by rewrite /active /x Armed.
 split.
 - have Gate:=CSRPortTrapPulse.CSRPortTrapPulse.pulse SV.
   change (active x 77895%num=((CSRPortTrapPulse.CSRPortTrapPulse.sync x ||
     CSRPortTrapPulse.CSRPortTrapPulse.irq x) && active x 75994%num)) in Gate.
   apply negbTE. change (active x 77895%num=true).
   unfold raised in Raised.
   by rewrite Gate IRQ Valid /CSRPortTrapPulse.CSRPortTrapPulse.sync Sync Raised.
 have No:=CSRPortModeConditions.CSRPortModeConditions.quiet SV IRQ.
 have D:=CSRPortDelegation.CSRPortDelegation.dut SV (outgoing x past) Sync No.
 have Ref:=CSRPortDelegation.CSRPortDelegation.spec SU (physical z) (actual_flags SU).
 have Target:=CSRPortTrapDestination.CSRPortTrapDestination.routed SU (negbT Live) (negbT Fault).
 have Same:active x 77999%num=active z 19320%num.
 { change (active x 77999%num=test (bit4 (outgoing x past) (norm (Store.acc 76591%num x)))
      (Store.acc 76658%num x)) in D.
   change (active z 19320%num=test (bit6 (physical z) (Store.acc 21023%num z))
      (Store.acc 19164%num z)) in Ref.
   rewrite D Ref -Mode shifts.
   case:Policy=>[M|[Number Earlier]].
   - by rewrite M /bit6 !machine.
   have Prior:=CSRPortStored.CSRPortStored.linked v w u CSRPortPhysical.CSRPortPhysical.RMedeleg Earlier Warm WB.
   have Y:=CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMedeleg.
   have Word:norm (Store.acc 76591%num x)=Store.acc 21023%num z:=Logic.eq_sym (Logic.eq_trans Y Prior).
   by rewrite Word /bit6 Number. }
 change (is_zero (Store.acc 19152%num z)=is_zero (Store.acc 19320%num z)) in Target.
 rewrite /CSRPortPCTrapStored.CSRPortPCTrapStored.delegated Target.
 have N:=f_equal negb Same. by rewrite /active !negbK in N.
Qed.
End PCTrapDelivery.

From NutFixed Require Import CSRPortReturnActive CSRPortCommandReady CSRPortIFUFlags
 CSRPortIFUResolvedFU CSRPortIFUJumpTypes CSRPortDecode CSRPortData CSRPortPCEpcTarget.
Module PCXRetControl.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUFlags.CSRPortIFUFlags.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Definition packet x (super:bool):=
 CSRPortReturnActive.CSRPortReturnActive.ready x=true /\
 Store.acc 78898%num x=from_nat 12 (if super then 258 else 770).
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUJumpTypes.CSRPortIFUJumpTypes.widths snap).
Lemma satp super:packet x super ->is_zero (Store.acc 78351%num x)=true.
Proof.
 move=> [_ Addr].
 have [_ Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78938)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in Q. cbn [L.type_of_fexpr] in Q.
 unfold lane_store in Addr.
 rewrite (wt 78898%num 12 ltac:(vm_compute;reflexivity)) Addr in Q.
 have Off:Store.acc 78938%num x=[::false].
 { unfold lane_store. rewrite Q. by destruct super. }
 by rewrite (g78351 v) /hit Off.
Qed.
Lemma enabled super:packet x super ->CSRPortPCEpcTarget.CSRPortPCEpcTarget.enabled x super.
Proof.
 move=> [Ready Addr].
 have Test:forall w n,CSRPortReturnActive.CSRPortReturnActive.selects x w n=
   CSRPortDecode.CSRPortDecode.testR 12 w (from_nat w n) (from_nat 12 (if super then 258 else 770)).
 { move=> w n. by rewrite /CSRPortReturnActive.CSRPortReturnActive.selects Ready Addr. }
 have E0:=CSRPortReturnActive.CSRPortReturnActive.a78033 snap.
 have E1:=CSRPortReturnActive.CSRPortReturnActive.a78131 snap.
 have E2:=CSRPortReturnActive.CSRPortReturnActive.a78233 snap.
 unfold lane_store in Test |- *. unfold CSRPortPCEpcTarget.CSRPortPCEpcTarget.enabled.
 rewrite !Test in E0 E1 E2.
 unfold CSRPortData.CSRPortData.active in E0,E1,E2.
 have A:=f_equal negb E0. have B:=f_equal negb E1. have D:=f_equal negb E2.
 rewrite negbK in A. rewrite negbK in B. rewrite negbK in D. rewrite A B D.
 destruct super;vm_compute;intuition discriminate.
Qed.
Lemma intent a b c d:
 is_zero [::a && ((b && c) && d)]=false ->is_zero [::a && c]=false.
Proof. by destruct a,b,c,d. Qed.
Lemma jump super:CSRPortPCEpcTarget.CSRPortPCEpcTarget.enabled x super ->
 is_zero (Store.acc 78459%num x)=false.
Proof.
 move=> [_ [Sret Mret]]. rewrite (g78459 v) /hit.
 destruct super.
 - rewrite (g78131 v) /hit (g78334 v) /hit (g78900 v) /hit (e78901 v) in Sret.
   exact (intent (hit x 76041%num) (hit x 78902%num) (hit x 78460%num) (hit x 78899%num) Sret).
 have Active:=Mret Logic.eq_refl.
 rewrite (g78233 v) /hit (g78335 v) /hit (g78904 v) /hit (e78905 v) in Active.
 exact (intent (hit x 76041%num) (hit x 78906%num) (hit x 78460%num) (hit x 78903%num) Active).
Qed.
Theorem resolve super:packet x super ->
 Store.acc 8409%num x=[::true] ->Store.acc 8351%num x=[::false] ->
 CSRPortIFUActualChoice.CSRPortIFUActualChoice.flag x 76463%num=false /\
 is_zero (Store.acc 78351%num x)=true /\ is_zero (Store.acc 78459%num x)=false /\
 CSRPortPCEpcTarget.CSRPortPCEpcTarget.enabled x super.
Proof.
 move=> Command Valid Clean.
 have On:=enabled super Command.
 have U:=proj1 (CSRPortCommandReady.CSRPortCommandReady.reverse snap (proj1 Command)).
 have Gate:=proj1 (CSRPortIFUResolvedFU.CSRPortIFUResolvedFU.dispatch v true true false true false U Valid Clean).
 split;last exact (conj (satp super Command) (conj (jump super On) On)).
 unfold CSRPortIFUActualChoice.CSRPortIFUActualChoice.flag,lane_store. by rewrite Gate.
Qed.
End Edge.
End PCXRetControl.

From NutFixed Require Import CSRPortPCTrapMath CSRPortPCTrapReference CSRPortPCFixed
 CSRPortIFUBranchAdvance CSRPortPCIBFPorts CSRPortPCIBFForecast CSRPortPCObserved
 CSRPortTrapHistory CSRPortPCSumWidth CSRPortPCResolved EventPortSources.
Module PCCollision.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCTrapMath.CSRPortPCTrapMath CSRPortPCTrapReference.CSRPortPCTrapReference
 CSRPortPCFixed.CSRPortPCFixed CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFForecast.CSRPortPCIBFForecast CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* Compare the immediate increment from the EX fetch PC with the selected
   reference tvec fields before its mode bits are stripped. *)
Definition increment x:=put (inc (put (Store.acc 8407%num x)) 4).
Definition fits p q:=
 low 2 p=zeros 2 /\ high 37 p=low 37 (NBitsDef.extract 63 2 q) /\
 canonical (stripped q).
Definition request x z:=
 four x=true /\ is_zero (Store.acc 19315%num z)=false /\
 fits (increment x) (reference z).
Definition witnessed x z:=
 request x z /\ small x=false /\ EventPortSources.EventPortSources.destination z.
Lemma fields p q:size p=39 ->
 (stripped q=pc p <->fits p q).
Proof.
 move=> Size. rewrite (same _ _ Size).
 have Eq:low 39 (stripped q)=zeros 2++low 37 (NBitsDef.extract 63 2 q).
 { rewrite /stripped fit_uint_low (low_low _ (Logic.eq_refl true:39<=64)) !low_cons.
   reflexivity. }
 have Cut:low 2 p++high 37 p=p by apply cat_low_high;rewrite Size.
 rewrite Eq. split.
 - move=> [Canon Address].
   have First:low 2 p=zeros 2.
   { rewrite -Address. change (low 2 (false::false::low 37 (NBitsDef.extract 63 2 q))=[::false;false]).
     by rewrite !low_cons low0. }
   split;first exact First. split;last exact Canon.
   rewrite First in Cut.
   have K:=Logic.eq_trans Cut (Logic.eq_sym Address).
   change (false::false::high 37 p=false::false::low 37 (NBitsDef.extract 63 2 q)) in K.
   by injection K.
 move=> [First [Rest Canon]]. split;first exact Canon.
 by rewrite First Rest in Cut.
Qed.
Theorem effect {choices p0 p2 older i0 s0 i2 s1 s2}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p2 s1 i2 s2):
 let x:=lane_store v in let z:=lane_store u in
 four x=true ->is_zero (Store.acc 19315%num z)=false ->
 small x=false -> EventPortSources.EventPortSources.destination z ->
 (CSRPortPCObserved.CSRPortPCObserved.step x z <->fits (increment x) (reference z)).
Proof.
 move=> x z Fixed Trap Wide Destination.
 have N:=target v Fixed Wide. change (CSRPortPCRedirect.CSRPortPCRedirect.execute x=pc (sequential x)) in N.
 rewrite /sequential Wide in N.
 have M:=computed (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Destination.
 change (C.fit (Fuint 64) (Store.acc 19314%num z)=stripped (reference z)) in M.
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Trap N M.
 apply (fields (increment x) (reference z)). by rewrite /increment /put fit_uint_low size_low.
Qed.
Lemma execute_case {choices p0 p2 older i0 s0 i2 s1 s2}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p2 s1 i2 s2):
 witnessed (lane_store v) (lane_store u) ->
 CSRPortPCObserved.CSRPortPCObserved.step (lane_store v) (lane_store u).
Proof.
 move=> [[Fixed [Trap Bound]] [Wide Dest]].
 exact (proj2 (effect v u Fixed Trap Wide Dest) Bound).
Qed.
End PCCollision.

From NutFixed Require Import CSRPortPCEpcTarget CSRPortCommandTable CSRPortOpcode CSRPortModeLogic
 CSRPortALU.
Module PCReservedChoice.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCEpcTarget.CSRPortPCEpcTarget
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition argument (choices:F.invalid_choices) phase :=
 choices phase [::] (F.ValidIfSite (F.NodeBody 78447%num) [::]) (Fuint 39).
Definition plus_four z:=low 39 (LoFirrtl.addB_ext (Store.acc 19147%num z) [::false;false;true]).
Lemma retTarget {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 is_zero (Store.acc 78033%num s)=true ->
 is_zero (Store.acc 78131%num s)=true ->
 is_zero (Store.acc 78233%num s)=true ->
 size (argument choices phase)= 39 /\
 Store.acc 78442%num s=low 39 (argument choices phase).
Proof.
 move=> s NoU NoS NoM. unfold s in NoU,NoS,NoM |- *.
 have [U _]:=RFJointBits.raw snap 78446%num 76663%num 38 0 m78446.
 have [P _]:=RFJointBits.raw snap 78448%num 76571%num 38 0 m78448.
 have [Q _]:=RFJointBits.raw snap 78449%num 76583%num 38 0 m78449.
 have [T [w [Ev Value]]]:=S.nodes snap _ _ (find_member _ m78447).
 cbn [L.type_of_fexpr] in T,Value. rewrite Q in T Value.
 have [X C0]:=mux snap _ _ _ _ m78445 P T.
 have [Y D]:=mux snap _ _ _ _ m78444 U X.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78442)) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite Y in V.
 cbn [F.formal_value F.formal_value_at] in Ev. rewrite NoM in Ev.
 change (F.choose_value choices phase [::] (F.ValidIfSite (F.NodeBody 78447%num) [::])
    (TE.vtyp 78449%num te)=Some w) in Ev.
 rewrite Q in Ev.
 change ((if size (argument choices phase)==39 then Some (argument choices phase) else None)=Some w) in Ev.
 case K:(size (argument choices phase)==39) in Ev;last discriminate.
 inversion Ev; subst w. split;first exact (eqP K).
 by rewrite V D NoU C0 NoS Value !fit_uint_low !(low_low _ (leqnn 39)).
Qed.
Lemma increment_low z:
 is_zero (Store.acc 19533%num z)=false ->
 low 39 (CSRPortPCSequential.CSRPortPCSequential.advance z)=plus_four z.
Proof.
 move=> Wide. rewrite /CSRPortPCSequential.CSRPortPCSequential.advance
   /PCPortReference.PCPortReference.sequential /PCPortReference.PCPortReference.inc Wide
   /plus_four !fit_uint_low (low_low _ (Logic.eq_refl true:39<=64)).
 apply plus;last by []. by rewrite (low_low _ (Logic.eq_refl true:39<=64)).
Qed.
Definition ticket x z:=
 CSRPortPCStride.CSRPortPCStride.four x=false /\
 is_zero (Store.acc 19315%num z)=true /\ is_zero (Store.acc 19530%num z)=false /\
 is_zero (Store.acc 19533%num z)=false /\ is_zero (Store.acc 78459%num x)=false /\
 is_zero (Store.acc 78033%num x)=true /\ is_zero (Store.acc 78131%num x)=true /\
 is_zero (Store.acc 78233%num x)=true.
Definition final x z:=ticket x z /\ is_zero (Store.acc 77895%num x)=true.
Definition suitable choices phase z:=
 argument choices phase=plus_four z /\
 canonical (CSRPortPCSequential.CSRPortPCSequential.advance z).
Theorem execute_case {choices p0 older i0 s0}
 (v:edge_view choices p0 older i0 s0) z:
 final (lane_store v) z ->
 (CSRPortPCObserved.CSRPortPCObserved.step (lane_store v) z <-> suitable choices p0 z).
Proof.
 move=> [[Four [Clean [Seq [Wide [Jump [NoU [NoS NoM]]]]]]] Off].
 have [W Ret]:=retTarget (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) NoU NoS NoM.
 change (Store.acc 78442%num (lane_store v)=low 39 (argument choices p0)) in Ret.
 rewrite /CSRPortPCStride.CSRPortPCStride.four /CSRPortPCFixed.CSRPortPCFixed.four in Four.
 have [Fence Sat]:=proj1 (Bool.orb_false_iff _ _) Four.
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Clean Seq
   (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual v)
   /CSRPortIFUActualChoice.CSRPortIFUActualChoice.address Fence Sat Off Jump Ret.
 change (CSRPortPCSequential.CSRPortPCSequential.advance z=
   pc (C.fit (Fuint 39) (low 39 (argument choices p0))) <-> suitable choices p0 z).
 have Same:low 39 (argument choices p0)=argument choices p0 by rewrite -{1}W low_size.
 rewrite fit_uint_low (low_low _ (leqnn 39)) Same (same _ _ W) (increment_low z Wide) /suitable.
 split;move=> [A B].
 - exact (conj (Logic.eq_sym B) A).
 exact (conj B (Logic.eq_sym A)).
Qed.
End PCReservedChoice.

Module CSRPortPCSources.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture CSRPortPCObserved.CSRPortPCObserved
 CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCDestination.CSRPortPCDestination.
Definition category u (b:bool):=
 (if CSRPortPCSlot.CSRPortPCSlot.row u is Some f then CSRPortPCPatternKind.CSRPortPCPatternKind.branch f else false)=b.
Lemma classify {choices phase prev sample final} (v:edge_view choices phase prev sample final) past b:
 let u:=lane_store v in
 is_zero (Store.acc 11610%num u)=false ->CSRPortPCDestination.CSRPortPCDestination.route u=Offset ->CSRPortPCPatternCodec.CSRPortPCPatternCodec.clean past ->category u b ->
 CSRPortPCPatternCodec.CSRPortPCPatternCodec.code u past b.
Proof.
 move=> u Live Target Clean Match. split;first exact Clean.
 have [f Select]:=CSRPortPCSlot.CSRPortPCSlot.actual (ActualEdgeSnapshot.snap v) Target.
 change (CSRPortPCSlot.CSRPortPCSlot.row u=Some f) in Select.
 exists f. split;first by rewrite /category Select in Match.
 exact (CSRPortPCUniqueImmediate.CSRPortPCUniqueImmediate.chosen (ActualEdgeSnapshot.snap v) f
   (CSRPortPCSlot.CSRPortPCSlot.hit_row u f Select) (negbT Live)).
Qed.
Lemma categorize {choices phase prev sample final} (v:edge_view choices phase prev sample final) b:
 let u:=lane_store v in
 CSRPortPCDestination.CSRPortPCDestination.route u=Offset ->category u b ->exists f,CSRPortPCSlot.CSRPortPCSlot.row u=Some f /\ CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=b.
Proof.
 move=> u Off K.
 have [f E]:=CSRPortPCSlot.CSRPortPCSlot.actual (ActualEdgeSnapshot.snap v) Off.
 change (CSRPortPCSlot.CSRPortPCSlot.row u=Some f) in E.
 exists f. split;first exact E. by rewrite /category E in K.
Qed.
Section Prior.
Variable old:RFJoint.rule.
Variable forwarded:forall choices init start xs final u w x past,
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 RFJointCycle.all_before old (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->fires w=true ->(exists issue, RFCSRIssue.issued past=Some issue /\
 Store.acc 8503%num issue=[::false] /\
 to_nat (Store.acc 8499%num issue)=to_nat (Store.acc 26367%num u)) ->
 low 39 (CSRPortPCIndirect.CSRPortPCIndirect.base u)=low 39 (Store.acc 76117%num x).

Variable aligned:forall choices init start xs final u w x past f,
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 RFJointCycle.all_before old (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->fires w=true ->
 CSRPortPCDecisionInputs.issued f u past ->
 CSRPortPCDecisionReference.lhs u f=Store.acc 76117%num x /\ CSRPortPCDecisionReference.rhs u f=Store.acc 76116%num x.
Definition condition x u:=
 is_zero (Store.acc 77895%num x)=true /\
 is_zero (Store.acc 19315%num u)=true /\
 CSRPortPCDestination.CSRPortPCDestination.route u=Offset /\
 category u true.
Definition jump x u:=
 is_zero (Store.acc 77895%num x)=true /\
 is_zero (Store.acc 19315%num u)=true /\
 match CSRPortPCDestination.CSRPortPCDestination.route u with
 | Offset=>category u false
 | Indirect|Jump|Call=>True
 | _=>False
 end.
Definition fault x z past:=
 flag x 76463%num=false /\ is_zero (Store.acc 78351%num x)=true /\
 PCTrapDelivery.events x past /\ is_zero (Store.acc 19315%num z)=false.
Definition saved x p1 s0 s1:=
 if is_zero (Store.acc 77999%num x)
 then CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RMtvec p1 (Some s0) s1
 else CSRPortAnchors.CSRPortAnchors.prior p1 s0 s1.
Definition returning x z (super:bool):=
 flag x 76463%num=false /\ is_zero (Store.acc 78351%num x)=true /\
 is_zero (Store.acc 77895%num x)=true /\ is_zero (Store.acc 78459%num x)=false /\
 is_zero (Store.acc 19315%num z)=true /\
 CSRPortPCEpcTarget.CSRPortPCEpcTarget.enabled x super /\
 CSRPortPCDestination.CSRPortPCDestination.route z=(if super then Supervisor else Machine).
Lemma restore {choices phase states st te} (snap:S.snapshot choices phase states st te) x super:
 let z:=C.current_values st in is_zero (Store.acc 11610%num z)=false ->
 returning x z super ->CSRPortPCEpcRule.CSRPortPCEpcRule.returning x z super.
Proof.
 move=> z Live [A [B [D [E [G [I J]]]]]].
 have H:is_zero (Store.acc 19530%num z)=true.
 { have K:=PCReferenceMux.selected snap Live G.
   change (is_zero (Store.acc 19530%num z)=PCReferenceMux.moves (CSRPortPCDestination.CSRPortPCDestination.route z)) in K.
   by rewrite K J; destruct super. }
 refine (conj A (conj B (conj D (conj E (conj G (conj H (conj I (conj J _)))))))).
 move=> Yes. have Active:=CSRPortPCReturnChoice.actual z.
 rewrite J Yes in Active.
 have No:CSRPortData.CSRPortData.active z 19315%num=false by rewrite /CSRPortData.CSRPortData.active G.
 exact (conj (negbT Live) (conj No Active)).
Qed.
Inductive sources (x z w:Store.t) past p1 s0 s1:Prop -> Prop:=
| Predicted:PCForwardRange.path x z -> sources x z w past p1 s0 s1 (PCForwardRange.allowed x z)
| Sequential:is_zero (Store.acc 19315%num z)=true ->CSRPortPCDestination.CSRPortPCDestination.route z=Here ->
 (CSRPortPCSequential.CSRPortPCSequential.linear x \/ CSRPortPCStride.CSRPortPCStride.four x=true) ->
 sources x z w past p1 s0 s1 (CSRPortPCStride.CSRPortPCStride.compatible x z)
| Conditional:condition x z ->
 sources x z w past p1 s0 s1 (canonical (CSRPortPCBranch.CSRPortPCBranch.target z))
| Transfer:jump x z ->
 sources x z w past p1 s0 s1 (canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected z))
| Trap:fault x z past ->
 PCTrapDelivery.grant x z past p1 s0 s1 ->
 saved x p1 s0 s1 ->
 sources x z w past p1 s0 s1 (CSRPortPCTrapMatch.CSRPortPCTrapMatch.limits z)
| Return super:returning x z super ->
 CSRPortStored.CSRPortStored.prior (CSRPortPCEpcAnchor.CSRPortPCEpcAnchor.source super) p1 (Some s0) s1 ->
 sources x z w past p1 s0 s1 (canonical (low 64 (CSRPortPCEpcTarget.CSRPortPCEpcTarget.epc x super))).
Definition calm x past:=
 (Store.acc 8367%num x=from_nat 3 3 ->
   CSRPortEventPacked.CSRPortEventPacked.silent (CSRPortEventTrace.CSRPortEventTrace.origin past)) /\
 EventPortVector.EventPortVector.raised (PCTrapDelivery.outgoing x past)=false.
Lemma no_trap {choices init start prefix past phase older sample states}
 (v:edge_view choices phase older sample states):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start prefix older past ->
 calm (lane_store v) past ->is_zero (Store.acc 77895%num (lane_store v))=true.
Proof.
 move=> Init Log [Conditional Low].
 have Silent:=PCTrapDelivery.silence v Init Log Conditional.
 have Sync:=@CSRPortEventPacked.CSRPortEventPacked.synchronous _ _ _ _ _ _ Init Log _ _ _ v.
 have IRQ:=@CSRPortEventPacked.CSRPortEventPacked.asynchronous _ _ _ _ _ _ Init Log _ _ _ v Silent.
 have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.pulse (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
 change (CSRPortData.CSRPortData.active (lane_store v) 77895%num=(
   (foldr orb false (Store.acc 78466%num (lane_store v)) ||
    foldr orb false (Store.acc 78542%num (lane_store v))) &&
    CSRPortData.CSRPortData.active (lane_store v) 75994%num)) in Pulse.
 unfold PCTrapDelivery.outgoing,EventPortVector.EventPortVector.raised in Low.
 rewrite Sync IRQ Low in Pulse. unfold CSRPortData.CSRPortData.active in Pulse.
 by move:Pulse;case:(is_zero (Store.acc 77895%num (lane_store v))).
Qed.
Definition pass x past:=
 is_zero (Store.acc 78459%num x)=true /\ calm x past /\
 (if flag x 76119%num && flag x 80852%num then
   ~~flag x 80788%num && flag x 80819%num=true
  else lsb (Store.acc 76079%num x)=false).
Definition straight x z past:=
 (CSRPortPCStride.CSRPortPCStride.four x=false -> pass x past) /\
 CSRPortPCStride.CSRPortPCStride.compatible x z.
Definition crossing x z past:=
 calm x past /\ canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected z).
Definition leave x past p1 s0 s1 super:=
 calm x past /\ PCXRetControl.packet x super /\
 CSRPortStored.CSRPortStored.prior (CSRPortPCEpcAnchor.CSRPortPCEpcAnchor.source super) p1 (Some s0) s1 /\
 canonical (low 64 (CSRPortPCEpcTarget.CSRPortPCEpcTarget.epc x super)).
Definition boundary x z past p1 s0 s1:=
 if is_zero (Store.acc 19315%num z) then
  match CSRPortPCDestination.CSRPortPCDestination.route z with
  | Here=>straight x z past
  | Offset | Call | Jump | Indirect=>crossing x z past
  | Supervisor=>leave x past p1 s0 s1 true
  | Machine=>leave x past p1 s0 s1 false
  end
 else CSRPortPCStride.CSRPortPCStride.four x=false /\
  PCTrapDelivery.events x past /\ PCTrapDelivery.grant x z past p1 s0 s1 /\
  saved x p1 s0 s1 /\ CSRPortPCTrapMatch.CSRPortPCTrapMatch.limits z.
Lemma none_four x:CSRPortPCStride.CSRPortPCStride.four x=false ->
 flag x 76463%num=false /\ is_zero (Store.acc 78351%num x)=true.
Proof.
 rewrite /CSRPortPCStride.CSRPortPCStride.four /CSRPortPCFixed.CSRPortPCFixed.four.
 by case:(flag x 76463%num);case:(is_zero (Store.acc 78351%num x)).
Qed.
Lemma classify_window {choices init start prefix past p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2):
 let x:=lane_store v in let z:=lane_store u in
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start prefix older past ->
 is_zero (Store.acc 11610%num z)=false ->
 boundary x z past p1 s0 s1 ->
 exists test,sources x z (lane_store w) past p1 s0 s1 test /\ test.
Proof.
 move=> x z Init Pre Live. rewrite /boundary.
 have No:calm x past ->is_zero (Store.acc 77895%num x)=true:=no_trap v Init Pre.
 case Clear:(is_zero (Store.acc 19315%num z));last first.
 { move=> [Four [Evt [Grant [Saved Limit]]]]. have [Fence Sat]:=none_four _ Four.
   exists (CSRPortPCTrapMatch.CSRPortPCTrapMatch.limits z). split;last exact Limit.
   apply Trap;[exact (conj Fence (conj Sat (conj Evt Clear)))|exact Grant|exact Saved]. }
 have To:forall (super:bool),CSRPortPCDestination.CSRPortPCDestination.route z=(if super then Supervisor else Machine) ->leave x past p1 s0 s1 super ->
   exists test,sources x z (lane_store w) past p1 s0 s1 test /\ test.
 { move=> super Route [Healthy [Command [Earlier Cover]]].
   have [Valid Kill]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u (negbT Live).
   have [Fence [Sat [Take Enabled]]]:=PCXRetControl.resolve v super Command Valid Kill.
   exists (canonical (low 64 (CSRPortPCEpcTarget.CSRPortPCEpcTarget.epc x super))).
   split;last exact Cover.
   apply (Return _ _ _ _ _ _ _ super);last exact Earlier.
   exact (conj Fence (conj Sat (conj (No Healthy) (conj Take (conj Clear (conj Enabled Route)))))). }
 have Jumped: (match CSRPortPCDestination.CSRPortPCDestination.route z with
    | Offset=>category z false
    | Indirect|Jump|Call=>True
    | _=>False end) ->
   crossing x z past ->
   exists test,sources x z (lane_store w) past p1 s0 s1 test /\ test.
 { move=> Hit [Healthy Cover].
   exists (canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected z)).
   split;last exact Cover. apply Transfer.
   exact (conj (No Healthy) (conj Clear Hit)). }
 case Routed:(CSRPortPCDestination.CSRPortPCDestination.route z).
 - move=> [Pass Cover]. exists (CSRPortPCStride.CSRPortPCStride.compatible x z).
   split;last exact Cover. apply Sequential;[exact Clear|exact Routed|].
   case Four:(CSRPortPCStride.CSRPortPCStride.four x);first by right.
   have [Fence Sat]:=none_four _ Four.
   have [Ret [Healthy Direction]]:=Pass Four.
   left. exact (conj Fence (conj Sat (conj (No Healthy) (conj Ret Direction)))).
 - have [f Row]:=CSRPortPCSlot.CSRPortPCSlot.actual (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Routed.
   change (CSRPortPCSlot.CSRPortPCSlot.row z=Some f) in Row.
   case IsBranch:(CSRPortPCPatternKind.CSRPortPCPatternKind.branch f);last first.
   { apply Jumped. by rewrite Routed /category Row IsBranch. }
   move=> [Healthy Cover].
   exists (canonical (CSRPortPCBranch.CSRPortPCBranch.target z)). split.
   + apply Conditional. refine (conj (No Healthy) (conj Clear (conj Routed _))).
     by rewrite /category Row IsBranch.
   have Ref:=CSRPortPCDestination.CSRPortPCDestination.actual (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u).
   change (C.fit (Fuint 64) (Store.acc 19528%num z)=C.fit (Fuint 64) (value z (CSRPortPCDestination.CSRPortPCDestination.route z))) in Ref.
   rewrite Routed /value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Ref.
   rewrite /CSRPortPCJumpSources.CSRPortPCJumpSources.projected Ref in Cover. exact Cover.
 - apply Jumped. by rewrite Routed.
 - apply Jumped. by rewrite Routed.
 - apply Jumped. by rewrite Routed.
 - exact (To true Routed).
 exact (To false Routed).
Qed.

Definition checked choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 PCReservedChoice.final (lane_store v) (lane_store u) /\
 PCReservedChoice.suitable choices (F.Cycle (size prefix)) (lane_store u) \/
 boundary (lane_store v) (lane_store u) past (F.Cycle (size (rcons prefix i0))) s0 s1 \/
 PCCollision.request (lane_store v) (lane_store u) /\
 CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small (lane_store v)=false.
Definition resolved choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 PCReservedChoice.final (lane_store v) (lane_store u) /\
 PCReservedChoice.suitable choices (F.Cycle (size prefix)) (lane_store u) \/
 (exists test, CSRPortPCFlowCases.CSRPortPCFlowCases.route (lane_store v) (lane_store u) (F.Cycle (size (rcons prefix i0))) s0 s1 test /\ test) \/
 PCCollision.witnessed (lane_store v) (lane_store u).
Theorem derive choices inputs result:generated_lo_run choices inputs=Some result ->
 checked choices inputs ->resolved choices inputs.
Proof.
 move=> Run Proofs.
 move=> start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Prior Fire Later.
 unfold recorded in Split,Log.
 have Input:=Proofs start prefix final rest past prev i0 s0 i1 s1 i2 v w u Init Split Pre EX Mid WB Log Earlier Prior Fire Later.
 have Live:=CSRPortPCRegular.CSRPortPCRegular.active _ _ _ _ _ _ _ Log Fire.
 destruct Input as [Special|Input];first by left.
 right. destruct Input as [Safe|[Request Width]].
 2:{ right. split;first exact Request. split;first exact Width.
   have Raised:=proj1 (proj2 Request).
   have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Pre.
   have Parts:samples inputs=cat prefix (i0::i1::i2::rest) by rewrite Split !cat_rcons.
   have Window:=CSRPortTrapHistory.CSRPortTrapHistory.actual choices inputs result Run
       start prefix i0 i1 i2 rest prev s0 s1 final v.
   rewrite -(size_rcons prefix i0) -(size_rcons (rcons prefix i0) i1) in Window.
   have Dest:=Window w u Init Parts Trace EX Mid WB (negbT Live) (negbT Raised).
   exact Dest. }
 left. have [test [Case Limit]]:=classify_window v w u Init Pre Live Safe.
 have Good:Store.acc 8367%num (lane_store v)=zeros 3 ->CSRPortPCPatternCodec.CSRPortPCPatternCodec.clean past.
 { move=> Unit0. have Trace:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
   apply (CSRPortPCOverride.CSRPortPCOverride.clean _ _ _ _ _ _ Trace). by rewrite Unit0. }
 have [Valid0 Kill]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u (negbT Live).
 have Warm:=CSRPortPCWarm.CSRPortPCWarm.warm v w u (negbT Live).
 destruct Case as [Forward|Quiet Here0 Path0|Branch|Jump|Sel Grant Anchor|super Ret Anchor].
 { have [Reg Ok]:=PCForwardRange.reduce (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) _ Live Forward Limit.
   exists (CSRPortPCStride.CSRPortPCStride.compatible (lane_store v) (lane_store u)).
   split;last exact Ok.
   constructor. exact (CSRPortPCRegular.CSRPortPCRegular.Straight _ _ Reg). }
 - eexists;split;last exact Limit.
   have Seq:=PCReferenceMux.selected (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Live Quiet.
   change (is_zero (Store.acc 19530%num (lane_store u))=PCReferenceMux.moves (CSRPortPCDestination.CSRPortPCDestination.route (lane_store u))) in Seq.
   rewrite Here0 in Seq.
   constructor. exact (CSRPortPCRegular.CSRPortPCRegular.Straight _ _ (conj Quiet (conj Seq Path0))).
 - eexists;split;last exact Limit.
   constructor. apply CSRPortPCRegular.CSRPortPCRegular.Conditional.
   destruct Branch as [D [K [M Kind]]].
   have L:=PCReferenceMux.selected (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Live K.
   change (is_zero (Store.acc 19530%num (lane_store u))=PCReferenceMux.moves (CSRPortPCDestination.CSRPortPCDestination.route (lane_store u))) in L.
   rewrite M in L.
   have [f [Row BranchKind]]:=categorize u true M Kind.
   have Class:CSRPortPCTagHistory.kind (lane_store u) true.
   { rewrite /CSRPortPCTagHistory.kind M. exact (categorize u true M Kind). }
   have [Unit0 [[Lo [Hi _]] CaseTaken]]:=CSRPortPCTagHistory.tagged _ _ _ _ _ _ _ _ _ true Init Log Live D Fire Class.
   have [Active0 _]:=CSRPortPCWordValid.CSRPortPCWordValid.active v w u Live M.
   have Inputs:=CSRPortPCDecisionIssue.issue _ _ _ _ _ _ _ _ _ f Init Log Live Unit0 Fire Active0 Row BranchKind.
   have [Left0 Right0]:=aligned _ _ _ _ _ _ _ _ _ f Init Log Earlier Live Fire Inputs.
   have Taken:=CSRPortPCDecisionReference.compared u f Row BranchKind M.
   have Take:CSRPortPCTagHistory.decision (lane_store v) (lane_store u)=true.
   { rewrite /CSRPortPCTagHistory.decision /CSRPortPCTagHistory.selector Row -Left0 -Right0. exact Taken. }
   have I:flag (lane_store v) 80788%num=true by rewrite /flag (CaseTaken Logic.eq_refl) Take.
   have [Cond IsBranch]:=CSRPortIFUJumpGate.CSRPortIFUJumpGate.tags v false true Lo Hi.
   have H:flag (lane_store v) 80852%num=true by rewrite /flag IsBranch.
   have J:is_zero (Store.acc 80819%num (lane_store v))=false by rewrite Cond.
   have [Norm _]:=CSRPortPCWordValid.CSRPortPCWordValid.active v w u Live M.
   have [Fence [Alu [Sat Ret]]]:=CSRPortIFUExecUnit.CSRPortIFUExecUnit.dispatch v Unit0 Valid0 Kill.
   have A:flag (lane_store v) 76463%num=false by rewrite /flag Fence.
   have B:is_zero (Store.acc 78351%num (lane_store v))=true by rewrite Sat.
   have E:is_zero (Store.acc 78459%num (lane_store v))=true by rewrite Ret.
   have G:flag (lane_store v) 76119%num=true by rewrite /flag Alu.
   have Enc:=CSRPortPCPatternCodec.CSRPortPCPatternCodec.derived _ _ _ _ _ _ _ _ true Log Live Norm (classify u past true Live M (Good Unit0) Kind).
   have Offset0:=CSRPortPCOffsetControl.CSRPortPCOffsetControl.aligned _ _ _ _ _ _ _ _ _ true Init Log Live Norm Fire Enc.
   exact (conj A (conj B (conj D (conj E (conj G (conj H (conj I (conj J (conj K (conj L (conj M Offset0))))))))))).
 - eexists;split;last exact Limit.
   constructor. apply CSRPortPCRegular.CSRPortPCRegular.Transfer.
   destruct Jump as [G [H Args]].
   have I:is_zero (Store.acc 19530%num (lane_store u))=true.
   { have Eq:=PCReferenceMux.selected (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Live H.
     change (is_zero (Store.acc 19530%num (lane_store u))=PCReferenceMux.moves (CSRPortPCDestination.CSRPortPCDestination.route (lane_store u))) in Eq.
     rewrite Eq. move:Args. case:(CSRPortPCDestination.CSRPortPCDestination.route (lane_store u));move=> Bad;
      [exact (False_ind _ Bad)|reflexivity|reflexivity|reflexivity|reflexivity|exact (False_ind _ Bad)|exact (False_ind _ Bad)]. }
   have Class:CSRPortPCTagHistory.kind (lane_store u) false.
   { unfold CSRPortPCTagHistory.kind.
     case K:(CSRPortPCDestination.CSRPortPCDestination.route (lane_store u)) in Args |- *.
     - exact (False_ind _ Args).
     - exact (categorize u false K Args).
     - reflexivity.
     - reflexivity.
     - reflexivity.
     - exact (False_ind _ Args).
     exact (False_ind _ Args). }
   have [A [E _]]:=CSRPortPCTagHistory.tagged _ _ _ _ _ _ _ _ _ false Init Log Live G Fire Class.
   have J:CSRPortPCJumpSources.CSRPortPCJumpSources.source (lane_store u)
      (Store.acc 76117%num (lane_store v)) (Store.acc 76116%num (lane_store v)) (CSRPortPCDestination.CSRPortPCDestination.route (lane_store u)).
   { have Base:=forwarded _ _ _ _ _ _ _ _ _ Init Log.
     have Idx:=CSRPortPCOperandRS.index _ _ _ _ _ _ _ _ _ Init Log Live A Fire.
     case E0:(CSRPortPCDestination.CSRPortPCDestination.route (lane_store u)) in Args |- *; [exact (False_ind _ Args)| | | | |exact (False_ind _ Args)|exact (False_ind _ Args)].
     - have [Norm NZ]:=CSRPortPCWordValid.CSRPortPCWordValid.active v w u Live E0.
       have Code:=classify u past false Live E0 (Good A) Args.
       have PC:=CSRPortPCDirect.CSRPortPCDirect.pc _ _ _ _ _ _ _ _ _ Init Log Live Norm Fire Code.
       have Enc:=CSRPortPCPatternCodec.CSRPortPCPatternCodec.derived _ _ _ _ _ _ _ _ false Log Live Norm Code.
       split;last exact (CSRPortPCOffsetControl.CSRPortPCOffsetControl.aligned _ _ _ _ _ _ _ _ _ false Init Log Live Norm Fire Enc).
       by rewrite (CSRPortPCJumpLeft.CSRPortPCJumpLeft.aligned _ _ _ _ _ _ _ _ _ Init Log Prior Live NZ PC).
     - have Blank:=CSRPortPCCompactDecode.CSRPortPCCompactDecode.blank _ _ _ _ _ _ _ _ Log Live A ltac:(by rewrite /CSRPortPCCompactDecode.CSRPortPCCompactDecode.short E0).
       exact (conj (Base Earlier Live Fire (Idx ltac:(by rewrite /CSRPortPCOperandRS.takes E0)))
        (CSRPortPCBlankLink.CSRPortPCBlankLink.aligned _ _ _ _ _ _ _ _ _ Init Log Live Fire Blank)).
     - have Blank:=CSRPortPCCompactDecode.CSRPortPCCompactDecode.blank _ _ _ _ _ _ _ _ Log Live A ltac:(by rewrite /CSRPortPCCompactDecode.CSRPortPCCompactDecode.short E0).
       exact (conj (Base Earlier Live Fire (Idx ltac:(by rewrite /CSRPortPCOperandRS.takes E0)))
        (CSRPortPCBlankLink.CSRPortPCBlankLink.aligned _ _ _ _ _ _ _ _ _ Init Log Live Fire Blank)).
     exact (conj (Base Earlier Live Fire (Idx ltac:(by rewrite /CSRPortPCOperandRS.takes E0)))
      (CSRPortPCIndirectDispatch.CSRPortPCIndirectDispatch.aligned _ _ _ _ _ _ _ _ _ Init Log Live A Fire E0)). }
   exact (conj A (conj Valid0 (conj Kill (conj E (conj G (conj H (conj I J))))))).
 - eexists;split;last exact Limit.
   destruct Sel as [A [B [Signals Raised]]].
   have [D Same]:=PCTrapDelivery.delivery v w u Init Pre WB Live Raised Warm Signals Grant.
   have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Pre.
   have Parts:samples inputs=cat prefix (i0::i1::i2::rest) by rewrite Split !cat_rcons.
   have Window:=CSRPortTrapHistory.CSRPortTrapHistory.actual choices inputs result Run
       start prefix i0 i1 i2 rest prev s0 s1 final v.
   rewrite -(size_rcons prefix i0) -(size_rcons (rcons prefix i0) i1) in Window.
   have Dest:=Window w u Init Parts Trace EX Mid WB (negbT Live) (negbT Raised).
   have Full:=conj A (conj B (conj D (conj Raised Dest))).
   have Old:CSRPortPCTrapMatch.CSRPortPCTrapMatch.anchor (lane_store v) (F.Cycle (size (rcons prefix i0))) s0 s1.
   { unfold saved in Anchor. unfold CSRPortPCTrapMatch.CSRPortPCTrapMatch.anchor.
     case:(is_zero (Store.acc 77999%num (lane_store v))) in Anchor |- *;first exact (conj Anchor Warm).
     exact Anchor. }
   exact (CSRPortPCFlowCases.CSRPortPCFlowCases.Trap _ _ _ _ _ Full Same Old).
 eexists;split;last exact Limit.
 exact (CSRPortPCFlowCases.CSRPortPCFlowCases.Return _ _ _ _ _ super (restore (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) _ super Live Ret) Warm Anchor).
Qed.
End Prior.
End CSRPortPCSources.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require CSRPortPCFlowCases.
From NutFixed Require CSRPortIFUSuccessor.
From NutFixed Require CSRPortIFUConflicts.
From NutFixed Require CSRPortPCFuture.
From NutFixed Require CSRPortModeTime.
From NutFixed Require CSRPortPCResolvedViews.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot DUTIssuePCContract RFPortJointPC RFPortObservation RFPortProduct
 RFPortJointEntryHistory CSRPortEntryRegister CSRPortPCFlush CSRPortPCPulse CSRPortPCResolved CSRPortPCAdjacency CSRPortPCResolved77.
From NutFixed Require CSRPortPCEntry.
Module ScopePCEntry.
Import CSRPortPCEntry.CSRPortPCEntry.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* Reverse reachability from a real EX launch observed two samples later.
   Only adjacent holds can transfer responsibility to an older issue. *)
Inductive used (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state):seq Store.t -> Prop:=
| Commit xs rest final u w x past:
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true -> used choices inputs start (x::past)
| Hold y x past:
 used choices inputs start (y::x::past) ->
 is_zero (Store.acc 8924%num x)=true ->
 used choices inputs start (x::past).
Definition issued choices inputs :=
 forall start xs final y x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 used choices inputs start (y::x::past) -> demand x y past.
Theorem history choices inputs start xs final stores :
 issued choices inputs -> ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest ->used choices inputs start stores -> tracks stores.
Proof.
 move=> Issue Init Log. induction Log as [|p prev prior i states st Tail IH Eval Root].
 - move=> rest _ _. exact Logic.I.
 move=> rest Split Use. have Cut:samples inputs=cat p (i::rest) by rewrite Split -cats1 -catA.

 have [w _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root w) in Root. have E:=Some_inj Root. subst st.
 destruct prior as [|x past].
 - have Same:prev=start.
   { exact (proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl)). }
   subst prev.
   unfold ProtocolRun.initial_run in Init.
   have [r [At [_ Zero]]]:=CSRPortEntryCold.initial choices _ _ CSRPortEntryRegister.CSRPortEntryRegister.Entry Init.
   move=> [Ready _].
   have Z:=CSRPortEntryRegister.CSRPortEntryRegister.carry w CSRPortEntryRegister.CSRPortEntryRegister.Entry _ At.
   have ZeroAt:Store.acc 7680%num (C.current_values (view_state w))=[::false]:=Logic.eq_trans Z Zero.
   by rewrite ZeroAt in Ready.
 have [p0 [prev0 [i0 [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail. subst x.
 have Here:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval (view_root w).
 move=> [Live Clear].
 change (pc (Store.acc 76112%num (lane_store w))=if fires (lane_store w) then next (lane_store w) (lane_store v::past) else pending (lane_store v::past)).
 case Enable:(is_zero (Store.acc 8924%num (lane_store v))).
 - have Old:=IH _ Cut (Hold _ _ _ _ _ _ Use Enable).
   have [Stop Was]:=RFJointEntryHistory.previous v w Enable Live.
   rewrite (retain v w Enable) (CSRPortPCFlush.CSRPortPCFlush.no_write v w Stop).
   exact (Old (conj Was (CSRPortPCFlush.CSRPortPCFlush.unflushed v w Live))).
 have Input:=Issue _ _ _ _ _ _ _ Init Split Here Use.
 rewrite (capture v w Enable) (Input (conj Live Clear) Enable) /next Clear. reflexivity.
Qed.
End ScopePCEntry.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import TLBExecution RFPortObservation CSRPortPCProtocol CSRPortPCResolved77 CSRPortPCObserved
 CSRPortPCFIFO CSRPortPCSpan CSRPortPCEntry CSRPortPCFrame CSRPortPCClock CSRPortPCEdges
 CSRPortPCResolved CSRPortPCAdjacency CSRPortPCPulse.
From NutFixed Require Import CSRPortPCToken CSRPortPCSeat CSRPortPCIntake CSRPortPCIntakeSpan
 CSRPortPCIntakeStep CSRPortPCFetchSuffix.
From NutFixed Require CSRPortPCSelected.
From NutFixed Require CSRPortPCXGate.
Module PCRanked.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan CSRPortPCFrame.CSRPortPCFrame
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCAdjacency.CSRPortPCAdjacency CSRPortPCPulse.CSRPortPCPulse
 CSRPortPCXGate.CSRPortPCXGate CSRPortPCSeat.CSRPortPCSeat CSRPortPCIntake.CSRPortPCIntake
 CSRPortPCIntakeSpan.CSRPortPCIntakeSpan CSRPortPCToken.CSRPortPCToken.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* Positions are counted from the newest push. A pop from the head does
   not change the ranks of the surviving packets. *)
Fixpoint locate (test:Store.t->bool) (n:nat) (past:seq Store.t) {struct past} :option (Store.t*seq Store.t):=
 if past is p::before then
   if test p then if n is k.+1 then locate test k before else Some(p,before)
   else locate test n before
 else None.
Definition owns past src pre:=
 exists pkt before,locate push (size (behead (walk past))) past=Some(pkt,before) /\
 locate take_in 0 before=Some(src,pre).
Lemma unique past src pre src' pre':
 owns past src pre ->owns past src' pre' ->src=src' /\ pre=pre'.
Proof.
 move=> [p [b [H Q]]] [p' [b' [H' Q']]].
 rewrite H in H'. injection H' as _ E. subst b'. rewrite Q in Q'.
 by injection Q' as -> ->.
Qed.
Lemma index (f:Store.t->bool) p before after:
 f p=true ->locate f (count f after) (after++p::before)=Some(p,before).
Proof.
 move=> F0. induction after as [|x after IH].
 - cbn [count cat locate]. by rewrite F0.
 cbn [count cat locate]. by case:(f x);rewrite ?add1n ?add0n;exact IH.
Qed.
Lemma latest_input pre src post:
 all stalled post -> take_in src=true ->locate take_in 0 (post++src::pre)=Some(src,pre).
Proof.
 move=> Quiet Fire.
 have C:count take_in post=0.
 { move:Quiet. elim:post=>[|t post IH] //=. move/andP=>[/andP[/andP[_ H] _] Q].
   by rewrite (negbTE H) (IH Q). }
 by rewrite -C (index _ _ _ _ Fire).
Qed.
Definition ranked_origin past a p n:=
 exists after before,past=after++p::before /\ all clean after /\ clean p /\ push p=true /\ a=tip before /\ count push after=n.
Fixpoint ranked_links past a (q:seq (option (Store.t*bool))) b:Prop:=
 if q is tok::rest then
  if tok is Some(p,true) then ranked_origin past a p (size rest) /\ ranked_links past (predicted p) rest b else False
 else a=b.
Definition ranked_tracked x past:=clear x=false ->ranked_links past (base x past) (walk past) (tip past).
Lemma ranked_carry x past a p (q:seq (option (Store.t*bool))):
 clean x ->ranked_origin past a p (size q) ->
 ranked_origin (x::past) a p (size (q++(if push x then [::Some(x,true)] else [::]))).
Proof.
 move=> Clean [after [before [Cut [Ok [Live [Push [Eq Count]]]]]]].
 exists (x::after),before. split;first by rewrite Cut.
 split;first exact (introT andP (conj Clean Ok)).
 split;first exact Live. split;first exact Push. split;first exact Eq.
 refine (Logic.eq_trans _ (Logic.eq_sym (@mathcomp.ssreflect.seq.size_cat (option (Store.t*bool)) q
    (if push x then [::Some(x,true)] else [::])))).
 change ((push x)+count push after=size q + size (if push x then [::Some(x,true)] else [::])).
 rewrite Count addnC. by case:(push x).
Qed.
Lemma ranked_enqueue x past a q:
 clean x ->ranked_links past a q (tip past) ->
 ranked_links (x::past) a (q++(if push x then [::Some(x,true)] else [::])) (tip (x::past)).
Proof.
 move=> Clean. have No:=negbTE Clean.
 have Both:=Clean. rewrite /clean negb_or in Both. have [Warm Open]:=andP Both.
 elim:q a=>[|tok q IH] a.
 - move=> Eq. cbn [tip]. rewrite (negbTE Warm) (negbTE Open).
   case P:(push x);last exact Eq.
   split;last reflexivity.
   exists [::],past. exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Clean (conj P (conj Eq Logic.eq_refl))))).
 destruct tok as [[p flag]|];last by move=> [].
 destruct flag;last by move=> [].
 move=> [Here Rest]. exact (conj (ranked_carry _ _ _ _ q Clean Here) (IH _ Rest)).
Qed.
Lemma ranked_advance x y past:
 ranked_tracked x past -> gates x y past -> bus x y past ->ranked_tracked y (x::past).
Proof.
 move=> Prior G Read Open.
 case R:(cold x).
 - have H:=CSRPortPCFrame.CSRPortPCFrame.cleared _ _ _ G (or_introl R) Open.
   cbn [walk] in H |- *. rewrite R in H |- *. exact H.
 case F0:(clear x).
 - have H:=CSRPortPCFrame.CSRPortPCFrame.cleared _ _ _ G (or_intror F0) Open.
   cbn [walk] in H |- *. rewrite R F0 in H |- *. exact H.
 have Clean:clean x by rewrite /clean R F0.
 have Old:=Prior F0.
 cbn [walk]. rewrite R F0. apply (ranked_enqueue _ _ _ _ Clean).
 case P:(pop x).
 - have [p [Q [_ Target]]]:=Read P.
   have Start:base y (x::past)=predicted p.
   { unfold base. by rewrite (proj1 G) /arriving R F0 P Target. }
   rewrite Start Q. rewrite Q in Old. cbn [drop delta]. rewrite drop0. exact (proj2 Old).
 by rewrite (CSRPortPCFrame.CSRPortPCFrame.hold _ _ _ G R F0 Open P) /delta drop0.
Qed.

Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Definition ranked_linked stores:=
 if stores is x::past then ranked_tracked x past else True.
Theorem history start xs final stores:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest -> ranked_linked stores.
Proof.
 move=> Init Log. induction Log as [|p prev prior i states st Tail IH Eval Root].
 - move=> _ _. exact Logic.I.
 move=> rest Split.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split -cats1 -catA.
 have [w _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root w) in Root. have E:=Some_inj Root. subst st.
 destruct prior as [|x past].
 - have Old:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   subst prev.
   change (ranked_tracked (lane_store w) [::]).
   move=> _. change (base (lane_store w) [::]=boot).
   unfold base,occupied. rewrite (CSRPortPCClock.CSRPortPCClock.initial_bit w _ Init).
   change (CSRPortPCAdjacency.CSRPortPCAdjacency.pending [::lane_store w]=boot).
   cbn [CSRPortPCAdjacency.CSRPortPCAdjacency.pending].
   by rewrite (CSRPortPCObserved.CSRPortPCObserved.idle w _ Init).
 have Here:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval (view_root w).
 have [Gates Bus]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Here.
 exact (ranked_advance x (lane_store w) past (IH _ Cut) Gates Bus).
Qed.

Theorem source start xs final y x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 CSRPortPCEntry.CSRPortPCEntry.ready y ->pop x=true ->clean x ->
 exists src pre,CSRPortPCSelected.CSRPortPCSelected.selected y x past src pre /\
 owns past src pre /\
 pc (C.fit (Fuint 39) (Store.acc 8977%num x))=address src /\
 (if fires y then pc (Store.acc 8406%num x) else pending (x::past))=end_pc pre.
Proof.
 move=> Init Split Log Ready Pop Clean.
 have [[_ [Fire [Active [Issue _]]]] Bus]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Log.
 have [p [prev [i [w [Tail [_ [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [pkt [Queue [Address _]]]:=Bus Pop.
 have Good:=Clean. rewrite /clean negb_or in Good. have [A B]:=andP Good.
 have H:=history _ _ _ _ Init Tail _ Cut (negbTE B).
 change (ranked_links past (base x past) (walk past) (tip past)) in H.
 rewrite Queue in H. cbn [ranked_links] in H.
 have [after [before [Slice [Nil [Ok [Push [Eq Rank]]]]]]]:=proj1 H.
 have History:=Tail. rewrite Slice in History.
 have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix
   _ _ _ (pkt::before) (x::after) _ _ _ Cut History.
 have [src [[pre [post [Path [Quiet [Live [Fired Target]]]]]] PC]]:=
    CSRPortPCSelected.CSRPortPCSelected.seat _ _ _ Run _ _ _ _ _ _ Init Left Old Push.
 exists src,pre. split.
 - split;first exact Ready. split;first exact Pop. split;first exact Clean.
   exists pkt,after,before,post. exact (conj Queue (conj Slice (conj Nil (conj Ok (conj Push
     (conj Path (conj Quiet (conj Live Fired)))))))).
 split.
 - exists pkt,before. split.
   + rewrite -Rank Slice. exact (index _ _ _ _ Push).
   rewrite Path. exact (latest_input _ _ _ Quiet Fired).
 split;first by rewrite Address PC.
 rewrite -Target -Eq /base Fire (negbTE A) (negbTE B).
 case L:(launched x);first by rewrite (Active L).
 case O:(occupied x);last reflexivity.
 by rewrite (Issue Pop O) in L.
Qed.
End Run.
End PCRanked.

Module ScopePCSelected.
Import CSRPortPCSelected.CSRPortPCSelected.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan CSRPortPCFrame.CSRPortPCFrame
 CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCToken.CSRPortPCToken CSRPortPCSeat.CSRPortPCSeat CSRPortPCIntakeSpan.CSRPortPCIntakeSpan.
Definition usable choices inputs:=
 forall start xs final y x past rest src pre,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 CSRPortPCSelected.CSRPortPCSelected.selected y x past src pre ->PCRanked.owns past src pre ->ScopePCEntry.used choices inputs start (y::x::past) -> end_pc pre=address src.
Section Trace.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.

Theorem issued:usable choices inputs ->ScopePCEntry.issued choices inputs.
Proof.
 move=> Source start xs final y x past rest Init Split Log Use Ready Hit.
 have Pop:pop x=true by rewrite /pop Hit.
 have [[Arrive _] _]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Log.
 have On:occupied y=true by rewrite /occupied (proj1 Ready).
 rewrite Arrive /CSRPortPCXGate.CSRPortPCXGate.arriving in On.
 have /andP[Clean _]:=On.
 have Ok:clean x by rewrite /clean negb_or.
 have [src [pre [Owner [Rank [Front Back]]]]]:=PCRanked.source _ _ _ Run _ _ _ _ _ _ _ Init Split Log Ready Pop Ok.
 rewrite Front Back. exact (Logic.eq_sym (Source _ _ _ _ _ _ _ _ _ Init Split Log Owner Rank Use)).
Qed.
End Trace.
End ScopePCSelected.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCIBFCells CSRPortPCIBFFlush CSRPortPCIBFMode CSRPortPCIBFBridge CSRPortPCIBFStep
 CSRPortPCClock CSRPortPCIntake CSRPortPCIntakeReplay CSRPortPCIBFPulse CSRPortPCFIFO
 CSRPortPCResolved77 CSRPortPCReplay CSRPortPCObserved.
From NutFixed Require Import CSRPortPCIBFTrace CSRPortIFUOrdered CSRPortIFUFire CSRPortIFUAlignment
 CSRPortIFUStableHistory CSRPortIFUPop CSRPortPCFetchTrace CSRPortPCFetchFrontier
 CSRPortPCFetchWalk CSRPortPCFetchSuffix CSRPortPCIBFGo.
From NutFixed Require Import CSRPortPCIBFPhase CSRPortPCIntakeSpan.
From NutFixed Require Import CSRPortIFULatest CSRPortPCSelected CSRPortPCSeat CSRPortPCEntry
 CSRPortPCObservedFuture CSRPortPCFuture CSRPortPCResolvedViews CSRPortModeTime.

Module ScopeIFUSuccessor.
Import CSRPortIFUSuccessor.CSRPortIFUSuccessor.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCSelected.CSRPortPCSelected
 CSRPortIFULatest.CSRPortIFULatest.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition applicable choices inputs:=forall start y x past src pre event prior m,
 window choices inputs start y x past src pre event prior ->
 PCRanked.owns past src pre ->ScopePCEntry.used choices inputs start (y::x::past) ->
 Store.acc 86762%num event=CSRPortPCIBFMode.CSRPortPCIBFMode.code m ->
 CSRPortIFUFire.CSRPortIFUFire.fragments m event.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Traps:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Hypothesis Rule:applicable choices inputs.
Theorem delivered:ScopePCSelected.usable choices inputs.
Proof.
 move=> start xs final y x past rest src pre Init Split Log Owner Rank Use.
 have Recent:latest pre.
 { apply CSRPortIFUSuccessor.CSRPortIFUSuccessor.previous. move=> event prior Earlier m.
   refine (Rule start y x past src pre event prior m _ Rank Use).
   exists xs,final,rest. exact (conj Init (conj Split (conj Log (conj Owner Earlier)))). }
 have [q [st [r [Left At]]]]:=CSRPortIFUSuccessor.CSRPortIFUSuccessor.logged _ _ _ _ _ _ _ _ _ _ _ Split Log Owner.
 move:Owner=>[_ [_ [_ [p [after [before0 [post [_ [_ [_ [_ [_ [_ [_ [Good Fired]]]]]]]]]]]]]]].
 rewrite /CSRPortPCSeat.CSRPortPCSeat.fresh negb_or in Good.
 have [Low Clear]:=andP Good.
 exact (CSRPortIFULatest.CSRPortIFULatest.stream _ _ _ Run Traps _ _ _ _ _ _ Init Left At Recent
    (negbTE Low) (negbTE Clear) Fired).
Qed.
Theorem issue:ScopePCEntry.issued choices inputs.
Proof. exact (ScopePCSelected.issued _ _ _ Run delivered). Qed.
End Run.
End ScopeIFUSuccessor.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCIBFCells NutFixed.CSRPortPCIBFFlush NutFixed.CSRPortPCIBFMode NutFixed.CSRPortPCIBFBridge NutFixed.CSRPortPCIBFStep NutFixed.CSRPortPCClock NutFixed.CSRPortPCIntake NutFixed.CSRPortPCIntakeReplay NutFixed.CSRPortPCIBFPulse NutFixed.CSRPortPCFIFO NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCReplay NutFixed.CSRPortPCObserved.



Import NutFixed.CSRPortPCIBFTrace NutFixed.CSRPortIFUOrdered NutFixed.CSRPortIFUFire NutFixed.CSRPortIFUAlignment NutFixed.CSRPortIFUStableHistory NutFixed.CSRPortIFUPop NutFixed.CSRPortPCFetchTrace NutFixed.CSRPortPCFetchFrontier NutFixed.CSRPortPCFetchWalk NutFixed.CSRPortPCFetchSuffix NutFixed.CSRPortPCIBFGo.


Import NutFixed.CSRPortPCIBFPhase NutFixed.CSRPortPCIntakeSpan.
Import NutFixed.CSRPortIFULatest NutFixed.CSRPortPCSelected NutFixed.CSRPortPCSeat NutFixed.CSRPortPCEntry NutFixed.CSRPortPCObservedFuture NutFixed.CSRPortPCFuture NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortModeTime.

From NutFixed Require Import CSRPortIFUSuccessor CSRPortIFUForcedBoundary CSRPortIFUWaitPosition
 CSRPortIFUJumpHistory CSRPortIFUControl CSRPortIFURequests CSRPortIFULine CSRPortIFUPredictRoute
 CSRPortPCIBFPorts CSRPortIFUOffsets.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import CSRPortPCIntakeSpan CSRPortPCResolved CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFStep CSRPortPCIntake.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUOffsets CSRPortIFURequests
 CSRPortIFUCursor CSRPortPCFetchFrontier CSRPortIFUPull CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUAlignment CSRPortIFUGoCases CSRPortIFUAddress
 CSRPortPCIBFResult CSRPortPCIBFForecast CSRPortPCIBFOffset.
From NutFixed Require Import CSRPortIFUCrossLatch CSRPortIFUFire CSRPortIFUCrossState
 CSRPortIFUNextRegion CSRPortPCIBFCommands.
From NutFixed Require Import RFPortObservation CSRPortIFUCrossHistory CSRPortIFUWaitFailure CSRPortPCProtocol
 CSRPortIFUStableHistory CSRPortPCFetchTrace CSRPortIFUOrdered CSRPortPCFetchSuffix CSRPortPCFetchWalk.
From NutFixed Require Import CSRPortIFUDeferredHistory CSRPortIFUHistorical91 CSRPortIFUForcedOrigin
 CSRPortIFURequestOwner CSRPortIFURequests CSRPortIFUPredictRoute CSRPortIFUControl CSRPortIFULine
 CSRPortIFUGoCases CSRPortIFUBoundaryFacts CSRPortPCChoice.
From NutFixed Require Import CSRPortIFUHalf CSRPortIFUHalfHistory CSRPortIFUSequenceProof
 CSRPortIFUHalfStep CSRPortIFUAdvance CSRPortIFULower.
From NutFixed Require Import CSRPortIFUWaitPosition.
Module PCDeferredOrigin.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFResult.CSRPortPCIBFResult
 ActualFlatEdgeView ActualRegisterLane.
Import CSRPortIFUCrossState.CSRPortIFUCrossState CSRPortIFUFire.CSRPortIFUFire.
Import CSRPortIFUWaitFailure.CSRPortIFUWaitFailure LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortIFUHalf.CSRPortIFUHalf.
Import CSRPortIFUWaitPosition.CSRPortIFUWaitPosition.
Definition waiting choices inputs start y past:=
 exists x pre post n,
 past=post++x::pre /\ here n=true /\ Store.acc 86762%num x=code n /\
 cold x=false /\ clear x=false /\ special x=true /\ deq x=false /\
 Store.acc 86756%num y=put (Store.acc 86767%num x) /\
 queued past=queued (x::pre) /\
 CSRPortIFUHistorical91.CSRPortIFUHistorical91.failed_at choices inputs start x pre.
Theorem necessary choices inputs result start xs final rest y past:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 Store.acc 86762%num y=code Wait -> cold y=false ->fire y=true ->
 ~ fragments Wait y ->waiting choices inputs start y past.
Proof.
 move=> Run Stable Init Split Log Mode Warm Fire Bad.
 have [x [pre [post [n [Eq [Here [Before [W [Clean [E [Word [Queue Risk]]]]]]]]]]]]:=
  CSRPortIFUDeferredHistory.CSRPortIFUDeferredHistory.actual _ _ _ _ _ _ _ _ _ Wait
   Run Stable Init Split Log Mode Logic.eq_refl Warm Fire Bad.
 change (special x=true) in E.
 exists x,pre,post,n.
 refine (conj Eq (conj Here (conj Before (conj W (conj Clean _))))).
 rewrite Eq in Log.
 have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _ (x::pre) (y::post) _ _ _ Split Log.
 change (deq x=false \/ lower x \/ branch x) in Risk.
 have No:deq x=false.
 { case Pop:(deq x);last reflexivity.
   have Neg:~branch x:=CSRPortIFUSequenceProof.CSRPortIFUSequenceProof.accepted
      _ _ _ _ _ _ _ _ _ _ Run Stable Init Left Old Before Here Clean E Pop.
   have Valid:=CSRPortIFUHalfHistory.CSRPortIFUHalfHistory.retained _ _ _ Run Stable _ _ Init _ _ _ _ Left Old W.
   have Read:=CSRPortIFUHalfHistory.CSRPortIFUHalfHistory.ready_at _ _ _ Run Stable _ _ _ _ _ _ Init Left Old.
   have [p [prev [i [v [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
   subst x. exfalso. case:Risk=>[Stop|[Low|Off]].
   - by rewrite Pop in Stop.
   - exact (upper v n pre Before Here Read Valid E Neg Low).
   exact (Neg Off). }
 exact (conj E (conj No (conj Word (conj Queue (CSRPortIFUHistorical91.CSRPortIFUHistorical91.past_fault
     _ _ _ _ _ _ _ _ _ _ Run Init Left Old Before Here W Clean E No))))).
Qed.
End PCDeferredOrigin.

Module ScopeIFUConflicts.
Import CSRPortIFUConflicts.CSRPortIFUConflicts.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortIFUSuccessor.CSRPortIFUSuccessor CSRPortIFUOffsets.CSRPortIFUOffsets.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition risk choices inputs start event prior m:=match m with
 |Idle|Extra=>forced event prior
 |Wait=>PCDeferredOrigin.waiting choices inputs start event prior
 |Jump=>duplicate event prior /\
    Store.acc 86754%num event=put (Store.acc 81781%num event)
 end.
Definition avoided choices inputs:=forall start y x past src pre event prior m,
 window choices inputs start y x past src pre event prior ->
 PCRanked.owns past src pre ->ScopePCEntry.used choices inputs start (y::x::past) ->
 Store.acc 86762%num event=code m ->
 ~risk choices inputs start event prior m.
Theorem derive choices inputs result:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 avoided choices inputs ->ScopeIFUSuccessor.applicable choices inputs.
Proof.
 move=> Run Stable No start y x past src pre event prior m Window Rank Use Mode.
 have Ex:=No _ _ _ _ _ _ _ _ _ Window Rank Use Mode.
 move:Window=>[xs [final [rest [Init [Split [Log [Owner [wait [Eq [_ [Warm [Clean Fire]]]]]]]]]]]].
 have [q [st [r [Left Old]]]]:=CSRPortIFUSuccessor.CSRPortIFUSuccessor.logged _ _ _ _ _ _ _ _ _ _ _ Split Log Owner.
 rewrite Eq in Old.
 have [p [st0 [r0 [Cut At]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix
   _ _ _ (event::prior) (src::wait) _ _ _ Left Old.
 destruct m.
 - exact (regular _ _ _ _ _ _ _ _ _ Idle Run Stable Init Cut At Mode Clean Logic.eq_refl Ex).
 - exact (regular _ _ _ _ _ _ _ _ _ Extra Run Stable Init Cut At Mode Clean Logic.eq_refl Ex).
 - unfold CSRPortIFUFire.CSRPortIFUFire.fragments.
   apply/eqP. apply/negPn/negP=> /eqP Fail. apply Ex.
   exact (PCDeferredOrigin.necessary _ _ _ _ _ _ _ _ _ Run Stable Init Cut At Mode Warm Fire Fail).
 unfold CSRPortIFUFire.CSRPortIFUFire.fragments.
 apply/eqP. apply/negPn/negP=> /eqP Fail. apply Ex.
 have [v [post [older [Cut0 [J [Pop [Head [Saved Miss]]]]]]]]:=
   CSRPortIFUJumpHistory.CSRPortIFUJumpHistory.necessary _ _ _ Run Stable _ _ _ _ _ _ Init Cut At Mode Warm Fire Fail.
 split;last exact Saved.
 exists v,post,older. exact (conj Cut0 (conj J (conj Pop (conj Head Miss)))).
Qed.
End ScopeIFUConflicts.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
Import NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture.
From NutFixed Require CSRPortIFUFutureEven.
Module ScopeIFUFutureEven.
Import CSRPortIFUFutureEven.CSRPortIFUFutureEven.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCObserved.CSRPortPCObserved.
Import CSRPortPCFuture.CSRPortPCFuture.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Issue:ScopePCEntry.issued choices inputs.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma previous_bit xs rest final u w past:
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::past) ->
 (observing u \/ lsb (pending (w::past))=false) ->
 lsb (pending past)=false.
Proof.
 move=> Split Log Use.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W [Q _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 subst u w.
 have Live:fires (lane_store wv)=true \/ lsb (pending past)=false.
 { case:Use=>[[Checker|Commit]|Even].
   - left. by rewrite -(proj2 (pulse wv uv)) Checker.
   - left. by rewrite -(proj1 (pulse wv uv)).
   - cbn [pending] in Even. case:(fires (lane_store wv)) Even;auto. }
 case:Live=>[Live|Done];last exact Done.
 destruct past as [|x past].
 - have Same:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Old Logic.eq_refl).
   subst prev1. by rewrite (idle wv _ Init) in Live.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old. subst x.
 have Cut:samples inputs=cat q (j::i::rest) by rewrite Split P Q -!cats1 -!catA.
 have Ready:=entry xv wv uv Live.
 have Eq:=ScopePCEntry.history _ _ _ _ _ _ Issue Init Old _ Cut (ScopePCEntry.Commit _ _ _ _ _ _ _ _ _ _ Split Log Live) Ready.
 have Aligned:=CSRPortIFUReadyEven.CSRPortIFUReadyEven.history _ _ _ _ _ _ _ Run Init Old _ Cut Ready.
 by rewrite -Eq.
Qed.
Lemma earlier_bit u past middle:
 forall xs rest final newest, samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (newest::(middle++u::past)) ->
 (observing newest \/ lsb (pending (middle++u::past))=false) ->
 lsb (pending past)=false.
Proof.
 induction middle as [|v middle IH];move=> xs rest final newest Split Log Use.
 - exact (previous_bit _ _ _ _ _ _ Split Log Use).
 have Even:=previous_bit _ _ _ newest v (middle++u::past) Split Log Use.
 have [p [prev [i [uv [Tail [_ [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 exact (IH _ _ _ v Cut Tail (or_intror Even)).
Qed.
Theorem effective u w x past:
 fires w=true -> later choices inputs start (u::w::x::past) ->
 lsb (next w (x::past))=false.
Proof.
 move=> Live [xs [rest [final [newest [middle [Split [Log On]]]]]]].
 have E:=earlier_bit u (w::x::past) middle _ _ _ _ Split Log (or_introl On).
 by cbn [pending] in E; rewrite Live in E.
Qed.
End Run.
End ScopeIFUFutureEven.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
Import NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture.
Import NutFixed.CSRPortIFUFutureEven NutFixed.CSRPortIFUQueueEven NutFixed.CSRPortIFUJumpTarget NutFixed.CSRPortPCIBFPorts.
From NutFixed Require CSRPortIFUObservedSum.
Module ScopeIFUObservedSum.
Import CSRPortIFUObservedSum.CSRPortIFUObservedSum.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCObserved.CSRPortPCObserved.
Import CSRPortPCFuture.CSRPortPCFuture.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Issue:ScopePCEntry.issued choices inputs.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Theorem execute_low xs final u w x past:
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true -> later choices inputs start (u::w::x::past) ->
 lsb (CSRPortPCRedirect.CSRPortPCRedirect.execute x)=false.
Proof.
 move=> Log Live Later.
 have Bit:=ScopeIFUFutureEven.effective _ _ _ Run Issue _ Init _ _ _ _ Live Later.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 by rewrite -(CSRPortPCRedirect.CSRPortPCRedirect.observed xv wv uv past Live).
Qed.
Theorem jump_low xs final u w x past:
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true -> later choices inputs start (u::w::x::past) ->
 Store.acc 8367%num x=zeros 3 ->
 Store.acc 8409%num x=[::true] -> Store.acc 8351%num x=[::false] ->
 CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.coded x ->
 is_zero (Store.acc 77895%num x)=true ->
 lsb (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.sum x)=false.
Proof.
 move=> Log Live Later U Ready Clean Op No.
 have Bit:=execute_low _ _ _ _ _ _ Log Live Later.
 have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst x.
 rewrite (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.jump xv U Ready Clean Op) No in Bit.
 change (lsb (pc (C.fit (Fuint 39) (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.sum (lane_store xv))))=false) in Bit.
 by rewrite CSRPortIFUQueueEven.CSRPortIFUQueueEven.pc_low in Bit.
Qed.
End Run.
End ScopeIFUObservedSum.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
Import NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture.
Import NutFixed.CSRPortIFUFutureEven NutFixed.CSRPortIFUQueueEven NutFixed.CSRPortIFUJumpTarget NutFixed.CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUObservedSum CSRPortPCDestination CSRPortPCJumpSources
 CSRPortPCSumWidth CSRPortPCIBFPorts.
From NutFixed Require CSRPortPCJumpObserved.
Module ScopePCJumpObserved.
Import CSRPortPCJumpObserved.CSRPortPCJumpObserved.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCObserved.CSRPortPCObserved CSRPortPCFuture.CSRPortPCFuture
 CSRPortPCJumpSources.CSRPortPCJumpSources CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem actual choices inputs result start xs final u w x past:
 generated_lo_run choices inputs=Some result ->ScopePCEntry.issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->later choices inputs start (u::w::x::past) ->
 jump x u ->(step x u <-> canonical (projected u)).
Proof.
 move=> Run Issue Init Log Live Later [Unit [Valid [Clean [Coded [Quiet [NE [Route Src]]]]]]].
 have Bit:=ScopeIFUObservedSum.jump_low _ _ _ Run Issue _ Init
   _ _ _ _ _ _ Log Live Later Unit Valid Clean Coded Quiet.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 rewrite /step NE Route (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.jump xv Unit Valid Clean Coded)
    Quiet /CSRPortPCIBFPorts.CSRPortPCIBFPorts.put !(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low 39).
 exact (choice (ActualEdgeSnapshot.snap uv) _ _ Src Bit).
Qed.
End ScopePCJumpObserved.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
Import NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture.
Import NutFixed.CSRPortIFUFutureEven NutFixed.CSRPortIFUQueueEven NutFixed.CSRPortIFUJumpTarget NutFixed.CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUObservedSum CSRPortIFUActualChoice CSRPortPCTrapTarget.
From NutFixed Require CSRPortPCTrapObserved.
Module ScopePCTrapObserved.
Import CSRPortPCTrapObserved.CSRPortPCTrapObserved.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture
 CSRPortPCTrapTarget.CSRPortPCTrapTarget CSRPortIFUActualChoice.CSRPortIFUActualChoice.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem actual choices inputs result start xs final u w x past:
 generated_lo_run choices inputs=Some result ->ScopePCEntry.issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->later choices inputs start (u::w::x::past) ->
 flag x 76463%num=false -> is_zero (Store.acc 78351%num x)=true ->
 is_zero (Store.acc 77895%num x)=false ->
 lsb (vector x)=false.
Proof.
 move=> Run Issue Init Log Live Later Fence Sat Trap.
 have Bit:=ScopeIFUObservedSum.execute_low _ _ _ Run Issue _ Init _ _ _ _ _ _ Log Live Later.
 have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst x.
 have A:Store.acc 78443%num (lane_store xv)=low 39 (vector (lane_store xv)):=computed (ActualEdgeSnapshot.snap xv).
 rewrite (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual xv) /address Fence Sat Trap in Bit.
 change (lsb (pc (C.fit (Fuint 39) (Store.acc 78443%num (lane_store xv))))=false) in Bit.
 rewrite CSRPortIFUQueueEven.CSRPortIFUQueueEven.pc_low A in Bit.
 move:Bit. by case:(vector (lane_store xv))=>[|b t] //;rewrite low_cons.
Qed.
End ScopePCTrapObserved.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
Import NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture.
Import NutFixed.CSRPortIFUFutureEven NutFixed.CSRPortIFUQueueEven NutFixed.CSRPortIFUJumpTarget NutFixed.CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortPCSequential CSRPortPCStride CSRPortPCBranch CSRPortPCFixed
 CSRPortIFUBranchAdvance CSRPortPCJumpObserved CSRPortPCJumpSources CSRPortPCSumWidth.
From NutFixed Require CSRPortPCRegular.
Module ScopePCRegular.
Import CSRPortPCRegular.CSRPortPCRegular.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture
 CSRPortPCObserved.CSRPortPCObserved CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem criterion choices inputs result start xs final u w x past target:
 generated_lo_run choices inputs=Some result ->ScopePCEntry.issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 ordered (w::x::past) -> fires w=true ->later choices inputs start (u::w::x::past) ->
 dispatch x u target ->(step x u <-> target).
Proof.
 move=> Run Issue Init Log Prior Fire Later Kind.
 have Live:=active _ _ _ _ _ _ _ Log Fire.
 destruct Kind as [Lin|Taken|Jump].
 - exact (CSRPortPCStride.CSRPortPCStride.criterion _ _ _ _ _ _ _ _ _ Init Log Prior Live Fire Lin).
 - exact (CSRPortPCBranch.CSRPortPCBranch.actual _ _ _ _ _ _ _ _ Log Prior Live Taken).
 exact (ScopePCJumpObserved.actual _ _ _ _ _ _ _ _ _ _ Run Issue Init Log Fire Later Jump).
Qed.
End ScopePCRegular.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
Import NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture.
Import NutFixed.CSRPortIFUFutureEven NutFixed.CSRPortIFUQueueEven NutFixed.CSRPortIFUJumpTarget NutFixed.CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortPCTrapRule CSRPortPCTrapAnchor CSRPortPCTrapStored
 CSRPortPCTrapTarget CSRPortPCTrapReference CSRPortPCTrapObserved CSRPortPCMtvec CSRPortPCSumWidth
 CSRPortStored CSRPortData CSRPortPhysical CSRPortAnchors.
From NutFixed Require CSRPortPCTrapMatch.
Module ScopePCTrapMatch.
Import CSRPortPCTrapMatch.CSRPortPCTrapMatch.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture CSRPortPCObserved.CSRPortPCObserved
 CSRPortPCTrapTarget.CSRPortPCTrapTarget CSRPortPCTrapReference.CSRPortPCTrapReference
 CSRPortPCTrapStored.CSRPortPCTrapStored CSRPortPCTrapRule.CSRPortPCTrapRule
 CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem criterion inputs result start xs past:
 generated_lo_run choices inputs=Some result ->ScopePCEntry.issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs s2 (z::lane_store w::x::past) ->
 fires (lane_store w)=true ->later choices inputs start (z::lane_store w::x::past) ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 selected x z ->delegated x z ->anchor x p1 s0 s1 ->
 (step x z <-> limits z).
Proof.
 move=> Run Issue Init Log Fire Later WB Sel Same Prior.
 have Link:=CSRPortPCTrapAnchor.CSRPortPCTrapAnchor.actual v w u WB Same Prior.
 have Bit:=ScopePCTrapObserved.actual _ _ _ _ _ _ _ _ _ _ Run Issue Init Log Fire Later
   (proj1 Sel) (proj1 (proj2 Sel)) (proj1 (proj2 (proj2 Sel))).
 have M:=CSRPortPCMtvec.CSRPortPCMtvec.actual _ _ _ _ _ _ _ Init Log.
 rewrite (precise v u Sel Link). exact (CSRPortPCTrapMatch.CSRPortPCTrapMatch.bounds _ _ Link Bit M).
Qed.
End Edges.
End ScopePCTrapMatch.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
Import NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture.
Import NutFixed.CSRPortIFUFutureEven NutFixed.CSRPortIFUQueueEven NutFixed.CSRPortIFUJumpTarget NutFixed.CSRPortPCIBFPorts.
Import NutFixed.CSRPortPCRegular NutFixed.CSRPortPCEpcRule NutFixed.CSRPortPCEpcTarget NutFixed.CSRPortPCEpcAnchor NutFixed.CSRPortPCTrapRule NutFixed.CSRPortPCTrapStored NutFixed.CSRPortPCTrapMatch NutFixed.CSRPortPCSumWidth NutFixed.CSRPortData NutFixed.CSRPortStored.



Module ScopePCFlowCases.
Import CSRPortPCFlowCases.CSRPortPCFlowCases.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture CSRPortPCObserved.CSRPortPCObserved
 CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem exact_case inputs result start xs past test:
 generated_lo_run choices inputs=Some result ->ScopePCEntry.issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs s2 (z::lane_store w::x::past) ->
 ordered (lane_store w::x::past) ->
 fires (lane_store w)=true ->later choices inputs start (z::lane_store w::x::past) ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 route x z p1 s0 s1 test ->(step x z <-> test).
Proof.
 move=> Run Issue Init Log Prior Fire Later WB Cases.
 destruct Cases as [t Regular|Sel Same Prev|super Ret Warm Anchor].
 - exact (ScopePCRegular.criterion _ _ _ _ _ _ _ _ _ _ _ Run Issue Init Log Prior Fire Later Regular).
 - exact (ScopePCTrapMatch.criterion v w u _ _ _ _ _ Run Issue Init Log Fire Later WB Sel Same Prev).
 exact (CSRPortPCEpcRule.CSRPortPCEpcRule.precise v w u super WB Ret Warm Anchor).
Qed.
End Edges.
Definition execute old choices inputs:=
 forall start xs final u w x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 RFJointCycle.all_before old (w::x::past) -> ordered (w::x::past) -> fires w=true -> CSRPortPCFuture.CSRPortPCFuture.later choices inputs start (u::w::x::past) -> step x u.
Theorem derived old choices inputs result:
 generated_lo_run choices inputs=Some result ->ScopePCEntry.issued choices inputs ->CSRPortPCSources.resolved old choices inputs ->
 execute old choices inputs.
Proof.
 move=> Run Issue Check start xs final u w x past rest Init Split Log Earlier Prior Fire Later.
 have [p [s1 [i2 [uv [Tail [U [P WB]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W [Q Mid]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X [T EX]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst u w x xs p q.
 have [Reserved|[[test [Case Bound]]|Cross]]:=Check start r final rest past older i0 s0 i1 s1 i2 xv wv uv Init Split Pre EX Mid WB Log Earlier Prior Fire Later.
 1:exact (proj2 (PCReservedChoice.execute_case xv _ (proj1 Reserved)) (proj2 Reserved)).
 2:exact (PCCollision.execute_case xv uv Cross).
 exact (proj2 (exact_case xv wv uv _ _ _ _ _ _ Run Issue Init Log Prior Fire Later WB Case) Bound).
Qed.
End ScopePCFlowCases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoRunPrefixSamples NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
Import NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCPulse NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect.



Import NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture.
From NutFixed Require CSRPortPCObservedFuture.
Module ScopePCObservedFuture.
Import CSRPortPCObservedFuture.CSRPortPCObservedFuture.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCObserved.CSRPortPCObserved.
Definition source old choices inputs :=
 forall start xs final u w past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::past) ->
 RFJointCycle.all_before old (w::past) -> adjacent past -> targets (w::past) ->
 fires w=true -> pending past=head w /\ (ordered (w::past) -> CSRPortPCFuture.CSRPortPCFuture.later choices inputs start (u::w::past) -> control u w past).
Theorem derive old choices inputs:
 ScopePCEntry.issued choices inputs -> ScopePCFlowCases.execute old choices inputs ->
 source old choices inputs.
Proof.
 move=> Issue Rule start xs final u w prior rest Init Split Log Earlier A B Live.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W [Q _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 subst u w. destruct prior as [|x past].
 - have Same:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Old Logic.eq_refl).
   subst prev1. by rewrite (idle wv _ Init) in Live.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old. subst x.
 have Cut:samples inputs=cat q (j::i::rest) by rewrite Split P Q -!cats1 -!catA.
 have IH:=ScopePCEntry.history _ _ _ _ _ _ Issue Init Old _ Cut (ScopePCEntry.Commit _ _ _ _ _ _ _ _ _ _ Split Log Live).
 split.
 - rewrite /head (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv (negbTE (Logic.eq_trans (proj1 (pulse wv uv)) Live))).
   exact (Logic.eq_sym (IH (entry xv wv uv Live))).
 move=> Ordered More.
 have [PC _]:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Ordered.
 have Step:=Rule _ _ _ _ _ _ _ _ Init Split Log Earlier Ordered Live More.
 unfold step in Step. rewrite PC in Step.
 unfold control. rewrite (CSRPortPCRedirect.CSRPortPCRedirect.observed xv wv uv past Live). exact Step.
Qed.
End ScopePCObservedFuture.

From NutFixed Require CSRPortIFUFuture.
Module CSRPortPCChecked.
Import CheckerRows.CheckerRows.
(* The obligations refer to particular accepted IBF fragments and actual
   instruction windows with a later observation. Neither is an input axiom. *)
Definition obligations old choices inputs:=
 ScopeIFUConflicts.avoided choices inputs /\
 CSRPortPCSources.resolved old choices inputs.
Theorem source old choices inputs result:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 obligations old choices inputs ->
 ScopePCObservedFuture.source old choices inputs.
Proof.
 move=> Run Along [Windows Cases].
 have Traps:=CSRPortIFUFuture.CSRPortIFUActual.traps choices inputs Along.
 have Fragments:=ScopeIFUConflicts.derive choices inputs result Run Traps Windows.
 have Issue:=ScopeIFUSuccessor.issue choices inputs result Run Traps Fragments.
 have Steps:=ScopePCFlowCases.derived old choices inputs result Run Issue Cases.
 exact (ScopePCObservedFuture.derive old choices inputs Issue Steps).
Qed.
End CSRPortPCChecked.

From NutFixed Require CSRPortPCIndirectLeft.

From NutFixed Require Import RFPortRun RFPortJointCycle.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoInputKeys NutProof.LoEvalInputs NutProof.LoExpressionFacts NutProof.LoRunPrefixSamples NutProof.LoRootInstances NutProof.LoRFRegisterFacts NutProof.LoRFInitializationFacts NutProof.TLBRegisterProjection NutProof.X0ConnectionEquations NutProof.ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
From NutFixed Require Import CSRPortZeroRead CSRPortRS1 CSRPortRS1Bank RFPortReference DUTAdd64Cone ForwardNodes.
Module CSRPortPCDecisionWidths.
Import CheckerRows.CheckerRows.
Definition leaves : seq VarOrder.T := [::].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26317; lo_module_0_stmt_26322; lo_module_0_stmt_26328; lo_module_0_stmt_26332; lo_module_0_stmt_26337; lo_module_0_stmt_26342; lo_module_0_stmt_26347; lo_module_0_stmt_26352; lo_module_0_stmt_26358; lo_module_0_stmt_26365; lo_module_0_stmt_26372; lo_module_0_stmt_26378; lo_module_0_stmt_26384; lo_module_0_stmt_26390; lo_module_0_stmt_26396; lo_module_0_stmt_26397; lo_module_0_stmt_26398; lo_module_0_stmt_26399; lo_module_0_stmt_26400; lo_module_0_stmt_26401; lo_module_0_stmt_26402; lo_module_0_stmt_26403; lo_module_0_stmt_26404; lo_module_0_stmt_26405; lo_module_0_stmt_26406; lo_module_0_stmt_26407; lo_module_0_stmt_26408; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_48189;lo_module_0_stmt_48241].
Definition positions : seq nat := [::26317; 26322; 26328; 26332; 26337; 26342; 26347; 26352; 26358; 26365; 26372; 26378; 26384; 26390; 26396; 26397; 26398; 26399; 26400; 26401; 26402; 26403; 26404; 26405; 26406; 26407; 26408; 26409; 26410; 26411; 26412; 26413; 48189;48241].
Definition required : seq (VarOrder.T * nat) := [::(56167%num,5);(56110%num,5)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : CSRTypePath.CSRTypePath.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := CSRTypePath.CSRTypePath.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := CSRTypePath.CSRTypePath.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : CSRTypePath.CSRTypePath.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := CSRTypePath.CSRTypePath.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified).
Qed.
End CSRPortPCDecisionWidths.
Module CSRPortPCDecisionBank.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFPortReference.ReferenceLayout.
Import CSRPortZeroRead.CSRPortZeroRead CSRPortRS1.CSRPortRS1.
Record column:=Col { output:VarOrder.T; addr:VarOrder.T; bottom:VarOrder.T; body:fexpr VarOrder.T; rows:seq row }.
Definition columns := [::
Col 56181%num 56167%num 56212%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (56156%num))) [::Row 56181%num 19224%num [::true;true;true;true;true];Row 56182%num 19226%num [::false;true;true;true;true];Row 56183%num 19228%num [::true;false;true;true;true];Row 56184%num 19230%num [::false;false;true;true;true];Row 56185%num 19232%num [::true;true;false;true;true];Row 56186%num 19234%num [::false;true;false;true;true];Row 56187%num 19236%num [::true;false;false;true;true];Row 56188%num 19238%num [::false;false;false;true;true];Row 56189%num 19240%num [::true;true;true;false;true];Row 56190%num 19242%num [::false;true;true;false;true];Row 56191%num 19244%num [::true;false;true;false;true];Row 56192%num 19246%num [::false;false;true;false;true];Row 56193%num 19248%num [::true;true;false;false;true];Row 56194%num 19250%num [::false;true;false;false;true];Row 56195%num 19252%num [::true;false;false;false;true];Row 56196%num 19254%num [::false;false;false;false;true];Row 56197%num 19256%num [::true;true;true;true];Row 56198%num 19258%num [::false;true;true;true];Row 56199%num 19260%num [::true;false;true;true];Row 56200%num 19262%num [::false;false;true;true];Row 56201%num 19264%num [::true;true;false;true];Row 56202%num 19266%num [::false;true;false;true];Row 56203%num 19268%num [::true;false;false;true];Row 56204%num 19270%num [::false;false;false;true];Row 56205%num 19272%num [::true;true;true];Row 56206%num 19274%num [::false;true;true];Row 56207%num 19276%num [::true;false;true];Row 56208%num 19278%num [::false;false;true];Row 56209%num 19280%num [::true;true];Row 56210%num 19282%num [::false;true];Row 56211%num 19284%num [::true]];
Col 56124%num 56110%num 56155%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (56156%num))) [::Row 56124%num 19224%num [::true;true;true;true;true];Row 56125%num 19226%num [::false;true;true;true;true];Row 56126%num 19228%num [::true;false;true;true;true];Row 56127%num 19230%num [::false;false;true;true;true];Row 56128%num 19232%num [::true;true;false;true;true];Row 56129%num 19234%num [::false;true;false;true;true];Row 56130%num 19236%num [::true;false;false;true;true];Row 56131%num 19238%num [::false;false;false;true;true];Row 56132%num 19240%num [::true;true;true;false;true];Row 56133%num 19242%num [::false;true;true;false;true];Row 56134%num 19244%num [::true;false;true;false;true];Row 56135%num 19246%num [::false;false;true;false;true];Row 56136%num 19248%num [::true;true;false;false;true];Row 56137%num 19250%num [::false;true;false;false;true];Row 56138%num 19252%num [::true;false;false;false;true];Row 56139%num 19254%num [::false;false;false;false;true];Row 56140%num 19256%num [::true;true;true;true];Row 56141%num 19258%num [::false;true;true;true];Row 56142%num 19260%num [::true;false;true;true];Row 56143%num 19262%num [::false;false;true;true];Row 56144%num 19264%num [::true;true;false;true];Row 56145%num 19266%num [::false;true;false;true];Row 56146%num 19268%num [::true;false;false;true];Row 56147%num 19270%num [::false;false;false;true];Row 56148%num 19272%num [::true;true;true];Row 56149%num 19274%num [::false;true;true];Row 56150%num 19276%num [::true;false;true];Row 56151%num 19278%num [::false;false;true];Row 56152%num 19280%num [::true;true];Row 56153%num 19282%num [::false;true];Row 56154%num 19284%num [::true]]].
Section View.
Variable c:column.
Definition cmp x := @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (size x)) x) (ref (addr c)).
Definition last_row := @Evalidif VarOrder.T (cmp [::false]) (ref 19286%num).
Definition out (xs:seq row) := if xs is r::_ then dest r else (bottom c).
Definition branch r tail := @Emux VarOrder.T (cmp (label r)) (ref (input r)) (ref (out tail)).
Fixpoint net (xs:seq row) : seq C.stmt :=
 if xs is r::tail then @Snode VarOrder.T (dest r) (branch r tail)::net tail
 else [::@Snode VarOrder.T (bottom c) last_row].
Definition route e:=(pick (rows c) (from_nat 5 (index e)) == Some (hold e)).
Definition test := ((addr c,5) \in CSRPortPCDecisionWidths.required) && ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary (@Snode VarOrder.T (addr c) (body c)) &&
 (out (rows c)==output c) && all (ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary) (net (rows c)) &&
 all (fun r=> ((input r,64) \in required) && misses r) (rows c) &&
 (pick (rows c) (zeros 5)==Some 19286%num) && all route lanes.
End View.
Lemma checked_all : all test columns.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp ForwardNodes.ForwardNodes.dictionary columns.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Variable c:column.
Hypothesis known:List.In c columns.
Local Notation s:=(C.current_values state).
Local Notation operand:=(Store.acc (addr c) s).
Lemma ok:test c.
Proof. exact (N.all_list_member _ _ _ _ checked_all known). Qed.
Lemma select_value v : pick (rows c) operand=Some v ->
 Store.acc (output c) s=C.fit (Fuint 64) (Store.acc v s).
Proof.
 have /andP[/andP[/andP[/andP[/andP[/andP[TW _] /eqP Out] Listed] Valid] _] _]:=ok.
 have Incl st:List.In st (net c (rows c))->List.In st lo_module_0_stmts.
 { move=>H. exact (ForwardNodes.ForwardNodes.find_member _ (N.all_list_member _ _ _ _ Listed H)). }
 have Src:=widths snap 19286%num 64 Logic.eq_refl.
 have Idx:=CSRPortPCDecisionWidths.widths snap (addr c) 5 TW.
 have loop xs : (forall st,List.In st (net c xs) -> List.In st lo_module_0_stmts) ->
    all (fun r=> ((input r,64) \in required) && misses r) xs ->
    TE.vtyp (out c xs) te = Fuint 64 /\
    (pick xs operand=Some v -> Store.acc (out c xs) s = C.fit (Fuint 64) (Store.acc v s)).
 { elim:xs=>[|r tail IH] Members Good.
   - have [Ty [word [Eval Eq]]]:=S.nodes snap _ _ (Members (@Snode VarOrder.T (bottom c) (last_row c)) ltac:(by left)).
     cbn [L.type_of_fexpr last_row ref] in Ty,Eq. rewrite Src in Ty Eq.
     split;first exact Ty. cbn [pick out]. case Index:(operand==zeros 5); last discriminate.
     move=> Pick. have Z:=eqP Index. rewrite -(Some_inj Pick).
     cbn [F.formal_value F.formal_value_at L.type_of_fexpr last_row ref cmp] in Eval.
     rewrite Z Idx in Eval. change (Some (Store.acc 19286%num s)=Some word) in Eval.
     by rewrite Eq -(Some_inj Eval).
   - have /andP[/andP[Known _] Rest]:=Good.
     have [T Z]:=IH ltac:(move=>st M;apply Members;right;exact M) Rest.
     have W:=widths snap (input r) 64 Known.
     have [Ty E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Members
       (@Snode VarOrder.T (dest r) (branch c r tail)) ltac:(by left))) Logic.eq_refl.
     unfold branch,cmp,ref in E. rewrite value_mux value_binary !value_ref value_literal in E.
     cbn [L.type_of_fexpr branch ref] in Ty,E. rewrite T W in Ty E.
     rewrite Idx in E. split;first exact Ty.
     cbn [pick out]. case M:(matched_label r operand).
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite -(Some_inj H). exact E.
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite (Z H) in E.
       change (Store.acc (dest r) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc v s))) in E.
       by rewrite fitted_twice in E. }
 rewrite -Out. exact (proj2 (loop (rows c) Incl Valid)).
Qed.
Theorem read values : CSRPortRS1Bank.CSRPortRS1Bank.bank values s -> Store.acc 11599%num s=zeros 64 ->
 Store.acc (output c) s=CSRPortRS1Bank.CSRPortRS1Bank.select values operand.
Proof.
 move=> Prior Zero.
 have /andP[/andP[/andP[/andP[/andP[/andP[TW Node] _] _] _] /eqP Z] Routes]:=ok.
 have Idx:=CSRPortPCDecisionWidths.widths snap (addr c) 5 TW.
 have [Ty [w [_ Eq]]]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ Node).
 have W:size operand=5 by rewrite Eq -Ty Idx fit_uint_low size_low.
 have Enc:=from_nat_to_nat operand. rewrite W in Enc.
 have Bound:=to_nat_bounded operand. rewrite W in Bound.
 rewrite /CSRPortRS1Bank.CSRPortRS1Bank.select. case E:(to_nat operand==0).
 - rewrite (eqP E) in Enc. have H:operand=zeros 5:=Logic.eq_sym Enc.
   have Y:=select_value 19286%num ltac:(by rewrite H).
   rewrite Y (path_value snap _ _ _ _ CSRPortZeroRead.CSRPortZeroRead.route) Zero. reflexivity.
 - have Pos:0<to_nat operand by rewrite lt0n E.
   have [e [Member Id]]:=CSRPortRS1Bank.CSRPortRS1Bank.entry_at _ Pos Bound.
   have Addr:operand=from_nat 5 (index e) by rewrite Id.
   have /eqP Route:=N.all_list_member _ _ _ _ Routes Member.
   have /andP[_ Link]:=N.all_list_member _ _ _ _ CSRPortRS1.CSRPortRS1.checked Member.
   have Y:=select_value (hold e) ltac:(by rewrite Addr).
   by rewrite Y (path_value snap _ _ _ _ Link) fitted_twice dut_fit_uint_low (Prior e Member) Id.
Qed.
End Runtime.
End CSRPortPCDecisionBank.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 RFPortJoint RFPortJointBus RFPortJointReads RFPortJointOperands RFPortJointCycle
 RFPortJointGrant RFPortJointGranted RFPortJointWritePulse RFPortForwardHazard RFPortCSRHistory
 CSRPortPCPulse CSRPortPCXGate CSRPortLoggedPacket CSRPortLoggedGrant CSRPortPCIndirect.
From NutFixed Require Import RFPortJointCycle RFPortForwardOperands RFPortJointBus RFPortJointReads.
Module CSRPortPCDecisionRead.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortPCPulse.CSRPortPCPulse CSRPortPCPattern.CSRPortPCPattern.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma prime old (Valid:RFJoint.proved old) choices init start xs final u w newer x older c :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 List.In c CSRPortPCDecisionBank.columns -> RFJointOperands.access (to_nat (Store.acc (CSRPortPCDecisionBank.addr c) u)) false w newer x older ->
 Store.acc (CSRPortPCDecisionBank.output c) u=Store.acc 76117%num x.
Proof.
 move=> Init Log Earlier K Access.

   have Exec:=RFJointOperands.execution _ _ _ _ _ Log.
   have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
   have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
   have Nonempty:=RFJointOperands.samples _ _ _ _ _ _ Log.
   have X0:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Hist) Nonempty.
   have Old:=RFJointReads.H.prior _ Valid _ _ _ _ _ _ _ Init Hist Log Earlier.
   rewrite (RFJointOperands.bus _ _ _ _ _ _ _ _ _ _ false false _ Init Log Access).
   have H:=CSRPortPCDecisionBank.read Snap c K _ Old X0. rewrite U in H. exact H.
Qed.
Import CSRPortPCDecisionInputs CSRPortPCDecisionReference.
Theorem aligns old (Valid:RFJoint.proved old) choices init start xs final u w x past f:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 RFJointCycle.all_before old (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->fires w=true ->
 CSRPortPCDecisionInputs.issued f u past ->
 lhs u f=Store.acc 76117%num x /\ rhs u f=Store.acc 76116%num x.
Proof.
 move=> Init Log Earlier Live Fire [issue [Issued [LK [RK [LI RI]]]]].
 have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [Tail2 [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [a [b [c [vx [_ [_ [st [te [Snap X]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail2.
 have On:RFForwardHazard.running w by rewrite W;apply CSRPortPCIndirectLeft.CSRPortPCIndirectLeft.running;rewrite -W.
 have [stalls [tail [Split Quiet]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Issued.
 have Grant r:=RFJointGrant.issued _ _ _ (RFJointGranted.actual _ _ _ _ _ _ _ _ _ r Init Log Live)
    stalls issue tail Split Quiet Issued.
 have L:RFJointOperands.access (to_nat (Store.acc (left_id f) u)) false w [::] x past.
 { exists stalls,issue,tail. exact (conj Split (conj Issued (conj LK (conj LI (conj On (Grant false)))))). }
 have Rgt:RFJointOperands.access (right_number f u) true w [::] x past.
 { exists stalls,issue,tail. exact (conj Split (conj Issued (conj RK (conj RI (conj On (Grant true)))))). }
 have Fit r:low 64 (Store.acc (RFJointBus.port false r) x)=Store.acc (RFJointBus.port false r) x.
 { have Cut:=RFJointBus.value Snap false r. cbn zeta in Cut. rewrite X in Cut.
   by rewrite Cut (low_low _ (Logic.eq_refl true:64<=64)). }
 have FL:low 64 (Store.acc 76117%num x)=Store.acc 76117%num x:=Fit false.
 have FR:low 64 (Store.acc 76116%num x)=Store.acc 76116%num x:=Fit true.
 have Compact g:CSRPortPCDecisionInputs.right_number g u=0 ->
    RFJointOperands.access (right_number g u) true w [::] x past ->
    zeros 64=Store.acc 76116%num x.
 { move=> Zero Acc. rewrite Zero in Acc.
   exact (Logic.eq_sym (RFJointOperands.bus _ _ _ _ _ _ _ [::] _ _ false true 0 Init Log Acc)). }
 have Left:lhs u f=Store.acc 76117%num x.
 { have std:RFJointOperands.issued false u w [::] x past ->
    low 64 (Store.acc 30773%num u)=Store.acc 76117%num x.
   { move=> Arg. have E:Store.acc 30773%num u=Store.acc 76117%num x:=
       RFJointOperands.operand _ Valid _ _ _ _ _ _ _ [::] _ _ false false Init Log Earlier Arg.
     by rewrite E FL. }
   destruct f;try exact (std L).
   - have E:Store.acc 56181%num u=Store.acc 76117%num x:=
       prime _ Valid _ _ _ _ _ _ _ [::] _ _ (hd (CSRPortPCDecisionBank.Col 0%num 0%num 0%num (@Eref VarOrder.T 0%num) [::]) CSRPortPCDecisionBank.columns)
          Init Log Earlier ltac:(by left) L.
     by rewrite /lhs E FL.
   - have E:Store.acc 56124%num u=Store.acc 76117%num x:=
       prime _ Valid _ _ _ _ _ _ _ [::] _ _ (nth (CSRPortPCDecisionBank.Col 0%num 0%num 0%num (@Eref VarOrder.T 0%num) [::]) CSRPortPCDecisionBank.columns 1)
          Init Log Earlier ltac:(right;by left) L.
     by rewrite /lhs E FL. }
 split;first exact Left.
 have std:RFJointOperands.issued true u w [::] x past ->
    low 64 (Store.acc 50550%num u)=Store.acc 76116%num x.
 { move=> Arg. have E:Store.acc 50550%num u=Store.acc 76116%num x:=
     RFJointOperands.operand _ Valid _ _ _ _ _ _ _ [::] _ _ false true Init Log Earlier Arg.
   by rewrite E FR. }
 destruct f;try exact (std Rgt).
 - exact (Compact BEQZ Logic.eq_refl Rgt).
 - exact (Compact BNEZ Logic.eq_refl Rgt).
Qed.
End CSRPortPCDecisionRead.

Definition pc_stable_prefix_audit :=
 ((((@CSRPortPCPlainOp.routed,
 (@CSRPortPCTagOverride.controls,
 @CSRPortPCTagTable.standard)),
 ((@CSRPortPCTagTable.full,
 @CSRPortPCTagTable.small),
 (@CSRPortPCTagTable.standard_fu,
 @CSRPortPCTagTable.full_fu))),
 ((@CSRPortPCTagTable.small_fu,
 (@CSRPortPCBranchPredicate.actual,
 @CSRPortPCDecisionGate.taken)),
 ((@CSRPortPCDecisionTypes.widths,
 @CSRPortPCDecisionReference.compared),
 (@CSRPortPCOperandRS.index,
 @CSRPortPCDecisionIndex.standard)))),
 (((@CSRPortPCDecisionIndex.short,
 (@CSRPortPCDecisionFields.left,
 @CSRPortPCDecisionFields.right)),
 ((@CSRPortPCDecisionIssue.issue,
 @CSRPortPCReturnChoice.actual),
 (@PCReferenceMux.selected,
 @PCForwardRange.actual))),
 (((@PCTrapDelivery.delivery,
 @PCXRetControl.resolve),
 (@PCCollision.effect,
 @CSRPortPCSources.derive)),
 ((@ScopePCEntry.history,
 @PCDeferredOrigin.necessary),
 (@CSRPortPCDecisionBank.read,
 @CSRPortPCDecisionRead.aligns))))).
Print Assumptions pc_stable_prefix_audit.
