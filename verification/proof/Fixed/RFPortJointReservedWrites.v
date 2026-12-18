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
From NutFixed Require Import RFPortJointTicket RFPortJointDestination RFPortJointDestFull RFPortJointDestPrime
 RFPortJointDestinationCode RFPortJointDestinationPick RFPortJointSignature RFPortJointSignatureFlags
 RFPortJointSignatureOne RFPortJointSignaturePort RFPortJointDispatch RFPortJointActive RFPortStorage ForwardNodes.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import RFPortJointNoWriter RFPortJointDestBits.
From NutFixed Require Import RFPortJointSignatureMask RFPortJointReservedReference RFPortJointReservedPatterns RFPortJointPrimeWriter.
Module RFJointReservedWrites.
Import RFJointTicket RFJointDestination RFJointDestinationPick RFJointDestinationCode RFJointSignatureOne.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointSignature RFJointSignatureMask RFJointReservedPatterns.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition sr:=WriteRow [::55526%num;55601%num] (Some 55592%num) 0 55634%num.
Definition pr:=WriteRow [::55658%num;55673%num] None 2 55672%num.
Definition ur:=WriteRow [::55862%num;55937%num] (Some 19664%num) 0 55970%num.
Lemma ready: RFJointPrimeWriter.compressed sr /\ RFJointNoWriter.direct ur.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Srow:List.In sr writes.
Proof. do 34 right. by left. Qed.
Lemma Prow:List.In pr writes.
Proof. do 35 right. by left. Qed.
Lemma Urow:List.In ur writes.
Proof. do 37 right. by left. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp writes columns.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma fires k (K:List.In k columns) flag:
 extra k=Other flag -> pattern k (Store.acc 19145%num s) ->
 (TE.vtyp flag te=Fuint 1 /\ Store.acc flag s=[::true]) ->
 is_zero (Store.acc (gate k) s)=false.
Proof.
 move=> E Pattern [T1 E1]. have Eq:=RFJointSignatureMask.compare snap k K.
 rewrite Pattern in Eq.
 have N3:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have T3:TE.vtyp (cmp k) te=Fuint 1:=proj1 N3.
 have N2:=nodes snap _ _ (member k K (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref flag)))
     ltac:(rewrite /gates E;right;right;by left)).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V.
 cbn [LoFirrtl.type_of_fexpr ref] in V. rewrite T3 T1 in V.
 change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc flag s)))) in V.
 by rewrite V Eq E1.
Qed.
Theorem stack_write:
 is_zero (Store.acc 11610%num s)=false -> writer s=None ->
 pattern stack (Store.acc 19145%num s) ->
 extract 12 5 (Store.acc 19145%num s)<>zeros 8 -> False.
Proof.
 move=> Live No Hit NZ.
 exact (RFJointPrimeWriter.required snap sr Live No Srow (proj1 ready)
    (fires _ stack_in 70265%num Logic.eq_refl Hit (RFJointReservedReference.stack snap NZ))).
Qed.
Theorem sp_write:
 writer s=None -> pattern sp (Store.acc 19145%num s) ->
 extract 6 2 (Store.acc 19145%num s) ++ extract 12 12 (Store.acc 19145%num s)<>zeros 6 -> False.
Proof.
 move=> No Hit NZ. have [On [[_ Second] _]]:=RFJointReservedReference.upper snap NZ.
 have P:=RFJointNoWriter.absent s pr No Prow.
 have V:=fires _ sp_in 73996%num Logic.eq_refl Hit On.
 change (is_zero (Store.acc 55658%num s)=false) in V.
 change ((~~ is_zero (Store.acc 55658%num s)) && ((~~ is_zero (Store.acc 55673%num s)) && true)=false) in P.
 by rewrite V Second in P.
Qed.
Theorem upper_write:
 is_zero (Store.acc 11610%num s)=false -> writer s=None ->
 pattern upper (Store.acc 19145%num s) ->
 extract 6 2 (Store.acc 19145%num s) ++ extract 12 12 (Store.acc 19145%num s)<>zeros 6 ->
 extract 11 7 (Store.acc 19145%num s)<>from_nat 5 2 ->
 extract 11 7 (Store.acc 19145%num s)=zeros 5.
Proof.
 move=> Live No Hit NZ Away.
 have [_ [_ G]]:=RFJointReservedReference.upper snap NZ.
 exact (RFJointNoWriter.zero snap ur Live No Urow (proj2 ready)
    (fires _ upper_in 73983%num Logic.eq_refl Hit (G Away))).
Qed.
End Actual.
Print Assumptions stack_write.
Print Assumptions sp_write.
Print Assumptions upper_write.
End RFJointReservedWrites.
