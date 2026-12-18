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
From NutFixed Require Import RFPortJointNoWriter.
Module RFJointGuardedWriter.
Import RFJointTicket RFJointDestination RFJointDestinationPick RFJointDestinationCode RFJointSignatureOne.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes.
Import RFJointNoWriter.
Definition address_test f:=check_node dictionary (nonzero f).
Definition guarded r:=(row_destination r==Some 19664%num) &&
 match row_flags r with
 | [::a;b;c] => address_test c
 | [::a;b;c;d] => address_test c && address_test d
 | _=>false
 end.
Definition control r:=nth 0%num (row_flags r) 1.
Lemma count : size (filter guarded writes)= 17.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes full prime.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma test b: TE.vtyp 19664%num te=Fuint 5 -> address_test b ->
 is_zero (Store.acc b s)=true -> size (Store.acc 19664%num s)=5 ->
 Store.acc 19664%num s=zeros 5.
Proof.
 move=> Typ Row H Len.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member (nonzero b) Row)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite Typ in V.
 rewrite V in H. exact (RFJointNoWriter.exactly _ Len H).
Qed.
Theorem zero r: is_zero (Store.acc 11610%num s)=false ->
 writer s=None -> List.In r writes -> guarded r -> is_zero (Store.acc (key r) s)=false ->
 is_zero (Store.acc (control r) s)=false ->
 extract 11 7 (Store.acc 19145%num s)=zeros 5.
Proof.
 move=> Live No R /andP[/eqP Dest Row] On Enable.
 have Quiet:=absent s r No R.
 have [k [K [Tag Selected]]]:=RFJointDestinationCode.cause r R.
 have Rule:forall x,eligible x -> ForwardNodes.CSRRead.enabled s x=(x==key r).
 { move=> x H. rewrite Tag. rewrite Tag in On. exact (RFJointSignatureFlags.selected snap k x K On H). }
 have Code:=decode r R. rewrite /form Dest in Code.
 have [Typ [Val Len]]:=RFJointDestFull.actual snap Live.
 have Source:=full_value s (key r) Rule. rewrite (eqP Code) in Source.
 change (RFJointDestFull.value s=extract 11 7 (Store.acc 19145%num s)) in Source.
 rewrite -Source -Val.
 have Sz:size (Store.acc 19664%num s)=5 by rewrite Val.
 unfold active in Quiet. unfold key in On. unfold control in Enable.
 case F:(row_flags r)=>[|a [|b [|c [|d [|e tl]]]]] in Row Quiet On Enable;try discriminate;
 change (is_zero (Store.acc a s)=false) in On;
 change (is_zero (Store.acc b s)=false) in Enable;
 cbn [all] in Quiet;rewrite On Enable /= in Quiet.
 - rewrite andbT in Quiet. exact (test _ Typ Row (negbFE Quiet) Sz).
 - move/andP:Row=>[C D]. case E:(is_zero (Store.acc c s)) in Quiet.
   + exact (test _ Typ C E Sz).
   + rewrite andTb andbT in Quiet. exact (test _ Typ D (negbFE Quiet) Sz).
Qed.
End Run.
Print Assumptions zero.
End RFJointGuardedWriter.
