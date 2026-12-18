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
Module RFJointNoWriter.
Import RFJointTicket RFJointDestination RFJointDestinationPick RFJointDestinationCode RFJointSignatureOne.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes.
Definition nonzero b:=@Snode VarOrder.T b (@Eprim_binop VarOrder.T (Bcomp Bneq)
 (@Eref VarOrder.T 19664%num) (@Econst VarOrder.T (Fuint 1) [::false])).
Definition direct r:=
 (row_destination r==Some 19664%num) &&
 (if row_flags r is [::a;b] then check_node dictionary (nonzero b) else false).
Lemma number : size (filter direct writes) = 50.
Proof. vm_compute;reflexivity. Qed.
Lemma absent s r : writer s=None -> List.In r writes -> active s r=false.
Proof.
 unfold writer. generalize writes. elim=>[|q qs IH] Eq;first by [].
 cbn [List.find] in Eq. case V:(active s q) in Eq;first discriminate.
 move=> [<-|H];first exact V. exact (IH Eq H).
Qed.
Lemma exactly b:size b=5 ->
 is_zero (C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 5) (Fuint 1) b [::false]))=true ->
 b=zeros 5.
Proof. by case:b=>[|[] [|[] [|[] [|[] [|[] [|h t]]]]]]. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes full prime.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem zero r: is_zero (Store.acc 11610%num s)=false ->
 writer s=None -> List.In r writes -> direct r -> is_zero (Store.acc (key r) s)=false ->
 extract 11 7 (Store.acc 19145%num s)=zeros 5.
Proof.
 move=> Live No R /andP[/eqP Dest Row] On.
 have Quiet:=absent s r No R.
 have [k [K [Tag Selected]]]:=RFJointDestinationCode.cause r R.
 have Rule:forall x,eligible x -> ForwardNodes.CSRRead.enabled s x=(x==key r).
 { move=> x H. rewrite Tag. rewrite Tag in On. exact (RFJointSignatureFlags.selected snap k x K On H). }
 have Code:=decode r R. rewrite /form Dest in Code.
 have [Typ [Val Len]]:=RFJointDestFull.actual snap Live.
 have Source:=full_value s (key r) Rule. rewrite (eqP Code) in Source.
 change (RFJointDestFull.value s=extract 11 7 (Store.acc 19145%num s)) in Source.
 rewrite -Source. apply exactly;first exact Len.
 unfold active in Quiet. unfold key in On.
 case F:(row_flags r)=>[|a [|b [|c tl]]] in Row Quiet On;try discriminate.
 change (is_zero (Store.acc a s)=false) in On.
 change ((~~ is_zero (Store.acc a s)) && ((~~ is_zero (Store.acc b s)) && true)=false) in Quiet.
 rewrite On andTb andbT in Quiet.
 have H:=negbFE Quiet.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member (nonzero b) Row)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite Typ Val in V.
 rewrite V in H. exact H.
Qed.
End Run.
Print Assumptions zero.
End RFJointNoWriter.
