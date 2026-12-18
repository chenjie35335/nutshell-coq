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
Module RFJointPrimeLoad.
Import RFJointTicket RFJointDestination RFJointDestinationPick RFJointDestinationCode RFJointSignatureOne.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes.
Definition compare b d:=@Snode VarOrder.T b (@Eprim_binop VarOrder.T (Bcomp Bneq)
 (@Eref VarOrder.T d) (@Econst VarOrder.T (Fuint 1) [::false])).
Definition compressed r:=
 match row_destination r,row_flags r with
 | Some d,[::a;g;b] => (d!=19664%num) && check_node dictionary (compare b d)
 | _,_=>false
 end.
Definition control r:=nth 0%num (row_flags r) 1.
Lemma count : size (filter compressed writes) = 2.
Proof. vm_compute;reflexivity. Qed.
Lemma unequal b : size b=3 -> b++[::true;false]<>zeros 5.
Proof. by case:b=>[|a [|c [|d [|e xs]]]]. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes RFJointDestPrime.value.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem required r: is_zero (Store.acc 11610%num s)=false ->
 writer s=None -> List.In r writes -> compressed r -> is_zero (Store.acc (key r) s)=false -> is_zero (Store.acc (control r) s)=true.
Proof.
 move=> Live No R Row On. case E:(is_zero (Store.acc (control r) s));first reflexivity. exfalso.
 have Quiet:=RFJointNoWriter.absent s r No R.
 have Valid:=N.all_list_member _ _ _ _ all_valid R.
 unfold compressed in Row. unfold valid_row in Valid.
 case D:(row_destination r)=>[d|] in Row Valid;last discriminate.
 unfold active in Quiet. unfold key in On.
 unfold control in E. case F:(row_flags r)=>[|a [|g [|b [|c tl]]]] in Row Quiet On E;try discriminate.
 move/andP:Row=>[Distinct Row]. rewrite (negbTE Distinct) orFb in Valid.
 have Prime:=RFJointDestPrime.actual snap Live.
 have [Typ [Val Len]]:=RFJointDestBits.prime snap _ Valid _ Prime.
 change (is_zero (Store.acc a s)=false) in On.
 change (is_zero (Store.acc g s)=false) in E.
 change ((~~ is_zero (Store.acc a s)) && ((~~ is_zero (Store.acc g s)) && ((~~ is_zero (Store.acc b s)) && true))=false) in Quiet.
 rewrite On E !andTb andbT in Quiet.
 have H:=negbFE Quiet.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member (compare b d) Row)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite Typ Val in V.
 rewrite V in H. exact (unequal _ (proj2 (proj2 Prime)) (RFJointNoWriter.exactly _ Len H)).
Qed.
End Run.
Print Assumptions required.
End RFJointPrimeLoad.
