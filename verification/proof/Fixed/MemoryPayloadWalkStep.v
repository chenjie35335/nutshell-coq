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
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import ForwardNodes RFPortStorage RFPortJointHitPins RFPortJointTokenEquation
 RFPortJointTokenInput RFPortJointTokenLaw RFPortJointTokenTypes RFPortJointTokenHistory
 RFPortJointClockEX RFPortJointPageToken RFPortJointPageAlready LSUResponseTransition LSUResponseStateCone LSUResponsePredecessor.
Module MemoryPayloadWalkStep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointTokenInput.
Definition visible s:=Store.acc 3566%num s=[::true] /\ Store.acc 3542%num s=[::false].
Lemma m3730:check_node dictionary lo_module_0_stmt_99182.
Proof. vm_compute;reflexivity. Qed.
Lemma m3729:check_node dictionary lo_module_0_stmt_99183.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module dictionary.
Lemma bit1 (w:bits):size w = 1 -> is_zero w=true -> w=[::false].
Proof. case:w=>[|b [|a xs]];try discriminate. by destruct b. Qed.
Lemma disabled {choices ph states st te}(snap:S.snapshot choices ph states st te):
 let s:=C.current_values st in is_zero (Store.acc 3726%num s)=true ->
 Store.acc 3726%num s=[::false] /\ Store.acc 3729%num s=[::false].
Proof.
 cbn zeta. move=> Idle.
 have [T A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointHitPins.m3726)) Logic.eq_refl.
 have [U B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3730)) Logic.eq_refl.
 have [_ D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3729)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in U,A,B.
 rewrite (wire snap _ _ t106) (wire snap _ _ t3713) in U A B.
 have W:size (Store.acc 3726%num (C.current_values st)) = 1.
 { by rewrite A fit_uint_low size_low. }
 have Low:=bit1 _ W Idle. split;first exact Low.
 have Eq:Store.acc 3730%num (C.current_values st)=[::false] by rewrite B -A Low.
 rewrite LoExpressionFacts.value_binary !value_ref in D.
 cbn [LoFirrtl.type_of_fexpr] in D.
 rewrite U Eq (RFJointTokenTypes.typed snap 3626%num (Fuint 1) (or_introl Logic.eq_refl)) in D.
 by rewrite D RFJointClockEX.off.
Qed.
Lemma retain e f t m r out pf:
 [:: e && f && RFJointTokenLaw.step t m r out pf false]=[::true] ->
 [:: e && RFJointTokenLaw.keep m r out]=[::false] ->
 t=true /\ m=false.
Proof.
 move=> A B. injection A as A. injection B as B.
 unfold RFJointTokenLaw.step in A. cbn in A.
 have /andP[/andP[E _] /andP[T /negP No]]:=A.
 split;first exact T.
 unfold RFJointTokenLaw.keep in B. rewrite E andTb in B.
 case M:m in B |- *;last reflexivity.
 rewrite orTb andbT in B. exfalso. apply No. by rewrite (negbFE B).
Qed.
Theorem previous choices init start xs phase prev i states (view:edge_view choices phase prev i states)
 ph j final (w:edge_view choices ph states j final):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs prev ->
 visible (lane_store w) ->
 is_zero (Store.acc 3726%num (lane_store view))=true ->
 Store.acc 3726%num (lane_store view)=[::false] /\ visible (lane_store view).
Proof.
 move=> Init Exec [Current Unmarked] Idle.
 have [Quiet Push]:=disabled (RFStorage.snapshot view) Idle.
 have [old [Root Coherent]]:=RFJointTokenHistory.history _ _ _ Init _ _ Exec.
 have [token [mark [T [M _]]]]:=RFJointTokenHistory.current _ _ _ _ _ view old Root Coherent.
 rewrite (RFJointPageToken.current_carry w _ (view_root view)) in Current.
 rewrite (RFJointPageAlready.current_carry w _ (view_root view)) in Unmarked.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase prev i states view Init Exec.
 have Valid:Store.acc 80196%num (lane_store view)=[::reqvalid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have Ready:Store.acc 80162%num (lane_store view)=[::reqready].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have Enabled:Store.acc 80157%num (lane_store view)=[::enable].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have Eq:=RFJointTokenInput.fresh (RFStorage.snapshot view) _ _ _ Enabled Ready Valid.
 rewrite Push in Eq. injection Eq as Zero.
 have [r [out [p [_ [Token Mark]]]]]:=RFJointTokenEquation.step view _ _ _ _ _ T M Valid Ready Enabled.
 rewrite -Zero in Token.
 have [X Y]:=retain _ _ _ _ _ _ _ (Logic.eq_trans (Logic.eq_sym Token) Current)
    (Logic.eq_trans (Logic.eq_sym Mark) Unmarked).
 exact (conj Quiet (conj (Logic.eq_trans T (f_equal (fun b:bool=>[::b]) X))
    (Logic.eq_trans M (f_equal (fun b:bool=>[::b]) Y)))).
Qed.
Print Assumptions previous.
End MemoryPayloadWalkStep.
