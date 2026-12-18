From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact CheckerSnapshot CheckerWiring CheckerRoutes RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow RFPortJointBits EventPortSources EventPortVector EventPortSignals MemoryEventActual CSRPortTrapPulse CSRPortPendingInputs CSRPortIFUIntrTypes CSRPortAsyncBits CSRPortEventPacked CSRPortEventPacket CSRPortEventTrace CSRPortEventBanks CSRPortEventIRQSlices CSRPortEventQueuePaths CSRPortEventQueueRead CSRPortDecoderFault CSRPortData ForwardNodes ActualEdgeSnapshot MemoryDataRequest CSRPortResetWarm RFPortJointActive EventPortCommit.
(* Reuse the actual request source and interrupt-lane history from
   the joint proof. No command class is required to raise an event. *)
Module EventValidIRQEnable.
Import CheckerRows.CheckerRows CSRPortIFUIntrTypes.CSRPortIFUIntrTypes.
(* Reuse the complete existing interrupt type path. We need its internal
   privilege enable mask, not a width hypothesis at the new frontier. *)
Lemma mask_type:TE.vtyp 78561%num (T.infer S.base ss)=Fuint 12 /\
 78561%num \in T.outputs leaves ss.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env S.table TE.vtyp T.infer T.outputs ss leaves.
Lemma actual {choices phase states state te} (snap:S.snapshot choices phase states state te):
 TE.vtyp 78561%num te=Fuint 12.
Proof.
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 exact (Logic.eq_trans (Ag 78561%num (T.available _ _ (proj2 mask_type))) (proj1 mask_type)).
Qed.
End EventValidIRQEnable.
Module EventValidIRQSource.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes ForwardNodes.CSRRead
 CSRPortEventTrace.CSRPortEventTrace.
Lemma q79496:hit 79496%num (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78794:hit 78794%num (@Eref VarOrder.T (79496%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78606:hit 78606%num (@Eref VarOrder.T (78794%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q79495:hit 79495%num (@Eprim_unop VarOrder.T (Uextr 10 10) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78793:hit 78793%num (@Eref VarOrder.T (79495%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78605:hit 78605%num (@Eref VarOrder.T (78793%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78604:hit 78604%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78606%num)) (@Eref VarOrder.T (78605%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q79494:hit 79494%num (@Eprim_unop VarOrder.T (Uextr 9 9) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78810:hit 78810%num (@Eref VarOrder.T (79494%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78792:hit 78792%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78810%num)) (@Eref VarOrder.T (78809%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78603:hit 78603%num (@Eref VarOrder.T (78792%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78602:hit 78602%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78604%num)) (@Eref VarOrder.T (78603%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q79500:hit 79500%num (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78798:hit 78798%num (@Eref VarOrder.T (79500%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78610:hit 78610%num (@Eref VarOrder.T (78798%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q79499:hit 79499%num (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78797:hit 78797%num (@Eref VarOrder.T (79499%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78609:hit 78609%num (@Eref VarOrder.T (78797%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78608:hit 78608%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78610%num)) (@Eref VarOrder.T (78609%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q79498:hit 79498%num (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78796:hit 78796%num (@Eref VarOrder.T (79498%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78607:hit 78607%num (@Eref VarOrder.T (78796%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78601:hit 78601%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78608%num)) (@Eref VarOrder.T (78607%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78600:hit 78600%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78602%num)) (@Eref VarOrder.T (78601%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q79506:hit 79506%num (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78804:hit 78804%num (@Eref VarOrder.T (79506%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78616:hit 78616%num (@Eref VarOrder.T (78804%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q79505:hit 79505%num (@Eprim_unop VarOrder.T (Uextr 4 4) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78803:hit 78803%num (@Eref VarOrder.T (79505%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78615:hit 78615%num (@Eref VarOrder.T (78803%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78614:hit 78614%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78616%num)) (@Eref VarOrder.T (78615%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q79504:hit 79504%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78802:hit 78802%num (@Eref VarOrder.T (79504%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78613:hit 78613%num (@Eref VarOrder.T (78802%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78612:hit 78612%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78614%num)) (@Eref VarOrder.T (78613%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q79510:hit 79510%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78808:hit 78808%num (@Eref VarOrder.T (79510%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78620:hit 78620%num (@Eref VarOrder.T (78808%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q79509:hit 79509%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78807:hit 78807%num (@Eref VarOrder.T (79509%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78619:hit 78619%num (@Eref VarOrder.T (78807%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78618:hit 78618%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78620%num)) (@Eref VarOrder.T (78619%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q79508:hit 79508%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (79537%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78806:hit 78806%num (@Eref VarOrder.T (79508%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78617:hit 78617%num (@Eref VarOrder.T (78806%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma q78611:hit 78611%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78618%num)) (@Eref VarOrder.T (78617%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78599:hit 78599%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78612%num)) (@Eref VarOrder.T (78611%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78597:hit 78597%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78600%num)) (@Eref VarOrder.T (78599%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78809:hit 78809%num (@Econst VarOrder.T (Fuint 1) [:: false]).
Proof. vm_compute;reflexivity. Qed.
Lemma q78598:hit 78598%num (@Eprim_unop VarOrder.T (Uextr 11 0) (@Eref VarOrder.T (76585%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q78562:hit 78562%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78598%num)) (@Eref VarOrder.T (78597%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma q76694:hit 76694%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78562%num)) (@Eref VarOrder.T (78561%num))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env S.table S.base TE.vtyp dictionary.
(* The mask is evaluated in the actual decode packet, not at EX or WB.
   Enabled software-pending interrupts are retained in the formula. *)
Definition sources x := andB (andB (low 12 (Store.acc 76585%num x))
 (low 12 (Store.acc 76587%num x))) (low 12 (Store.acc 78561%num x)).
Definition disjoint12 (a b c:bits):=forall k,k<12 ->
 nth false a k=true -> nth false b k=true -> nth false c k=false.
Definition masked (d:option (Store.t*bool)) := match d with
 | Some (x,_)=>disjoint12 (low 12 (Store.acc 76585%num x))
    (low 12 (Store.acc 76587%num x)) (low 12 (Store.acc 78561%num x))
 | None=>True end.
Lemma triple a b c : ((a && b && c)=false <->
  (a=true -> b=true -> c=false)).
Proof.
 split.
 - by move=> H A B;rewrite A B in H.
 - case:a;case:b;move=> H;try reflexivity. exact (H Logic.eq_refl Logic.eq_refl).
Qed.
Lemma empty n (a b c:bits) : size a=n -> size b=n -> size c=n ->
 (andB (andB a b) c=zeros n <->
    forall k,k<n -> nth false a k=true -> nth false b k=true -> nth false c k=false).
Proof.
 elim:n a b c=>[|n IH] a b c.
 - case:a=>[|a ta];last discriminate.
   case:b=>[|b tb];last discriminate.
   case:c=>[|c tc];last discriminate.
   move=> _ _ _. split;last by []. by move=> _ [|k].
 case:a=>[|h ta];first discriminate.
 case:b=>[|i tb];first discriminate.
 case:c=>[|j tc];first discriminate.
 move=> A B C0. have Tail:=IH ta tb tc (Nat.succ_inj _ _ A) (Nat.succ_inj _ _ B) (Nat.succ_inj _ _ C0).
 rewrite !andB_cons -zeros_cons. split.
 - move=> [E R] [|k] Bound.
   + exact (proj1 (triple _ _ _) E).
   exact (proj1 Tail R k Bound).
 - move=> H. have Head:h && i && j=false:=proj2 (triple _ _ _) (H 0 (ltn0Sn n)).
   have Rest:andB (andB ta tb) tc=zeros n.
   { apply (proj2 Tail). move=> k L. exact (H k.+1 L). }
   by rewrite Head Rest.
Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma supervisor_external b: RFJointBits.good te s 78810%num 1 b ->
 RFJointBits.good te s 78792%num 1 b.
Proof.
 move=> [Ty [V Len]].
 have [F0 E0]:=read snap _ _ q78809 Logic.eq_refl.
 have [Tm Em]:=read snap _ _ q78792 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in Em.
 cbn [E.type_of_fexpr] in Tm,Em. rewrite Ty F0 in Tm Em.
 rewrite V E0 in Em.
 split;first exact Tm. split;last exact Len.
 rewrite Em. clear V Em. move:Len. by case:b=>[|[|][|a tl]].
Qed.
Theorem pending : RFJointBits.good te s 78597%num 12 (low 12 (Store.acc 76587%num s)).
Proof.
 have V79496:=RFJointBits.raw snap _ _ _ _ q79496.
 have V78794:=RFJointBits.alias snap _ _ _ _ q78794 V79496.
 have V78606:=RFJointBits.alias snap _ _ _ _ q78606 V78794.
 have V79495:=RFJointBits.raw snap _ _ _ _ q79495.
 have V78793:=RFJointBits.alias snap _ _ _ _ q78793 V79495.
 have V78605:=RFJointBits.alias snap _ _ _ _ q78605 V78793.
 have V78604:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78604 V78606 V78605.
 have V79494:=RFJointBits.raw snap _ _ _ _ q79494.
 have V78810:=RFJointBits.alias snap _ _ _ _ q78810 V79494.
 have V78792:=supervisor_external _ V78810.
 have V78603:=RFJointBits.alias snap _ _ _ _ q78603 V78792.
 have V78602:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78602 V78604 V78603.
 have V79500:=RFJointBits.raw snap _ _ _ _ q79500.
 have V78798:=RFJointBits.alias snap _ _ _ _ q78798 V79500.
 have V78610:=RFJointBits.alias snap _ _ _ _ q78610 V78798.
 have V79499:=RFJointBits.raw snap _ _ _ _ q79499.
 have V78797:=RFJointBits.alias snap _ _ _ _ q78797 V79499.
 have V78609:=RFJointBits.alias snap _ _ _ _ q78609 V78797.
 have V78608:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78608 V78610 V78609.
 have V79498:=RFJointBits.raw snap _ _ _ _ q79498.
 have V78796:=RFJointBits.alias snap _ _ _ _ q78796 V79498.
 have V78607:=RFJointBits.alias snap _ _ _ _ q78607 V78796.
 have V78601:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78601 V78608 V78607.
 have V78600:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78600 V78602 V78601.
 have V79506:=RFJointBits.raw snap _ _ _ _ q79506.
 have V78804:=RFJointBits.alias snap _ _ _ _ q78804 V79506.
 have V78616:=RFJointBits.alias snap _ _ _ _ q78616 V78804.
 have V79505:=RFJointBits.raw snap _ _ _ _ q79505.
 have V78803:=RFJointBits.alias snap _ _ _ _ q78803 V79505.
 have V78615:=RFJointBits.alias snap _ _ _ _ q78615 V78803.
 have V78614:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78614 V78616 V78615.
 have V79504:=RFJointBits.raw snap _ _ _ _ q79504.
 have V78802:=RFJointBits.alias snap _ _ _ _ q78802 V79504.
 have V78613:=RFJointBits.alias snap _ _ _ _ q78613 V78802.
 have V78612:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78612 V78614 V78613.
 have V79510:=RFJointBits.raw snap _ _ _ _ q79510.
 have V78808:=RFJointBits.alias snap _ _ _ _ q78808 V79510.
 have V78620:=RFJointBits.alias snap _ _ _ _ q78620 V78808.
 have V79509:=RFJointBits.raw snap _ _ _ _ q79509.
 have V78807:=RFJointBits.alias snap _ _ _ _ q78807 V79509.
 have V78619:=RFJointBits.alias snap _ _ _ _ q78619 V78807.
 have V78618:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78618 V78620 V78619.
 have V79508:=RFJointBits.raw snap _ _ _ _ q79508.
 have V78806:=RFJointBits.alias snap _ _ _ _ q78806 V79508.
 have V78617:=RFJointBits.alias snap _ _ _ _ q78617 V78806.
 have V78611:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78611 V78618 V78617.
 have V78599:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78599 V78612 V78611.
 have V78597:=RFJointBits.cat2 snap _ _ _ _ _ _ _ q78597 V78600 V78599.
 have [TyPending [Data _]]:=V78597.
 split;first exact TyPending. split;last exact (size_low _ _).
 rewrite Data (proj2 (CSRPortPendingInputs.CSRPortPendingInputs.actual snap)).
 generalize (size_low 12 (Store.acc 76587%num s)).
 generalize (low 12 (Store.acc 76587%num s)).
 case=>[|b0];first discriminate.
 case=>[|b1];first discriminate.
 case=>[|b2];first discriminate.
 case=>[|b3];first discriminate.
 case=>[|b4];first discriminate.
 case=>[|b5];first discriminate.
 case=>[|b6];first discriminate.
 case=>[|b7];first discriminate.
 case=>[|b8];first discriminate.
 case=>[|b9];first discriminate.
 case=>[|b10];first discriminate.
 case=>[|b11];first discriminate.
 by case=>[|b bs].
Qed.
Lemma intersect v a b: hit v (bin Band (ref a) (ref b)) ->
 TE.vtyp a te=Fuint 12 -> TE.vtyp b te=Fuint 12 ->
 TE.vtyp v te=Fuint 12 /\
 Store.acc v s=andB (low 12 (Store.acc a s)) (low 12 (Store.acc b s)).
Proof.
 move=> Node A B.
 have [T0 V]:=read snap _ _ Node Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V.
 cbn [bin ref E.type_of_fexpr] in T0,V. rewrite A B in T0 V.
 split;first exact T0.
 change (Store.acc v s=C.fit (Fuint 12) (andB (zext 0 (Store.acc a s)) (zext 0 (Store.acc b s)))) in V.
 by rewrite V !zext0 T.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
Qed.
Theorem actual : Store.acc 76694%num s=sources s.
Proof.
 have [M [Word _]]:=RFJointBits.raw snap _ _ _ _ q78598.
 have [P [Packed _]]:=pending.
 have [T0 V]:=intersect _ _ _ q78562 M P.
 have [_ Last]:=intersect _ _ _ q76694 T0 (EventValidIRQEnable.actual snap).
 have Enable:Store.acc 78598%num s=low 12 (Store.acc 76585%num s).
 { rewrite Word. change (high 12 (low 12 (Store.acc 76585%num s))=low 12 (Store.acc 76585%num s)).
   have H:=high_size (low 12 (Store.acc 76585%num s)). by rewrite size_low in H. }
 by rewrite Last V Enable Packed DecoderMaskProjection.DecoderMaskProjection.low_andB
   !(low_low _ (leqnn 12)).
Qed.
End Actual.
Theorem packet choices start xs prev past :
 RFObservation.logged choices start xs prev past ->
 (CSRPortEventPacked.CSRPortEventPacked.silent (origin past) <-> masked (origin past)).
Proof.
 move=> Log. case Src:(origin past)=>[[pkt side]|];last by [].
 have [ph [st [te [ss [Snap Eq]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Src.
 subst pkt. rewrite /CSRPortEventPacked.CSRPortEventPacked.silent /masked (actual Snap).
 exact (empty 12 _ _ _ (size_low _ _) (size_low _ _) (size_low _ _)).
Qed.
End EventValidIRQSource.
Module EventValidIRQVisible.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventTrace.CSRPortEventTrace CSRPortEventQueuePaths.CSRPortEventQueuePaths CSRPortData.CSRPortData
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventIRQSlices.CSRPortEventIRQSlices.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma scalar b:~~is_zero (C.fit (Fuint 1) (C.fit (Fuint 1) b))=lsb b.
Proof. by case:b=>[|[] [|a tail]]. Qed.
Definition test (n:nat) b:=lsb (extract n n (C.fit (Fuint 12) b)).
Definition word b:=[::test 0 b;test 1 b;test 2 b;test 3 b;test 4 b;test 5 b;test 6 b;test 7 b;test 8 b;test 9 b;test 10 b;test 11 b].
Lemma rebuild (b:bits):size b= 12 -> word b=b.
Proof.
 case:b=>[|a0 [|a1 [|a2 [|a3 [|a4 [|a5 [|a6 [|a7 [|a8 [|a9 [|a10 [|a11 [|more tail]]]]]]]]]]]]];try discriminate.
 move=> _. reflexivity.
Qed.
Lemma none (b:bits):foldr orb false b=false <-> b=zeros (size b).
Proof.
 elim:b=>[|[|] t IH];first by [].
 - split;discriminate.
 change (foldr orb false t=false <-> false::t=false::zeros (size t)).
 split;first exact (fun H=>f_equal (cons false) (proj1 IH H)).
 move=> [= E]. exact (proj2 IH E).
Qed.
Lemma none12 (b:bits):size b= 12 -> (foldr orb false b=false <-> b=zeros 12).
Proof. move=> Len. refine (iff_trans (none b) _). rewrite Len. reflexivity. Qed.
Section Bits.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma one p l:value (flag l) (Some (s,p))=test (index l) (Store.acc 76694%num s).
Proof.
 have M:=slice_member l p. unfold line,CSRPortDecoderFault.CSRPortDecoderFault.ref in M.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ M) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (typed snap p) (path_value snap _ _ _ _ (route p)) in V.
 rewrite /value /picked /data free position V. destruct l;exact (scalar _).
Qed.
End Bits.
Definition vector d:=[::value (flag L0) d;value (flag L1) d;value (flag L2) d;value (flag L3) d;value (flag L4) d;value (flag L5) d;value (flag L6) d;value (flag L7) d;value (flag L8) d;value (flag L9) d;value (flag L10) d;value (flag L11) d].
Section Runtime.
Context {choices init start xs states past}
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs states past).
Context {phase sample final} (v:edge_view choices phase states sample final).
Local Notation x:=(lane_store v).
Local Notation d:=(origin past).
Theorem irq_iff:CSRPortTrapPulse.CSRPortTrapPulse.irq x=false <-> EventValidIRQSource.masked d.
Proof.
 have Delivery:Store.acc 78542%num x=vector d.
 { have E0:active x 76000%num=value Flag0 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76000.
   have E1:active x 76001%num=value Flag1 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76001.
   have E2:active x 76002%num=value Flag2 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76002.
   have E3:active x 76003%num=value Flag3 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76003.
   have E4:active x 76004%num=value Flag4 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76004.
   have E5:active x 76005%num=value Flag5 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76005.
   have E6:active x 76006%num=value Flag6 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76006.
   have E7:active x 76007%num=value Flag7 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76007.
   have E8:active x 76008%num=value Flag8 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76008.
   have E9:active x 76009%num=value Flag9 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76009.
   have E10:active x 76010%num=value Flag10 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76010.
   have E11:active x 76011%num=value Flag11 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76011.
   rewrite (CSRPortAsyncBits.CSRPortAsyncBits.pack78542 (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)).
   by rewrite E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. }
 rewrite /CSRPortTrapPulse.CSRPortTrapPulse.irq Delivery.
 refine (iff_trans _ (EventValidIRQSource.packet _ _ _ _ _ Log)).
 destruct (origin past) as [[pkt side]|] eqn:Src.
 2: { split. exact (fun _ => I). exact (fun _ => Logic.eq_refl). }
 have [ph [st [te [ss [Snap Eq]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Src.
 subst pkt.
 have Len:size (Store.acc 76694%num (C.current_values st))= 12.
 { by rewrite (EventValidIRQSource.actual Snap) /EventValidIRQSource.sources !size_andB !size_low. }
 have Whole:vector (Some (C.current_values st,side))=word (Store.acc 76694%num (C.current_values st)).
 { by rewrite /vector !(one Snap side). }
 rewrite Whole (rebuild _ Len). exact (none12 _ Len).
Qed.
End Runtime.
End EventValidIRQVisible.
Module EventValidRoute.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryEventActual.MemoryEventActual CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
(* Row 10 compares validity.  No CSR opcode enable or encoded interrupt
   number occurs here.  The history contains the actually clocked source. *)
Definition report y:=active y 11610%num && active y 19315%num.
Definition source choices inputs result:=
 forall initial stores state,initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled event_valid choices (R.observation_phase inputs) state ->
 delivered stores=report (C.current_values state).
Lemma row_in:List.In event_valid rows.
Proof. unfold rows. do 4 right. by left. Qed.
Lemma route_in:List.In route_event_valid routes.
Proof. unfold routes. do 4 right. by left. Qed.
Lemma singleton (b c:bool):
 C.fit (Fuint 1) [::b]=C.fit (Fuint 1) [::c] <-> b=c.
Proof. by case:b;case:c;split=> H;try discriminate. Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem local_iff initSample initial xs stores :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initSample true=Some initial ->
 RFObservation.logged choices initial xs states stores ->
 (property event_valid choices phase states <->
   (enabled event_valid choices phase state -> delivered stores=report s)).
Proof.
 move=> Init Log.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked route_in.
 have [Left Right]:=routed_operands snap route_event_valid Checked.
 change (Store.acc (lhs event_valid) s=C.fit (Fuint 1) (Store.acc 76623%num s)) in Left.
 change (Store.acc (rhs event_valid) s=C.fit (Fuint 1) (Store.acc 13846%num s)) in Right.
 have LW:size (Store.acc (lhs event_valid) s)=width event_valid.
 { by rewrite Left fit_uint_low size_low. }
 have RW:size (Store.acc (rhs event_valid) s)=width event_valid.
 { by rewrite Right fit_uint_low size_low. }
 have [_ [_ D]]:=MemoryEventActual.MemoryEventActual.history choices initSample initial Init xs states stores Log state (S.root snap).
 have E:=EventPortSignals.EventPortSignals.valid snap.
 have Eq:(Store.acc (lhs event_valid) s=Store.acc (rhs event_valid) s <-> delivered stores=report s).
 { rewrite Left Right D E. exact (singleton _ _). }
 refine (iff_trans (CheckerRowsExact.CheckerRowsExact.property_iff snap event_valid row_in LW RW) _).
 split;move=> H On;[exact (proj1 Eq (H On))|exact (proj2 Eq (H On))].
Qed.
End Runtime.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem run_iff:
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices (R.observation_phase inputs) (C.final_state result) <->
 source choices inputs result.
Proof.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check initial stores actual Init Log Root.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst actual.
   exact (proj1 (local_iff Snap _ _ _ _ Init Log) Check).
 move=> Scope.
 have [r [stores [At [[initial [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (local_iff Snap _ _ _ _ Init Log) (Scope _ _ _ Init Log (S.root Snap))).
Qed.

Lemma cold start stores state te :
 initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te ->
 size stores<3 -> report (C.current_values state)=false.
Proof.
 move=> Init Log Snap Few.
 have [Z First]:=CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init.
 have Off:CSRPortResetWarm.CSRPortResetWarm.idle (C.final_state result).
 { destruct stores as [|y [|w [|x rest]]];last discriminate Few.
   - have E:=RFJointActive.nil_log _ _ _ _ Log. rewrite E. exact Z.
   - have [p [prev [i [v [Tail [_ [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
     have Nil:p=[::] /\ prev=start.
     { inversion Tail. by split. }
     rewrite (proj1 Nil) (proj2 Nil) in Eval. exact (proj1 (First _ _ Eval)).
   have [p [prev [i [v [Tail [_ [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [q [older [j [wv [Old [_ [Len EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
   have Nil:q=[::] /\ older=start.
   { inversion Old. by split. }
   rewrite (proj1 Nil) (proj2 Nil) in EX.
   rewrite Len (proj1 Nil) in Eval. exact (proj2 (First _ _ EX) _ _ Eval). }
 unfold report,active.
 case L:(is_zero (Store.acc 11610%num (C.current_values state)));first reflexivity.
 have High:=EventPortCommit.EventPortCommit.from_reference Snap L.
 by rewrite (Off state (S.root Snap)) in High.
Qed.
End Run.
End EventValidRoute.

Module EventValidOrigins.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryEventActual.MemoryEventActual CSRPortData.CSRPortData
 CSRPortEventTrace.CSRPortEventTrace EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
(* The gate is EX instruction-valid and the two actual reset pins.
   A pending enabled interrupt can supply the event independently of
   the synchronous priority and independently of the CSR opcode. *)
Definition permits w x :=
 is_zero (Store.acc 76042%num w) && is_zero (Store.acc 76042%num x) &&
 lsb (Store.acc 75993%num x).
Definition synchronous x past :=
 raised (CSRPortEventPacked.CSRPortEventPacked.ex x (origin past)).
Definition committed y := lsb (Store.acc 9959%num y) && raised (physical y).
Definition classify (pass sync event:bool) (blocked:Prop):Prop :=
 if event then pass=true /\ (sync=true \/ ~blocked)
 else pass=true -> sync=false /\ blocked.
Definition needed (stores:seq Store.t):Prop :=
 match stores with
 | y::w::x::past=>classify (permits w x) (synchronous x past) (committed y)
          (EventValidIRQSource.masked (origin past))
 | _=>True
 end.
Definition scope choices inputs result:=
 forall start stores st,initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some st ->
 enabled event_valid choices (R.observation_phase inputs) st -> needed stores.
Lemma classify_iff (a b v sync irq event:bool) blocked:
 (irq=false <-> blocked) ->
 (a && (b && ((sync || irq) && v))=event <->
  classify (a && b && v) sync event blocked).
Proof.
 move=> B. have Switch:(a && (b && ((sync || irq) && v)))=((a && b && v) && (sync || irq)).
 { clear B. by case:a;case:b;case:v;case:sync;case:irq. }
 rewrite Switch /classify.
 case Pass:(a && b && v); last first.
 { case:event;split; [discriminate|by move=> [Z _]|by move=>_ H|reflexivity]. }
 rewrite andTb. case:event.
 - rewrite Bool.orb_true_iff. split.
   + move=> H. split;first reflexivity.
     case:H=>[Y|Z];first by left.
     right. move=> N. have E:=proj2 B N. by rewrite E in Z.
   move=> [_ [Y|N]];first by left. right.
   destruct irq;first reflexivity. exact (False_rect _ (N (proj1 B Logic.eq_refl))).
 rewrite Bool.orb_false_iff. split.
 - move=> [Y Z] _. exact (conj Y (proj1 B Z)).
 move=> H. have [Y N]:=H Logic.eq_refl. exact (conj Y (proj2 B N)).
Qed.
Lemma commit_source {choices p states st te} (snap:S.snapshot choices p states st te):
 EventValidRoute.report (C.current_values st)=committed (C.current_values st).
Proof.
 rewrite /EventValidRoute.report /committed /active (reference_decision snap)
   (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid).
 have E:forall bits,~~is_zero (C.fit (Fuint 1) bits)=lsb bits by case=>[|[] [|a tl]].
 by rewrite E.
Qed.
Lemma issue_source {choices init start xs states past}
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs states past)
 {phase sample final} (v:edge_view choices phase states sample final) y w:
 let x:=lane_store v in
 (delivered (y::w::x::past)=committed y <-> needed (y::w::x::past)).
Proof.
 move=>x. have Sync:=@CSRPortEventPacked.CSRPortEventPacked.synchronous _ _ _ _ _ _ Init Log _ _ _ v.
 have Seen:=@EventValidIRQVisible.irq_iff _ _ _ _ _ _ Init Log _ _ _ v.
 have Link:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _ EventPortCommit.EventPortCommit.accepted.
 have V:lsb (Store.acc 75994%num x)=lsb (Store.acc 75993%num x).
 { unfold x,lane_store. rewrite Link. by case:(Store.acc _ _)=>[|[] [|a tl]]. }
 cbn [delivered waiting inflight needed].
 rewrite /launch /pulse /warm /permits /synchronous /CSRPortTrapPulse.CSRPortTrapPulse.sync V.
 unfold x. rewrite Sync. exact (classify_iff _ _ _ _ _ _ _ Seen).
Qed.

Section Check.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma classified start stores state te:
 initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te ->
 (delivered stores=EventValidRoute.report (C.current_values state) <-> needed stores).
Proof.
 move=> Init Log Snap.
 case Len:(size stores < 3).
 { have Quiet:=EventValidRoute.cold choices inputs result start stores state te Init Log Snap Len.
   rewrite Quiet. destruct stores as [|y [|w [|x past]]];last discriminate Len.
   all: split;[exact (fun _ => I) | move=> _].
   all: cbn [delivered waiting inflight];try reflexivity.
   exact (andbF _). }
 rewrite (commit_source Snap).
 destruct stores as [|y [|w [|x past]]];try discriminate Len.
 have [p [prev [i [u [Before [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [earlier [j [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [older [k [v [Tail [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have Root:=view_root u. rewrite (S.root Snap) in Root.
 have Same:y=C.current_values state by rewrite Y /lane_store (Some_inj Root).
 rewrite -Same X.
 exact (issue_source Init Tail v y w).
Qed.
Theorem exact_scope:
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices (R.observation_phase inputs) (C.final_state result)
 <-> scope choices inputs result.
Proof.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 refine (iff_trans (EventValidRoute.run_iff _ _ _ Run) _).
 split;move=> H start stores st Init Log Root On.
 - rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
   exact (proj1 (classified _ _ _ _ Init Log Snap) (H start stores state Init Log (S.root Snap) On)).
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 exact (proj2 (classified _ _ _ _ Init Log Snap) (H start stores state Init Log (S.root Snap) On)).
Qed.
End Check.
End EventValidOrigins.

Definition event_valid_audit :=
 (@EventValidIRQEnable.actual,
  @EventValidIRQSource.pending,
  @EventValidIRQSource.actual,
  @EventValidIRQSource.packet,
  @EventValidIRQVisible.irq_iff,
  @EventValidRoute.local_iff,
  @EventValidRoute.run_iff,
  @EventValidRoute.cold,
  @EventValidOrigins.classify_iff,
  @EventValidOrigins.commit_source,
  @EventValidOrigins.issue_source,
  @EventValidOrigins.classified,
  @EventValidOrigins.exact_scope).
Print Assumptions event_valid_audit.
