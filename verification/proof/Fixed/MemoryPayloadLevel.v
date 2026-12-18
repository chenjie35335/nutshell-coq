From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortJointZeroPath
 TLBAddressQueuePorts TLBAddressQueueMemory TLBPairedQueue TLBReadMuxGeneral TLBPTERead.
From NutFixed Require Import MemoryPayloadAccepted TLBAddressPath TLBAddressBuilders TLBAddressCursor
 RFPortObservation RFPortStorage.
Module MemoryPayloadLevel.
Import TLBAddressQueueMemory.TLBAddressQueueMemory
 CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Notation key:= TLBAddressQueuePorts.TLBAddressQueuePorts.fire.
Local Notation bit:=TLBAddressPath.bit.
Local Notation row:=MemoryPayloadAccepted.row.
Local Notation route:=MemoryPayloadAccepted.route.
Definition idx (d:bool):=if d then 10674%num else 10669%num.
Definition port (d:bool):=if d then Level0 else Level1.
Definition mask (d:bool):=if d then num 2 [::false;true] else num 1 [::true].
Lemma eqs d:hit (idx d) (bin (Bcomp Beq) (ref 9651%num) (mask d)).
Proof. destruct d;vm_compute;reflexivity. Qed.
Lemma path:CheckerWiring.chain S.table S.base CheckerWiring.regs 2 9651%num 4313%num
 [::92682;93340;93018;94198;102464;101716;99307;98522].
Proof. vm_compute;reflexivity. Qed.
Lemma roots: check_wire S.table S.base 9656%num 1 && check_wire S.table S.base 9651%num 2.
Proof. vm_compute;reflexivity. Qed.
Lemma links:
 [&& hit 5194%num (bin Bsub (ref 4296%num) (num 1 [::true])),
  hit 5100%num (@Eprim_unop VarOrder.T (Utail 1) (ref 5194%num)),
  hit 5023%num (num 2 [::false;false]),
  hit 5071%num (gate (ref 5093%num) (ref 5100%num) (ref 5023%num)),
  hit 5050%num (gate (ref 5059%num) (ref 5071%num) (ref 5023%num)),
  hit 5022%num (gate (ref 5042%num) (ref 5023%num) (ref 5050%num)),
  hit 4586%num (gate (ref 5017%num) (ref 5023%num) (ref 5022%num)) &
  hit 4313%num (ref 4586%num)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma off f a b c d e w v g h pos:
 route f a b c d e w v g h pos -> TE.vtyp h te=Fuint 1 ->is_zero (Store.acc h s)=true ->
 is_zero (Store.acc (key f) s)=true.
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[W /andP[V /andP[P G]]]]]]] TH Quiet.
 have Zero:is_zero (Store.acc v s)=true.
 { have [_ Eq]:=read snap _ _ G Logic.eq_refl.
   rewrite (CheckerWiring.path_value snap _ _ _ _ P) Eq /bin /ref LoExpressionFacts.value_binary !value_ref.
   apply zero_fit. apply zero_fit. cbn [LoFirrtl.type_of_fexpr]. rewrite (wire snap _ _ (proj1 (andP roots))) TH. exact (zero_band_uint_right 1 1 _ _ Quiet). }
 have Low:is_zero (Store.acc d s)=true.
 { have [_ Eq]:=read snap _ _ E Logic.eq_refl.
   rewrite Eq /bin /ref LoExpressionFacts.value_binary !value_ref.
   apply zero_fit. cbn [LoFirrtl.type_of_fexpr].
   rewrite (wire snap _ _ W) (wire snap _ _ V).
   exact (zero_band_uint_right 1 1 _ _ Zero). }
 have Blank:is_zero (Store.acc c s)=true.
 { have [_ Eq]:=read snap _ _ D Logic.eq_refl.
   rewrite Eq. apply zero_fit. apply RFJointZeroPath.mux.
   - move=> _. reflexivity.
   - by rewrite value_ref. }
 exact (RFJointZeroPath.alias snap _ _ A
    (RFJointZeroPath.chain snap _ _ _ _ B (or_intror Blank) Low)).
Qed.
Definition holds n b:=TE.vtyp n te=Fuint 2 /\ Store.acc n s=b /\ size b= 2.
Lemma mux n k x y a b : hit n (gate (ref k) (ref x) (ref y)) ->
 holds x a -> holds y b -> holds n (if bit s k then a else b).
Proof.
 move=> Hit [X [A WA]] [Y [B WB]].
 have [T Eq]:=read snap _ _ Hit Logic.eq_refl.
 rewrite /gate value_mux !value_ref in Eq.
 cbn [ref gate LoFirrtl.type_of_fexpr] in T,Eq. rewrite X Y in T Eq.
 split;first exact T.
 rewrite A B in Eq.
 change (Store.acc n s=C.fit (Fuint 2)
   (if bit s k then zext 0 a else zext 0 b)) in Eq.
 rewrite Eq !zext0. case:(bit s k).
 - exact (conj (fit_at_width _ _ WA) WA).
 exact (conj (fit_at_width _ _ WB) WB).
Qed.
Definition decrement (a b:bool) := [::~~a; xorb b (~~a)].
Lemma emitted a b:
 Store.acc 4296%num s=[::a;b] ->TLBAddressPath.advance s ->
 Store.acc 9651%num s=decrement a b.
Proof.
 move=> Level /andP[/andP[/andP[/andP[/andP[/andP[Cold One] Two] Resp] _] _] _].
 have /andP[F /andP[U /andP[Z /andP[D /andP[E /andP[G /andP[H I]]]]]]]:=links.
 have [T A]:=read snap _ _ F Logic.eq_refl.
 rewrite /bin /ref /num LoExpressionFacts.value_binary value_ref value_literal in A.
 cbn [bin ref num LoFirrtl.type_of_fexpr] in T,A. rewrite (wire snap _ _ TLBAddressBuilders.t4296) in T A.
 rewrite Level in A.
 have [Ty B]:=read snap _ _ U Logic.eq_refl.
 cbn [ref LoFirrtl.type_of_fexpr] in Ty,B. rewrite T in Ty B.
 change (Store.acc 5100%num s=C.fit (Fuint 2)
     (low (size (Store.acc 5194%num s)-1) (Store.acc 5194%num s))) in B.
 have Input:holds 5100%num (decrement a b).
 { split;first exact Ty. split;last reflexivity. rewrite B A. by destruct a,b. }
 have Blank:holds 5023%num [::false;false].
 { have [W P]:=read snap _ _ Z Logic.eq_refl.
   exact (conj W (conj P Logic.eq_refl)). }
 have [V [Output _]]:=mux _ _ _ _ _ _ H Blank
   (mux _ _ _ _ _ _ G Blank (mux _ _ _ _ _ _ E (mux _ _ _ _ _ _ D Input Blank) Blank)).
 have [_ Ended]:=read snap _ _ I Logic.eq_refl.
 cbn [ref LoFirrtl.type_of_fexpr] in Ended.
 rewrite V value_ref Output (negbTE Cold) (negbTE One) Two Resp in Ended.
 rewrite (CheckerWiring.path_value snap _ _ _ _ path) Ended.
 by destruct a,b.
Qed.
Theorem tag d : size (Store.acc 4296%num s)= 2 ->
 TLBAddressPath.advance s -> TLBPairedQueue.accepted (port d) s ->
 bit s 5171%num=d.
Proof.
 move=> W Adv Accept.
 have [T Eq]:=read snap _ _ (eqs d) ltac:(by destruct d).
 have Ty:TE.vtyp (idx d) te=Fuint 1.
 { cbn [bin ref LoFirrtl.type_of_fexpr] in T. rewrite ?(wire snap _ _ (proj2 (andP roots))) in T. exact T. }
 have Flag:is_zero (Store.acc (idx d) s)=false.
 { case Q:(is_zero (Store.acc (idx d) s));last reflexivity.
   have C0:=MemoryPayloadAccepted.certified (port d).
   have Low:is_zero (Store.acc (key (port d)) s)=true.
   { destruct d;exact (off _ _ _ _ _ _ _ _ _ _ _ C0 Ty Q). }
   exact (False_rect _ ((negP Accept) Low)). }
 have [a [b Level]]:exists a b,Store.acc 4296%num s=[::a;b].
 { move: W. case:(Store.acc 4296%num s)=> [|a [|b [|c l]]] W;try discriminate.
   by exists a,b. }
 have Value:=emitted a b Level Adv.
 have AB:[::a;b]=[::d;true].
 { destruct d; rewrite Eq /bin /ref /mask /num LoExpressionFacts.value_binary value_literal value_ref in Flag;
   cbn [LoFirrtl.type_of_fexpr] in Flag;rewrite (wire snap _ _ (proj2 (andP roots))) Value in Flag;
   destruct a,b;try discriminate; reflexivity. }
 rewrite AB in Level.
 rewrite /TLBAddressPath.bit (TLBAddressBuilders.level snap _ Level). by destruct d.
Qed.
End Runtime.
Print Assumptions tag.
End MemoryPayloadLevel.
