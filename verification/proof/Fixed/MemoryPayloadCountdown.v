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
From NutFixed Require Import MemoryPayloadLevel RFPortJointWalkActive MemoryPayloadDepth RFPortJointNoAGates.
Module MemoryPayloadCountdown.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero
 ActualFlatEdgeView ActualRegisterLane MemoryPayloadLevel.
Local Notation bit:=TLBAddressPath.bit.
Local Notation count:=MemoryPayloadDepth.count.
Local Notation start:=TLBAddressPath.start.
Local Notation advance:=TLBAddressPath.advance.
Definition root:bits:=[::true;true].
Definition tag r:=if start r then root else [::~~bit r 5171%num;bit r 5171%num].
Lemma links:
 [&& hit 5101%num (bin Bsub (ref 4296%num) (num 1 [::true])),
  hit 5092%num (@Eprim_unop VarOrder.T (Utail 1) (ref 5101%num)),
  hit 5061%num (gate (ref 5093%num) (ref 5092%num) (ref 4296%num)),
  hit 5044%num (gate (ref 5059%num) (ref 5061%num) (ref 4296%num)),
  hit 5030%num (gate (ref 5042%num) (ref 4296%num) (ref 5044%num)),
  hit 5198%num (gate (ref 5204%num) (num 2 [::true;true]) (ref 4296%num)),
  hit 5031%num (gate (ref 5199%num) (ref 4296%num) (ref 5198%num)) &
  hit 4295%num (gate (ref 5017%num) (ref 5031%num) (ref 5030%num))].
Proof. vm_compute;reflexivity. Qed.
Lemma highbits:
 [&& hit 5336%num (bin (Bcomp Beq) (ref 4296%num) (num 2 [::true;true])),
     hit 5335%num (bin (Bcomp Beq) (ref 4296%num) (num 2 [::false;true])),
     hit 5333%num (bin Bor (ref 5336%num) (ref 5335%num)),
     hit 5109%num (bin Band (ref 5334%num) (ref 5333%num)) &
     hit 5334%num (bin (Bcomp Beq) (ref 5337%num) (num 1 [::false]))].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section View.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma upper a b:Store.acc 4296%num s=[::a;b] ->advance s ->b=true.
Proof.
 move=> Level /andP[/andP[_ Active] _].
 have /andP[F /andP[G /andP[H /andP[K I]]]]:=highbits.
 have [TA A]:=read snap _ _ F Logic.eq_refl.
 have [TB B]:=read snap _ _ G Logic.eq_refl.
 have [TC C0]:=read snap _ _ H Logic.eq_refl.
 have [_ D]:=read snap _ _ K Logic.eq_refl.
 rewrite /bin /ref /num LoExpressionFacts.value_binary value_ref value_literal in A.
 rewrite /bin /ref /num LoExpressionFacts.value_binary value_ref value_literal in B.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in C0.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in D.
 cbn [bin ref num LoFirrtl.type_of_fexpr] in TA,TB,TC,A,B,C0,D.
 rewrite (wire snap _ _ TLBAddressBuilders.t4296) in TA TB A B.
 rewrite TA TB in TC C0. have [TI _]:=read snap _ _ I Logic.eq_refl. change (TE.vtyp 5334%num te = Fuint 1) in TI. rewrite TI TC in D.
 destruct b;first reflexivity.
 have Absent: Store.acc 5336%num s=[::false] /\ Store.acc 5335%num s=[::false].
 { rewrite A B Level. clear Level. case:a;exact (conj Logic.eq_refl Logic.eq_refl). }
 have Base:is_zero (Store.acc 5333%num s)=true.
 { rewrite C0 (proj1 Absent) (proj2 Absent). reflexivity. }
 have Stop:is_zero (Store.acc 5109%num s)=true.
 { rewrite D. apply zero_fit. exact (zero_band_uint_right 1 1 _ _ Base). }
 exact (False_rect _ ((negP Active) Stop)).
Qed.
Lemma equation a b :Store.acc 4296%num s=[::a;b] ->
 @MemoryPayloadLevel.holds state te 4295%num
  (if start s then root else if count s then decrement a b else [::a;b]).
Proof.
 move=> Level.
 have /andP[F /andP[U /andP[Z /andP[D /andP[E /andP[G /andP[H I]]]]]]]:=links.
 have [T A]:=read snap _ _ F Logic.eq_refl.
 rewrite /bin /ref /num LoExpressionFacts.value_binary value_ref value_literal in A.
 cbn [bin ref num LoFirrtl.type_of_fexpr] in T,A. rewrite (wire snap _ _ TLBAddressBuilders.t4296) in T A.
 rewrite Level in A.
 have [Ty B]:=read snap _ _ U Logic.eq_refl.
 cbn [ref LoFirrtl.type_of_fexpr] in Ty,B. rewrite T in Ty B.
 change (Store.acc 5092%num s=C.fit (Fuint 2)
     (low (size (Store.acc 5101%num s)-1) (Store.acc 5101%num s))) in B.
 have Input:@MemoryPayloadLevel.holds state te 5092%num (decrement a b).
 { split;first exact Ty. split;last reflexivity. rewrite B A. by destruct a,b. }

 have Old:@MemoryPayloadLevel.holds state te 4296%num [::a;b].
 { exact (conj (wire snap _ _ TLBAddressBuilders.t4296) (conj Level Logic.eq_refl)). }
 have First:@MemoryPayloadLevel.holds state te 5198%num (if bit s 5204%num then root else [::a;b]).
 { have [W P]:=read snap _ _ G Logic.eq_refl.
   rewrite /gate value_mux value_literal !value_ref in P.
   cbn [gate ref num LoFirrtl.type_of_fexpr] in W,P.
   rewrite (proj1 Old) in W P. rewrite Level in P.
   change (Store.acc 5198%num s=C.fit (Fuint 2)
      (if bit s 5204%num then zext 0 root else zext 0 [::a;b])) in P.
   split;first exact W. rewrite P !zext0.
   case:(bit s 5204%num).
   - exact (conj (fit_at_width 2 root Logic.eq_refl) Logic.eq_refl).
   exact (conj (fit_at_width 2 [::a;b] Logic.eq_refl) Logic.eq_refl). }
 have X:=MemoryPayloadLevel.mux snap _ _ _ _ _ _ Z Input Old.
 have Y:=MemoryPayloadLevel.mux snap _ _ _ _ _ _ D X Old.
 have J:=MemoryPayloadLevel.mux snap _ _ _ _ _ _ E Old Y.
 have K:=MemoryPayloadLevel.mux snap _ _ _ _ _ _ H Old First.
 have Q:=MemoryPayloadLevel.mux snap _ _ _ _ _ _ I K J.
 rewrite /start /count.
 move:Q. case:(bit s 5017%num)=>Q.
 - move:Q. by case:(bit s 5199%num);case:(bit s 5204%num).
 move:Q. by case:(bit s 5042%num);case:(bit s 5059%num);case:(bit s 5093%num).
Qed.

Lemma forward a b:Store.acc 4296%num s=[::a;b] -> a||b ->
 RFJointWalkActive.in_walk (C.fit (Fuint 3) (Store.acc 4297%num s)) ->
 @MemoryPayloadLevel.holds state te 4295%num
   (if start s || advance s then tag s else [::a;b]).
Proof.
 move=> Level Pos Act. have Value:=equation a b Level.
 unfold tag.
 case IsStart:(start s) in Value *;first exact Value.
 case IsCount:(count s) in Value.
 - have Adv:=MemoryPayloadDepth.step snap a b Level Pos IsCount Act.
   rewrite Adv. have Equal:=upper _ _ Level Adv. subst b.
   rewrite /bit (TLBAddressBuilders.level snap _ Level). by destruct a.
 have No:advance s=false.
 { unfold MemoryPayloadDepth.count in IsCount. by rewrite /advance IsCount. }
 rewrite No. exact Value.
Qed.
End View.
Section Opening.
Import RFJointNoAGates RFJointWalkActive.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma first:
 (Store.acc 4298%num s=zeros 3 /\ is_zero (Store.acc 5204%num s)=false) ->
 in_walk (C.fit (Fuint 3) (Store.acc 4297%num s)) -> start s=true.
Proof.
 move=> [Cold Go].
 have [_ E4297]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4297)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4297. cbn [LoFirrtl.type_of_fexpr] in E4297.
 rewrite (RFJointWalkActive.t5039 snap) (RFJointWalkActive.t5038 snap) in E4297.
 have [_ E5039]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5039)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5039. cbn [LoFirrtl.type_of_fexpr] in E5039.
 rewrite (RFJointWalkActive.t5203 snap) in E5039.
 have [_ E5017]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?T.value_ref !T.value_literal in E5017. cbn [LoFirrtl.type_of_fexpr] in E5017.
 rewrite (RFJointWalkActive.t4298 snap) in E5017.
 rewrite E4297 E5039 /start /bit E5017 Cold Go.
 unfold in_walk. by case:(is_zero (Store.acc 5199%num s));[move=> _|case;discriminate].
Qed.
End Opening.
Definition audit:=(@forward,@first).
Print Assumptions audit.
End MemoryPayloadCountdown.
