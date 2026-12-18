From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot RFPortObservation
 RFPortStorage RFPortProduct TLBAddressQueueMemory TLBPairedQueue.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import MemoryPayloadOccupancy TLBAddressQueuePorts TLBPTERead ForwardNodes CheckerWiring.
Module MemoryPayloadKeep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero
 TLBAddressQueueMemory.TLBAddressQueueMemory MemoryPayloadOccupancy.
Local Notation enq:=TLBAddressQueuePorts.TLBAddressQueuePorts.fire.
Local Notation raw:=TLBAddressQueuePorts.TLBAddressQueuePorts.fire_source.
Definition deq b:=match b with Level0=>10914%num | Level1=>10843%num | Level2=>10772%num end.
Definition fed b:=match b with Level0=>10915%num | Level1=>10844%num | Level2=>10773%num end.
Definition removed b s:=~~is_zero (Store.acc (reset b) s) || ~~is_zero (Store.acc (deq b) s).
Definition lines f b c d e w v m n:=
 [&& hit (raw f) (gate (ref b) (ref c) (ref d)),
 hit c (gate (ref e) blank (ref d)), hit d (bin Band (ref w) (ref v)),
 hit (fed f) (gate (ref b) blank (ref m)), hit m (bin Band (ref e) (ref n)),
 check_wire S.table S.base w 1, check_wire S.table S.base v 1,
 check_wire S.table S.base e 1 & check_wire S.table S.base n 1].
Definition layout f:=match f with
 |Level0=>lines f 10906%num 10919%num 10918%num 10136%num 10896%num 10141%num 10916%num 10894%num
 |Level1=>lines f 10835%num 10848%num 10847%num 10127%num 10825%num 10132%num 10845%num 10823%num
 |Level2=>lines f 10764%num 10777%num 10776%num 10118%num 10754%num 10123%num 10774%num 10752%num
 end.
Lemma wiring_full b:
 [&& hit (enq b) (ref (raw b)),hit (deq b) (ref (fed b)),
    hit (do_write b) (bin (Bcomp Bneq) (ref (enq b)) (ref (deq b))),
    layout b & check_wire S.table S.base (reg b) 1].
Proof. destruct b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary R.eval_module.
Lemma bit bs:size (bs:bits)= 1 -> exists a,bs=[::a].
Proof. case:bs=>[|a [|b tail]] N;try discriminate. by exists a. Qed.
Section Run.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation s:=(lane_store v).
Local Notation te:=(view_types v).
Lemma shape f b c d e w z m n:lines f b c d e w z m n ->
 TE.vtyp (raw f) te=Fuint 1 /\ TE.vtyp (fed f) te=Fuint 1.
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[G /andP[W /andP[Z /andP[J K]]]]]]]].
 have Snap:=RFStorage.snapshot v.
 have [TA _]:=read Snap _ _ A Logic.eq_refl.
 have [TB _]:=read Snap _ _ B Logic.eq_refl.
 have [TD _]:=read Snap _ _ D Logic.eq_refl.
 have [TE0 _]:=read Snap _ _ E Logic.eq_refl.
 have [TG _]:=read Snap _ _ G Logic.eq_refl.
 cbn [bin gate ref blank num LoFirrtl.type_of_fexpr] in TA,TB,TD,TE0,TG.
 rewrite (wire Snap _ _ W) (wire Snap _ _ Z) in TD.
 rewrite (wire Snap _ _ J) (wire Snap _ _ K) in TG.
 rewrite TD in TB. rewrite TB TD in TA. rewrite TG in TE0.
 exact (conj TA TE0).
Qed.
Lemma preserve b:
 removed b s=false ->
 (TLBPairedQueue.accepted b s=true \/ Store.acc (reg b) s=[::true]) ->
 Store.acc (reg b) (C.next_registers (view_state v))=[::true].
Proof.
 move=> Quiet Held.
 move: (negbT Quiet). rewrite /removed negb_or !negbK. move=> /andP[Cold NoRead].
 have Snap:=RFStorage.snapshot v.
 have /andP [FA /andP [FB /andP [Diff /andP [L XR]]]]:=wiring_full b.
 have [XA XB]:TE.vtyp (raw b) te=Fuint 1 /\ TE.vtyp (fed b) te=Fuint 1
   by destruct b;exact (shape _ _ _ _ _ _ _ _ _ L).
 have [TA A]:=read Snap _ _ FA Logic.eq_refl.
 have [TB B]:=read Snap _ _ FB Logic.eq_refl.
 rewrite /ref value_ref in A. rewrite /ref value_ref in B.
 cbn [ref LoFirrtl.type_of_fexpr] in TA,TB,A,B.
 rewrite XA in TA A. rewrite XB in TB B.
 have [Target Leaf]:=MemoryPayloadOccupancy.wiring b.
 have [_ Update]:=read Snap _ _ Diff Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in Update.
 cbn [LoFirrtl.type_of_fexpr] in Update. rewrite TA TB in Update.
 have [TVal Val]:=read Snap _ _ Target Logic.eq_refl.
 rewrite /gate value_mux !value_ref in Val.
 cbn [ref gate LoFirrtl.type_of_fexpr] in TVal,Val.
 rewrite TA (wire Snap _ _ XR) in TVal Val.
 change (TE.vtyp (value b) te=Fuint 1) in TVal.
 have [TLeaf LeafVal]:=read Snap _ _ Leaf Logic.eq_refl.
 rewrite /gate value_mux !value_literal value_ref in LeafVal.
 cbn [gate num ref LoFirrtl.type_of_fexpr] in TLeaf,LeafVal.
 rewrite TVal in TLeaf LeafVal.
 have D:Store.acc (deq b) s=[::false].
 { apply idle_bit;last exact NoRead. by rewrite B fit_uint_low size_low. }
 have [a F0]:=bit (Store.acc (enq b) s) ltac:(by rewrite A fit_uint_low size_low).
 have Out:Store.acc (value b) s=[::true].
 { unfold lane_store in D,F0,Held. unfold TLBPairedQueue.accepted in Held.
   rewrite Update D F0 in Val. rewrite F0 in Held.
   rewrite Val. destruct a;first reflexivity.
   case:Held=>[Bad|Full];first discriminate. by rewrite Full. }
 rewrite (MemoryPayloadOccupancy.next v b) /MemoryPayloadOccupancy.body value_mux value_literal !value_ref.
 cbn [LoFirrtl.type_of_fexpr]. unfold lane_store in Cold,Out |- *.
 by rewrite Cold TLeaf LeafVal Out.
Qed.
End Run.
Lemma saved choices initial b r old span:
 TLBPairedQueue.accepted b r ->
 has (removed b) (span++[::r])=false ->
 forall xs prev,RFObservation.logged choices initial xs prev (span++r::old) ->
 exists state,C.state_at [::] prev=Some state /\
   Store.acc (reg b) (C.next_registers state)=[::true].
Proof.
 move=> On. induction span as [|z tail IH];move=> No xs prev Log;
    cbn [cat] in Log;cbn [cat has] in No.
 - have [p [a [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst r. rewrite orbF in No. exists (view_state v). split;first exact (view_root v).
   exact (preserve v b No (or_introl On)).
 have [p [a [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst z.
 case Off:(removed b (lane_store v)) in No;first discriminate.
 have [state [At Previous]]:=IH No _ _ Old.
 exists (view_state v). split;first exact (view_root v).
 apply (preserve v b Off). right.
 by rewrite (MemoryPayloadOccupancy.carry v b _ At).
Qed.
Theorem emptied choices initial xs prev b ref r old span:
 RFObservation.logged choices initial xs prev (ref::span++r::old) ->
 TLBPairedQueue.accepted b r -> TLBPairedQueue.empty b ref ->
 has (removed b) (span++[::r]).
Proof.
 move=> Log On Empty.
 case Gone:(has (removed b) (span++[::r]));first reflexivity.
 have [p [a [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst ref. have [state [At Previous]]:=saved choices initial b r old span On Gone _ _ Old.
 unfold TLBPairedQueue.empty in Empty.
 have H:=MemoryPayloadOccupancy.carry v b _ At.
 unfold MemoryPayloadOccupancy.reg in H,Previous.
 rewrite H Previous in Empty. discriminate Empty.
Qed.
Print Assumptions emptied.
End MemoryPayloadKeep.
