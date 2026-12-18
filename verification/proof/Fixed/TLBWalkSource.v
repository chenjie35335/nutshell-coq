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
From NutFixed Require Import RFPortObservation CheckerSnapshot ActualEdgeSnapshot
 TLBAddressBuilders TLBAddressCursor TLBAddressPath TLBAddressFields TLBReadMuxGeneral
 TLBAddressQueueMemory TLBPairedQueue.
Module TLBWalkSource.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 TLBAddressQueueMemory.TLBAddressQueueMemory TLBAddressBuilders TLBAddressPath.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table R.eval_module.
Inductive location :=
 | NoneYet
 | Metadata (payload:bits)
 | Root (satp virtual:bits)
 | Descend (pte virtual:bits) (middle:bool).
Definition physical a :=
 match a with
 | NoneYet=>zeros 32
 | Metadata word=>NBitsDef.extract 31 0 word
 | Root satp va=>first satp va
 | Descend value va middle=>descend value (if middle then 1 else 0) va
 end.
Definition load x a :=
 if start x then Root (Store.acc 3603%num x) (Store.acc 3621%num x)
 else if advance x then Descend (Store.acc 3605%num x) (Store.acc 3621%num x) (bit x 5171%num)
 else a.
Fixpoint last_request past := if past is x::older then load x (last_request older) else NoneYet.
Definition response x past :=
 if TLBReadMuxGeneral.TLBReadMuxGeneral.selected x then
   (if bit x 4947%num then Metadata (Store.acc 5392%num x) else last_request past,
      TLBPairedQueue.fit (Store.acc 3605%num x))
 else (NoneYet,zeros 64).
Fixpoint held_pair l past :=
 match past with
 | [::]=>(NoneYet,zeros 64)
 | x::older=> if TLBPairedQueue.accepted l x then response x older else held_pair l older
 end.
Definition issued l x past :=
 if TLBPairedQueue.empty l x then response x past else held_pair l past.
Definition widen (pair:location*bits) := (zext 32 (physical pair.1),pair.2).
Lemma len_addr (p i:bits) : size p = 20 -> size i = 9 -> size (address p i)=32.
Proof. by move=> P I;rewrite /address !size_cat size_zeros P I. Qed.
Lemma width a:size (physical a)=32.
Proof.
 destruct a as [|payload|satp virtual|pte virtual middle];first exact (size_zeros 32).
 - exact (size_extract _ _ _).
 - exact (len_addr _ _ (size_extract 19 0 (C.fit (Fuint 64) satp)) (size_extract 26 18 (vpn virtual))).
 destruct middle.
 - exact (len_addr _ _ (size_extract 29 10 (C.fit (Fuint 64) pte)) (size_extract 17 9 (vpn virtual))).
 exact (len_addr _ _ (size_extract 29 10 (C.fit (Fuint 64) pte)) (size_extract 8 0 (vpn virtual))).
Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Lemma cursor xs prev past:
 RFObservation.logged choices initial xs prev past ->
 exists st,C.state_at [::] prev=Some st /\
 Store.acc 4290%num (C.next_registers st)=physical (last_request past).
Proof.
 move=> Log. induction Log as [|prefix previous older sample finish st Prior IH Eval RootEq].
 - exact (TLBAddressCursor.initial _ _ _ TLBAddressCursor.Cursor Init).
 have [p [RootP Last]]:=IH.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have Snap:=ActualEdgeSnapshot.snap v.
 rewrite (view_root v) in RootEq. have EqState:=Some_inj RootEq. subst st.
 exists (view_state v). split;first exact (view_root v).
 have K:=TLBAddressCursor.carry v TLBAddressCursor.Cursor _ RootP.
 change (Store.acc 4290%num (C.current_values (view_state v))=Store.acc 4290%num (C.next_registers p)) in K.
 have T:=TLBAddressCursor.next v TLBAddressCursor.Cursor.
 rewrite /TLBAddressCursor.body /TLBAddressCursor.width /TLBAddressCursor.reg
    ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in T.
 have R0:=proj2 (driver Snap).
 have R1:=proj1 (proj2 (TLBAddressBuilders.root Snap)).
 have R2:=proj1 (proj2 (descend_actual Snap)).
 rewrite T /lane_store R0 /route /current K Last (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (width _)).
 cbn [last_request]. rewrite /load.
 case:(start _);first exact R1.
 case:(advance _);first exact R2. reflexivity.
Qed.
Lemma decoded xs prev past phase i finish (v:edge_view choices phase prev i finish):
 RFObservation.logged choices initial xs prev past ->
 TLBPairedQueue.reported (lane_store v)=widen (response (lane_store v) past).
Proof.
 move=> Log. have [p [RootP Last]]:=cursor _ _ _ Log.
 have K:=TLBAddressCursor.carry v TLBAddressCursor.Cursor _ RootP.
 change (Store.acc 4290%num (C.current_values (view_state v))=Store.acc 4290%num (C.next_registers p)) in K.
 rewrite /TLBPairedQueue.reported /response /lane_store.
 case:(TLBReadMuxGeneral.TLBReadMuxGeneral.selected _);last reflexivity.
 rewrite (report (ActualEdgeSnapshot.snap v)) /current K Last
    (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (width _)).
 by case:(bit _ 4947%num).
Qed.
Lemma saved xs prev past l:
 RFObservation.logged choices initial xs prev past ->
 TLBPairedQueue.sample (TLBPairedQueue.latest l past)=widen (held_pair l past).
Proof.
 move=> Log. induction Log as [|prefix previous older i finish st Prior IH Eval RootEq];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in RootEq. have EqState:=Some_inj RootEq. subst st.
 cbn [held_pair TLBPairedQueue.latest]. case:(TLBPairedQueue.accepted l _);last exact IH.
 exact (decoded _ _ _ _ _ _ v Prior).
Qed.
Theorem origin xs prev past phase i finish (v:edge_view choices phase prev i finish) l:
 RFObservation.logged choices initial xs prev past ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev i false=Some finish ->
 (Store.acc (TLBPairedQueue.addr_out l) (lane_store v),Store.acc (TLBPairedQueue.data_out l) (lane_store v))=
 widen (issued l (lane_store v) past).
Proof.
 move=> Log Eval.
 rewrite (TLBPairedQueue.observed v _ _ _ _ l Init Log Eval) /TLBPairedQueue.owner /issued.
 case:(TLBPairedQueue.empty l _);first exact (decoded _ _ _ _ _ _ v Log).
 exact (saved _ _ _ _ Log).
Qed.
End Prefix.

(* No witness for RAM contents, address equality, or page-walk success
   is needed. In particular, no producer at all requires both fields
   of the reference address to vanish. *)
Definition fields (a:location) (p i:bits):Prop :=
 match a with
 | NoneYet=>zeros 44=p /\ zeros 9= i
 | Metadata w=>
    let addr:=NBitsDef.extract 31 0 w in
    low 3 addr=zeros 3 /\ zext 24 (high 20 addr)=p /\ low 9 (high 29 addr)= i
 | Root pp va=>TLBAddressFields.physical (TLBAddressFields.ppn true pp)=p /\
               TLBAddressFields.vpn_index 2 va= i
 | Descend word va b=>TLBAddressFields.physical (TLBAddressFields.ppn false word)=p /\
               TLBAddressFields.vpn_index (if b then 1 else 0) va= i
 end.
Lemma meta addr p i :size addr=32 ->size p=44 ->size i=9 ->
 (zext 32 addr=TLBAddressFields.ref_addr p i <->
    low 3 addr=zeros 3 /\ zext 24 (high 20 addr)=p /\ low 9 (high 29 addr)= i).
Proof.
 move=> A P I.
 have Lo:low 3 addr ++ high 29 addr=addr by apply cat_low_high; by rewrite A.
 have Hi:low 9 (high 29 addr) ++ high 20 addr=high 29 addr.
 { rewrite -{1}(high_high addr (Logic.eq_refl true:20<=29)). apply cat_low_high. by rewrite size_high. }
 have B:low 3 addr=zeros 3 ->
     addr=address (high 20 addr) (low 9 (high 29 addr)).
 { move=> Bits. by rewrite /address Hi -Bits Lo. }
 have T:=TLBAddressFields.low_fields _ _ _ _ (size_high 20 addr) (size_low 9 (high 29 addr)) P I.
 split.
 - move=> Eq.
   have L:=f_equal (low 3) Eq.
   have Low:low 3 addr=zeros 3.
   { rewrite /TLBAddressFields.ref_addr /TLBPageAddressShape.TLBPageAddressShape.address
      (@low_size_cat 3 _ _ (size_zeros 3)) in L.
     rewrite /zext -{1}Lo -catA (@low_size_cat 3 _ _ (size_low 3 addr)) in L.
     exact L. }
   split;first exact Low. apply (proj1 T). by rewrite -(B Low).
 move=> [Low Rest]. rewrite {1}(B Low). exact (proj2 T Rest).
Qed.
Lemma criterion a p i : size p=44 -> size i=9 ->
 (zext 32 (physical a)=TLBAddressFields.ref_addr p i <-> fields a p i).
Proof.
 move=> P I. destruct a as [|w|pp va|word va b].
 - exact (TLBAddressFields.zero_fields _ _ P I).
 - exact (meta _ _ _ (size_extract 31 0 w) P I).
 - cbn [physical fields first].
   have V:=TLBAddressFields.displaced va 2 (or_introl Logic.eq_refl).
   rewrite /index /vpn CheckerWiring.fitted_twice in V.
   rewrite /TLBAddressFields.physical -TLBAddressFields.slice_root -V.
   exact (TLBAddressFields.low_fields _ _ _ _ (size_extract 19 0 (C.fit (Fuint 64) pp))
         (size_extract 26 18 (vpn va)) P I).
 cbn [fields physical descend].
 have K: (if b then 1 else 0) = 1 \/ (if b then 1 else 0) = 0 by destruct b;[left|right].
 have V:=TLBAddressFields.displaced va _ (or_intror K).
 rewrite /index /vpn CheckerWiring.fitted_twice in V.
 rewrite /TLBAddressFields.physical -TLBAddressFields.slice_child -V.
 apply TLBAddressFields.low_fields;[exact (size_extract _ _ _)| |exact P|exact I].
 by destruct b; rewrite /index size_extract.
Qed.
Section Edge.
Context {choices phase previous input finish} (v:edge_view choices phase previous input finish)
 (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs previous past.
Hypothesis Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous input false=Some finish.
Local Notation x:=(lane_store v).
Theorem port l p i : size p=44 -> size i=9 ->
 (Store.acc (TLBPairedQueue.addr_out l) x=TLBAddressFields.ref_addr p i <->
 fields (issued l x past).1 p i).
Proof.
 move=> P I.
 have A:=origin choices init initial Init xs previous past phase input finish v l Log Eval.
 have H:=f_equal (@fst bits bits) A.
 change (Store.acc (TLBPairedQueue.addr_out l) x=zext 32 (physical (issued l x past).1)) in H.
 rewrite H. exact (criterion _ _ _ P I).
Qed.
Theorem empty_report l : TLBPairedQueue.empty l x=true ->
 TLBReadMuxGeneral.TLBReadMuxGeneral.selected x=false ->
 (Store.acc (TLBPairedQueue.addr_out l) x,Store.acc (TLBPairedQueue.data_out l) x)=
 (zeros 64,zeros 64).
Proof.
 move=> Empty Absent.
 by rewrite (origin choices init initial Init xs previous past phase input finish v l Log Eval)
    /issued Empty /response Absent.
Qed.
End Edge.

(* The final observer already has a reverse RFObservation log. Peel
   the last edge here so callers need no extra execution witness. *)
Theorem logged choices init initial xs states x past l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs states (x::past) ->
 (Store.acc (TLBPairedQueue.addr_out l) x,Store.acc (TLBPairedQueue.data_out l) x)=
 widen (issued l x past).
Proof.
 move=> Init Trace. remember (x::past) as stores eqn:Eq in Trace.
 destruct Trace as [|prefix prev older i final st Prior Eval RootEq];first discriminate.
 injection Eq as Cur Tail. subst past. subst x.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in RootEq. have EqState:=Some_inj RootEq. subst st.
 exact (origin choices init initial Init _ _ _ _ _ _ v l Prior Eval).
Qed.
Theorem checked choices init initial xs states x past l p i :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs states (x::past) ->
 size p=44 -> size i=9 ->
 (Store.acc (TLBPairedQueue.addr_out l) x=TLBAddressFields.ref_addr p i <->
 fields (issued l x past).1 p i).
Proof.
 move=> Init Log P I.
 have H:=f_equal (@fst bits bits) (logged _ _ _ _ _ _ _ l Init Log).
 change (Store.acc (TLBPairedQueue.addr_out l) x=zext 32 (physical (issued l x past).1)) in H.
 rewrite H. exact (criterion _ _ _ P I).
Qed.
(* Matching an address does not require all SATP bits or all PTE
   bits to agree. In particular, flags and reserved bits are ignored. *)
Lemma same_page pp p : size p=44 ->
 (TLBAddressFields.physical pp=p <->
  low 20 pp=low 20 p /\ high 24 p=zeros 24).
Proof.
 move=> P. rewrite /TLBAddressFields.physical /zext.
 split.
 - move=> Eq. rewrite -Eq. split.
   + by rewrite (@low_size_cat 20 _ _ (size_low 20 pp)).
   by rewrite (@high_size_cat 24 _ _ (size_zeros 24)).
 move=> [Low Hi]. rewrite Low -Hi. apply cat_low_high. by rewrite P.
Qed.
Lemma root_fields pp va ref index : size ref=44 ->
 (fields (Root pp va) ref index <->
    (low 20 (TLBAddressFields.ppn true pp)=low 20 ref /\ high 24 ref=zeros 24) /\
    TLBAddressFields.vpn_index 2 va=index).
Proof.
 move=> P. cbn [fields]. split;move=> [A B];split;try exact B.
 - exact (proj1 (same_page _ _ P) A).
 exact (proj2 (same_page _ _ P) A).
Qed.
Lemma child_fields pte va b ref index : size ref=44 ->
 (fields (Descend pte va b) ref index <->
    (low 20 (TLBAddressFields.ppn false pte)=low 20 ref /\ high 24 ref=zeros 24) /\
    TLBAddressFields.vpn_index (if b then 1 else 0) va=index).
Proof.
 move=> P. cbn [fields]. split;move=> [A B];split;try exact B.
 - exact (proj1 (same_page _ _ P) A).
 exact (proj2 (same_page _ _ P) A).
Qed.
Print Assumptions logged.
Print Assumptions checked.
Print Assumptions empty_report.
End TLBWalkSource.
