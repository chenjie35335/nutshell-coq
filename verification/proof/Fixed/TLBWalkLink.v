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
From NutFixed Require Import TLBWalkSource.
Module TLBWalkLink.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows TLBAddressQueueMemory.TLBAddressQueueMemory TLBAddressPath TLBWalkSource.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
(* Retain the suffix at the instant a port was fed. A read from a
   populated slot can be arbitrarily far from that instant. *)
Fixpoint written l past : option (Store.t * seq Store.t) :=
 match past with
 | [::] => None
 | x::older => if TLBPairedQueue.accepted l x then Some (x,older) else written l older
 end.
Definition witness l x past :=
 if TLBPairedQueue.empty l x then Some (x,past) else written l past.
Definition from_witness (src : option (Store.t * seq Store.t)) :=
 if src is Some (y,earlier) then response y earlier else (NoneYet,zeros 64).
Lemma captured l x past : issued l x past=from_witness (witness l x past).
Proof.
 rewrite /issued /witness. case:(TLBPairedQueue.empty l x);first reflexivity.
 elim:past=>[|h t IH];first reflexivity.
 cbn [held_pair written]. by case:(TLBPairedQueue.accepted l h).
Qed.
(* The most recent update of the DTLB request address. *)
Fixpoint launch past :=
 match past with
 | [::] => None
 | x::older => if start x || advance x then Some x else launch older
 end.
Lemma launched past r : launch past=Some r -> start r=false ->
 last_request past=Descend (Store.acc 3605%num r) (Store.acc 3621%num r) (bit r 5171%num).
Proof.
 elim:past=>[|h t IH];first discriminate.
 cbn [launch last_request]. rewrite /load.
 case S:(start h);first by move=> [<-];rewrite S.
 case A:(advance h);first by move=> [<-].
 exact IH.
Qed.
Lemma began past r : launch past=Some r -> start r=true ->
 last_request past=Root (Store.acc 3603%num r) (Store.acc 3621%num r).
Proof.
 elim:past=>[|h t IH];first discriminate.
 cbn [launch last_request]. rewrite /load.
 case S:(start h);first by move=> [<-].
 case A:(advance h);first by move=> [<-];rewrite S.
 exact IH.
Qed.
Definition port_data parent x := Store.acc (TLBPairedQueue.data_out parent) x.
Definition page parent x := TLBAddressFields.ppn false (port_data parent x).
Section Run.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state)
 (xs:seq C.sample) (states:C.circuit_state) (x:Store.t) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs states (x::past).
Theorem first_level parent r y earlier p i :
 witness parent x past=Some (y,earlier) -> TLBReadMuxGeneral.TLBReadMuxGeneral.selected y=true ->
 bit y 4947%num=false -> launch earlier=Some r -> start r=true -> size p=44 -> size i=9 ->
 (Store.acc (TLBPairedQueue.addr_out parent) x=TLBAddressFields.ref_addr p i <->
  (low 20 (TLBAddressFields.ppn true (Store.acc 3603%num r))=low 20 p /\ high 24 p=zeros 24) /\
  TLBAddressFields.vpn_index 2 (Store.acc 3621%num r)= i).
Proof.
 move=> Dest Read Ordinary Prev Start P I.
 refine (iff_trans (TLBWalkSource.checked _ _ _ _ _ _ _ parent _ _ Init Log P I) _).
 rewrite (captured parent x past) Dest.
 cbn [from_witness]. rewrite /response Read Ordinary (began earlier r Prev Start).
 exact (root_fields _ _ _ _ P).
Qed.
Lemma word parent r older :
 witness parent x past=Some (r,older) -> TLBReadMuxGeneral.TLBReadMuxGeneral.selected r=true ->
 port_data parent x=TLBPairedQueue.fit (Store.acc 3605%num r).
Proof.
 move=> Src Sel. have H:=TLBWalkSource.logged _ _ _ _ _ _ _ parent Init Log.
 rewrite (captured parent x past) Src in H.
 cbn [from_witness] in H. rewrite /response Sel in H.
 exact (f_equal (@snd bits bits) H).
Qed.
(* Only a real child walk using that response, not the zero fallback
   or the metadata mux. Matching owner tags is sufficient, not
   necessary: unrelated reports can have the same page number. *)
Theorem linked parent child r older y earlier i :
 witness parent x past=Some (r,older) -> TLBReadMuxGeneral.TLBReadMuxGeneral.selected r=true ->
 witness child x past=Some (y,earlier) -> TLBReadMuxGeneral.TLBReadMuxGeneral.selected y=true ->
 bit y 4947%num=false -> launch earlier=Some r -> start r=false -> size i=9 ->
 (Store.acc (TLBPairedQueue.addr_out child) x=TLBAddressFields.ref_addr (page parent x) i <->
 high 24 (page parent x)=zeros 24 /\
 TLBAddressFields.vpn_index (if bit r 5171%num then 1 else 0) (Store.acc 3621%num r)= i).
Proof.
 move=> Src Sel Dest Read Ordinary Prev Adv I.
 have P:size (page parent x)=44 by rewrite /page /TLBAddressFields.ppn size_extract.
 refine (iff_trans (TLBWalkSource.checked _ _ _ _ _ _ _ child _ _ Init Log P I) _).
 rewrite (captured child x past) Dest.
 cbn [from_witness]. rewrite /response Read Ordinary (launched earlier r Prev Adv).
 refine (iff_trans (child_fields (Store.acc 3605%num r) (Store.acc 3621%num r)
   (bit r 5171%num) _ _ P) _).
 have Same:low 20 (TLBAddressFields.ppn false (Store.acc 3605%num r))=low 20 (page parent x).
 { rewrite /page (word parent r older Src Sel) -!TLBAddressFields.slice_child.
   by rewrite /TLBPairedQueue.fit CheckerWiring.fitted_twice. }
 split;first by move=> [[_ Hi] V];exact (conj Hi V).
 by move=> [Hi V];exact (conj (conj Same Hi) V).
Qed.
End Run.
Print Assumptions linked.
End TLBWalkLink.
