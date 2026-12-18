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
From NutFixed Require Import RFPortObservation CheckerSnapshot ActualEdgeSnapshot TLBReadMuxGeneral
 MemoryDataQueueMemory TLBAddressQueueMemory TLBAddressQueuePorts TLBAddressQueueInitial
 TLBAddressQueueEdge TLBAddressQueue TLBPTEData TLBPTERead.
Module TLBPairedQueue.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 TLBAddressQueueMemory.TLBAddressQueueMemory TLBAddressQueuePorts.TLBAddressQueuePorts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.

Definition full l := match l with Level0=>10855%num |Level1=>10784%num |Level2=>10713%num end.
Definition addr_out l := match l with Level0=>10673%num |Level1=>10668%num |Level2=>10662%num end.
Definition data_out l := match l with Level0=>11608%num |Level1=>11607%num |Level2=>11606%num end.
Definition fit (x:bits):=C.fit (Fuint 64) x.
Definition empty l s := AddressQueue.empty_flag (Store.acc (full l) s).
Definition accepted l s := ~~is_zero (Store.acc (fire l) s).
Definition pair s := (fit (Store.acc 4278%num s),fit (Store.acc 4275%num s)).
Definition bank l prev := (cell l (previous_ram prev),TLBPTEPorts.cell l (previous_ram prev)).
Definition blank := (zeros 64, zeros 64).
Fixpoint written l past :=
 match past with
 | [::] => blank
 | s::older => if accepted l s then pair s else written l older
 end.
Definition visible l s past:=if empty l s then pair s else written l past.
Lemma stored_data l address :
 C.get_memory (mid (TLBPTECell.memory l)) (C.initial_memories lo_module_0_stmts) address = zeros 64.
Proof.
 rewrite TLBAddressQueueInitial.TLBAddressQueueInitial.initial_memories_filter
   MemoryDataQueueMemory.MemoryDataQueueMemory.all_actual_memories.
 destruct l;vm_compute;reflexivity.
Qed.
Lemma initial choices init start l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 bank l start=blank.
Proof.
 move=> Eval.
 have [state [ports [statements [Root [Lookup Memories]]]]]:=
  TLBAddressQueueInitial.TLBAddressQueueInitial.successful_initial_memories _ _ _ _ _ _ _ _ _ Eval.
 have Top: C.find_module 0%num [::lo_module_0]=Some(@FInmod VarOrder.T 0%num lo_module_0_ports lo_module_0_stmts) by reflexivity.
 rewrite Top in Lookup. injection Lookup as Ports Statements. subst ports statements.
 rewrite /bank /cell /TLBPTEPorts.cell /previous_ram Root Memories.
 by rewrite stored_data TLBAddressQueueInitial.TLBAddressQueueInitial.actual_initial_value.
Qed.
Section Edge.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous inputs false=Some states).
Local Notation x := (lane_store v).
Lemma step l: bank l states=if accepted l x then pair x else bank l previous.
Proof.
 have Fire : is_zero (Store.acc (fire l) x)= ~~accepted l x by rewrite /accepted negbK.
 have FireD : is_zero (Store.acc (TLBPTEPorts.fire l) x)= ~~accepted l x.
 { destruct l;exact Fire. }
 have P:=TLBPTEEdge.update v Eval l _ FireD.
 have A:=TLBAddressQueueEdge.TLBAddressQueueEdge.update v Eval l _ Fire.
 rewrite /bank /previous_ram (view_root v) A P.
 by case:(accepted l x).
Qed.
Lemma read l :
 (Store.acc (addr_out l) x,Store.acc (data_out l) x)=
 if empty l x then pair x else (fit (bank l previous).1,fit (bank l previous).2).
Proof.
 have Snap:=ActualEdgeSnapshot.snap v.
 have A: Store.acc (addr_out l) x = AddressQueue.queue_word x (full l) (ram l).
 { destruct l; [exact (AddressQueue.dequeue_2 Snap)|exact (AddressQueue.dequeue_1 Snap)|exact (AddressQueue.dequeue_0 Snap)]. }
 have B: Store.acc (data_out l) x = PTEQueue.queue_word x (full l) (TLBPTECell.ram l).
 { destruct l; [exact (PTEQueue.data_2 Snap)|exact (PTEQueue.data_1 Snap)|exact (PTEQueue.data_0 Snap)]. }
 rewrite A B /AddressQueue.queue_word /PTEQueue.queue_word (TLBAddressQueueEdge.TLBAddressQueueEdge.old_value v Eval)
    (TLBPTEEdge.old_value v Eval) /empty.
 change ((fit (if AddressQueue.empty_flag (Store.acc (full l) x) then Store.acc 4278%num x else (bank l previous).1),
          fit (if AddressQueue.empty_flag (Store.acc (full l) x) then Store.acc 4275%num x else (bank l previous).2))=(if empty l x then pair x else (fit (bank l previous).1,fit (bank l previous).2))).
 by rewrite /empty;case:(AddressQueue.empty_flag (Store.acc (full l) x)).
Qed.
Lemma captured :
 pair x=if TLBReadMuxGeneral.TLBReadMuxGeneral.selected x
        then (zext 32 (Store.acc 3649%num x),fit (Store.acc 3605%num x))
        else blank.
Proof.
 have [W [D [A V]]]:=PTECapture.captured (ActualEdgeSnapshot.snap v).
 rewrite /pair /fit /lane_store A D.
 case:(TLBReadMuxGeneral.TLBReadMuxGeneral.selected _).
 - by rewrite CheckerWiring.fitted_twice (TLBReadMuxGeneral.TLBReadMuxGeneral.fit_address _ W).
 by vm_compute;reflexivity.
Qed.
End Edge.
Theorem history choices init start samples states stores l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start samples states stores ->
 bank l states=written l stores.
Proof.
 move=> Init Log. induction Log as [|prefix previous past sample result st Prior IH Eval Root].
 - exact (initial _ _ _ _ Init).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst st.
 by rewrite (step v Eval) IH.
Qed.
Lemma stored_fit l past: (fit (written l past).1, fit (written l past).2) = written l past.
Proof.
 elim:past=>[|s past IH].
 - by vm_compute;reflexivity.
 cbn [written]. case:(accepted l s);last exact IH.
 rewrite /pair /fit. cbn [fst snd]. by rewrite !CheckerWiring.fitted_twice.
Qed.
Theorem current {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) init start samples stores l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start samples previous stores ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous inputs false=Some states ->
 (Store.acc (addr_out l) (lane_store v),Store.acc (data_out l) (lane_store v))=
 visible l (lane_store v) stores.
Proof.
 move=> Init Log Eval. by rewrite (read v Eval l) (history _ _ _ _ _ _ l Init Log) stored_fit.
Qed.
(* Every same-cycle bypass and every historical writer carries address
   and data from the same walker response. The predecessor lookup is
   newest-first, so a simultaneous replacement keeps the old visible pair. *)
Definition reported s :=
 if TLBReadMuxGeneral.TLBReadMuxGeneral.selected s
 then (zext 32 (Store.acc 3649%num s),fit (Store.acc 3605%num s))
 else blank.
Fixpoint latest l past :=
 match past with
 | [::]=>None
 | h::t=>if accepted l h then Some h else latest l t
 end.
Definition owner l s past := if empty l s then Some s else latest l past.
Definition sample (source:option Store.t):=if source is Some h then reported h else blank.
Lemma earlier choices start xs states stores l:
 RFObservation.logged choices start xs states stores ->
 written l stores=sample (latest l stores).
Proof.
 move=> Log. induction Log as [|prefix previous past i finish st Prior IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst st.
 cbn [written latest]. case:(accepted l _);last exact IH.
 exact (captured v).
Qed.
Theorem observed {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) init start samples stores l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start samples previous stores ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous inputs false=Some states ->
 (Store.acc (addr_out l) (lane_store v),Store.acc (data_out l) (lane_store v))=
 sample (owner l (lane_store v) stores).
Proof.
 move=> Init Log Eval.
 rewrite (current v _ _ _ _ l Init Log Eval) /visible /owner.
 case:(empty l _);first exact (captured v).
 exact (earlier _ _ _ _ _ l Log).
Qed.
Print Assumptions observed.
End TLBPairedQueue.
