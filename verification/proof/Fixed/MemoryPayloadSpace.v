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
From firrtl Require Import LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import MemoryPayloadKeep MemoryPayloadPull MemoryPayloadValid EventPortCommit RFPortObservation RFPortStorage.
From NutFixed Require Import MemoryPayloadDrain MemoryPayloadParent MemoryPayloadLevel MemoryPayloadOccupancy TLBAddressPath.
Module MemoryPayloadSpace.
Import TLBAddressQueueMemory.TLBAddressQueueMemory
 CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero
 ActualFlatEdgeView ActualRegisterLane.
Local Notation port:=MemoryPayloadLevel.port.
Local Notation full:=TLBPairedQueue.full.
Local Notation path:=(CheckerWiring.chain S.table S.base CheckerWiring.regs 1).
Definition route d w e g h p q a j k t v x y i:=
 [&& path e g [::p], hit g (bin Bor (ref h) (ref 10663%num)),
 check_wire S.table S.base h 1, path h (MemoryPayloadPull.request (port d)) a,
 path w j [::q], hit j (gate (ref e) (num 1 [::true]) (ref k)),
 hit k (bin (Bcomp Beq) (ref t) blank), hit t (bin Band (ref v) (ref (full (port d)))),
 hit v (bin (Bcomp Beq) (ref x) (ref y)),
 check_wire S.table S.base (full (port d)) 1 & check_wire S.table S.base e i].
Definition row (d:bool):=if d then
 route d 10896%num 10136%num 10135%num 10100%num 92373 91517 [::90179;88497] 10895%num 10904%num 10910%num 10900%num 10903%num 10902%num 1
 else route d 10825%num 10127%num 10126%num 10097%num 92380 91601 [::90182;88500] 10824%num 10833%num 10839%num 10829%num 10832%num 10831%num 1.
Lemma checked d:row d.
Proof. destruct d;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation cold:=RFJointZeroPath.cold.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma request l:cold s 8990%num ->cold s (MemoryPayloadPull.request l).
Proof.
 move=> Low. unfold RFJointZeroPath.cold. case Y:(is_zero (Store.acc (MemoryPayloadPull.request l) s));first reflexivity.
 have [_ V]:=read snap _ _ (MemoryPayloadDrain.checked l) Logic.eq_refl.
 rewrite /ref value_ref in V. rewrite V in Y.
 have Active:=EventPortCommit.EventPortCommit.unfit _ _ Y.
 have H:is_zero (Store.acc 11610%num s)=false.
 { destruct l.
   - exact (proj1 (MemoryPayloadValid.origin0 snap Active)).
   - exact (proj1 (MemoryPayloadValid.origin1 snap Active)).
   - exact (proj1 (MemoryPayloadValid.origin2 snap Active)). }
 unfold RFJointZeroPath.cold in Low. by rewrite (EventPortCommit.EventPortCommit.from_reference snap H) in Low.
Qed.
Lemma free d w e g h p q a j k t v x y b:
 route d w e g h p q a j k t v x y 1 ->
 cold s 8990%num -> cold s (full (port d)) ->MemoryPayloadParent.available s w b e.
Proof.
 move=> /andP[P /andP[G /andP[W /andP[Q /andP[J /andP[A /andP[B /andP[D /andP[E /andP[X Z]]]]]]]]]] Low Empty.
 have [Ty Zero]:=MemoryPayloadPull.flush snap.
 have L:Store.acc h s=[::false].
 { rewrite (CheckerWiring.path_value snap _ _ _ _ Q). apply MemoryPayloadOccupancy.idle_bit;first by rewrite fit_uint_low size_low.
   exact (zero_fit _ _ (request _ Low)). }
 have Off:Store.acc e s=[::false].
 { have [_ Val]:=read snap _ _ G Logic.eq_refl.
   rewrite (CheckerWiring.path_value snap _ _ _ _ P) Val /bin /ref LoExpressionFacts.value_binary !value_ref.
   cbn [LoFirrtl.type_of_fexpr]. by rewrite (wire snap _ _ W) Ty L (Zero (or_introl Low)). }
 have [TV _]:=read snap _ _ E Logic.eq_refl.
 change (TE.vtyp v te=Fuint 1) in TV.
 have [TT VT]:=read snap _ _ D Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in VT.
 cbn [bin ref LoFirrtl.type_of_fexpr] in TT,VT.
 rewrite TV (wire snap _ _ X) in TT VT.
 change (TE.vtyp t te=Fuint 1) in TT.
 have Idle:Store.acc t s=[::false].
 { apply MemoryPayloadOccupancy.idle_bit;first by rewrite VT fit_uint_low size_low.
   rewrite VT. apply zero_fit. exact (zero_band_uint_right 1 1 _ _ Empty). }
 have [TK VK]:=read snap _ _ B Logic.eq_refl.
 change (TE.vtyp k te=Fuint 1) in TK.
 rewrite /bin /ref LoExpressionFacts.value_binary value_ref value_literal in VK.
 cbn [blank num LoFirrtl.type_of_fexpr] in VK. rewrite TT Idle in VK.
 have [_ VJ]:=read snap _ _ A Logic.eq_refl.
 rewrite /gate value_mux !value_ref value_literal in VJ.
 cbn [ref num LoFirrtl.type_of_fexpr] in VJ. rewrite TK Off VK in VJ.
 rewrite /MemoryPayloadParent.available /TLBAddressPath.bit (CheckerWiring.path_value snap _ _ _ _ J) VJ Off.
 by case:(is_zero (Store.acc b s)).
Qed.
Theorem space d:cold s 8990%num ->cold s (full (port d)) ->MemoryPayloadParent.open_slot d s.
Proof.
 move=> Low Empty. have Facts:=checked d.
 destruct d.
 - exact (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ 10906%num Facts Low Empty).
 exact (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ 10835%num Facts Low Empty).
Qed.
End Runtime.
Definition occupied d s:=TLBAddressPath.bit s 8990%num || TLBAddressPath.bit s (full (port d)).
Theorem history choices start xs final stores:
 RFObservation.logged choices start xs final stores ->
 forall r,List.In r stores ->forall d,MemoryPayloadParent.open_slot d r=false ->occupied d r.
Proof.
 move=> Log. induction Log as [|p prev tail i next st Log IH Eval Root].
 - by move=> r [].
 move=> r [E|In];last exact (IH r In).
 subst r. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same. subst st.
 move=> d Bad. apply/negPn/negP. rewrite /occupied /TLBAddressPath.bit negb_or !negbK.
 move=> /andP[Low Empty]. have Open:=space (RFStorage.snapshot v) d Low Empty.
 unfold lane_store in Open. by rewrite Bad in Open.
Qed.
Print Assumptions history.
End MemoryPayloadSpace.
