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
From NutFixed Require Import MemoryPayloadLevel.
From firrtl Require Import LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import MemoryPayloadRetention.
From NutFixed Require Import MemoryPayloadPortTag MemoryPayloadCountdown MemoryPayloadTagHistory.
Module MemoryPayloadParent.
Import TLBAddressQueueMemory.TLBAddressQueueMemory
 CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Notation key:=TLBAddressQueuePorts.TLBAddressQueuePorts.fire.
Local Notation bit:=TLBAddressPath.bit.
Local Notation route:=MemoryPayloadAccepted.route.
Local Notation port:=MemoryPayloadLevel.port.
Local Notation idx:=MemoryPayloadLevel.idx.
Definition available s w b e:=(Store.acc w s==[::true]) && ~~(bit s b && bit s e).
Definition open_slot (q:bool) s:=if q then available s 10896%num 10906%num 10136%num
 else available s 10825%num 10835%num 10127%num.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma permit f a b c d e w v g h pos:
 route f a b c d e w v g h pos ->
 TE.vtyp h te=Fuint 1 -> Store.acc h s=[::true] ->
 Store.acc 9656%num s=[::true] ->
 available s w b e ->TLBPairedQueue.accepted f s.
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[W /andP[V /andP[P G]]]]]]] Ty Slot Rpt /andP[/eqP Ready NotBypass].
 have [TG Input]:=read snap _ _ G Logic.eq_refl.
 have En:Store.acc v s=[::true].
 { rewrite (CheckerWiring.path_value snap _ _ _ _ P) Input /bin /ref LoExpressionFacts.value_binary !value_ref.
   cbn [LoFirrtl.type_of_fexpr].
   by rewrite (wire snap _ _ (proj1 (andP MemoryPayloadLevel.roots))) Ty Slot Rpt. }
 have [TD Out]:=read snap _ _ E Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in Out.
 cbn [bin ref LoFirrtl.type_of_fexpr] in TD,Out.
 rewrite (wire snap _ _ W) (wire snap _ _ V) in TD Out.
 change (TE.vtyp d te=Fuint 1) in TD.
 have Val:Store.acc d s=[::true] by rewrite Out Ready En.
 have [TC Gate]:=read snap _ _ D Logic.eq_refl.
 rewrite /gate value_mux value_literal !value_ref in Gate.
 cbn [blank gate ref LoFirrtl.type_of_fexpr] in TC,Gate. rewrite TD in TC Gate.
 change (TE.vtyp c te=Fuint 1) in TC.
 have [TA Last]:=read snap _ _ B Logic.eq_refl.
 rewrite /gate value_mux !value_ref in Last.
 cbn [gate ref LoFirrtl.type_of_fexpr] in TA,Last. rewrite TC TD in TA Last.
 change (TE.vtyp a te=Fuint 1) in TA.
 have [_ Alias]:=read snap _ _ A Logic.eq_refl.
 rewrite /ref value_ref in Alias. cbn [LoFirrtl.type_of_fexpr] in Alias. rewrite TA in Alias.
 change (~~is_zero (Store.acc (key f) s)=true).
 rewrite Alias Last Gate Val.
 unfold TLBAddressPath.bit in NotBypass.
 case:(is_zero (Store.acc b s)) in NotBypass |- *;
    case:(is_zero (Store.acc e s)) in NotBypass |- *;try reflexivity;try discriminate NotBypass.
 all: match goal with |- ?Y => idtac Y end;reflexivity.
Qed.
Lemma reported:TLBAddressPath.advance s ->Store.acc 9656%num s=[::true].
Proof.
 move=> /andP[/andP[/andP[/andP[/andP[/andP[Cold One] Two] Resp] _] _] _].
 have [_ [_ [_ Valid]]]:=PTECapture.captured snap.
 unfold TLBAddressPath.bit in Cold,One,Two,Resp.
 have Select:TLBReadMuxGeneral.TLBReadMuxGeneral.selected s.
 { unfold TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
   rewrite -(MemoryPayloadPortTag.twin snap).
   rewrite negbK in Cold. rewrite negbK in One. by rewrite Cold One (negbTE Two) (negbTE Resp). }
 by rewrite (CheckerWiring.path_value snap _ _ _ _ MemoryPayloadAccepted.path) Valid Select.
Qed.
Theorem accepted d: size (Store.acc 4296%num s)= 2 ->
 TLBAddressPath.advance s ->bit s 5171%num=d ->
 open_slot d s ->TLBPairedQueue.accepted (port d) s.
Proof.
 move=> Size Adv Agree Ready.
 have [a [b Level]]:=MemoryPayloadTagHistory.pair_bits _ Size.
 have High:=MemoryPayloadCountdown.upper snap a b Level Adv. subst b.
 have Same:a=d.
 { unfold TLBAddressPath.bit in Agree.
   rewrite (TLBAddressBuilders.level snap _ Level) in Agree.
   by destruct a. }
 subst a.
 have [T Eq]:=read snap _ _ (MemoryPayloadLevel.eqs d) ltac:(by destruct d).
 have Ty:TE.vtyp (idx d) te=Fuint 1.
 { cbn [bin ref LoFirrtl.type_of_fexpr] in T.
   rewrite ?(wire snap _ _ (proj2 (andP MemoryPayloadLevel.roots))) in T. exact T. }
 have Flag:Store.acc (idx d) s=[::true].
 { have Value:=MemoryPayloadLevel.emitted snap _ _ Level Adv.
   destruct d;rewrite Eq /bin /ref /MemoryPayloadLevel.mask /num LoExpressionFacts.value_binary value_literal value_ref;
     cbn [LoFirrtl.type_of_fexpr];by rewrite (wire snap _ _ (proj2 (andP MemoryPayloadLevel.roots))) Value. }
 have Facts:=MemoryPayloadAccepted.certified (port d).
 destruct d;exact (permit _ _ _ _ _ _ _ _ _ _ _ Facts Ty Flag (reported Adv) Ready).
Qed.
End Runtime.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem history choices init start xs final stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final stores ->
 forall r, List.In r stores ->TLBAddressPath.advance r ->
 forall d, bit r 5171%num=d ->open_slot d r ->TLBPairedQueue.accepted (port d) r.
Proof.
 move=> Init Log. induction Log as [|p prev tail i next st Log IH Eval Root].
 - by move=> r [].
 move=> r [E|In];last exact (IH r In).
 subst r. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same. subst st.
 move=> Adv d Agree Ready.
 have [[old [At Size]] _]:=MemoryPayloadRetention.history choices _ start p prev tail Init Log.
 have W:size (Store.acc 4296%num (lane_store v))= 2
   by rewrite (TLBAddressCursor.carry v TLBAddressCursor.Level _ At).
 exact (accepted (RFStorage.snapshot v) d W Adv Agree Ready).
Qed.
Print Assumptions history.
End MemoryPayloadParent.
