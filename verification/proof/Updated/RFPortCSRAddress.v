From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutProof Require ValueFlowCertificates.
From NutUpdated Require RFPortCSR64 CSRPortOwnerTypes CSRPortThreeView CSRPortReferenceAddress
 EventPortCommit.
Module RFCSRAddress.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module G := CSRColumns.
Module H := RFPortCSR64.RFCSR64.
Module M := CSRActual.
Module V := CSRVisible.
Module A := CSRPortReferenceAddress.CSRPortReferenceAddress.
Module W := CSRPortOwnerTypes.CSRPortOwnerTypes.
Module J := CSRPortThreeView.CSRPortThreeView.

Module Flow := ValueFlowCertificates.ValueFlowCertificates.
Definition flag k := match k with
 | G.RCI => 19553%num | G.RSI => 21887%num | G.RWI => 24051%num
 | G.RC => 26247%num | G.RS => 28418%num | G.RW => 30588%num end.
Definition belongs k r := (row_data r == RFCSR.output k) ==> (flag k \in row_flags r).
Lemma flags k : all (belongs k) writes.
Proof. case:k; vm_compute; reflexivity. Qed.
Definition gates := [::lo_module_0_stmt_26477;lo_module_0_stmt_26478;
 lo_module_0_stmt_26480;lo_module_0_stmt_26481;lo_module_0_stmt_26483;lo_module_0_stmt_26484;
 lo_module_0_stmt_26486;lo_module_0_stmt_26487;lo_module_0_stmt_26489;lo_module_0_stmt_26490;
 lo_module_0_stmt_26492;lo_module_0_stmt_26493].
Definition nop := [::(19145%num,(Fuint 32,from_nat 32 19))].
Lemma bound : all (check_node dictionary) gates.
Proof. vm_compute. reflexivity. Qed.
Lemma excludes k : Flow.check_value_target (flag k) [::false] (Flow.run_value_flow nop gates).
Proof. case:k; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module
 writes RFCSR.output.
Lemma winner_flag cfg s xs k :
 all (belongs k) xs -> winner cfg s xs=Some (RFCSR.output k) ->
 CSRRead.enabled s (flag k)=true.
Proof.
 induction xs as [|r rs IH]; first discriminate.
 cbn [all winner]. move/andP=> [First Rest]. case E:(row_active cfg s r); last exact (IH Rest).
 move=> Eq. have Same:=Some_inj Eq.
 have I:flag k \in row_flags r by apply (implyP First); apply/eqP.
 move/andP:E=>[Live _]. exact (allP Live _ I).
Qed.
Lemma selected_flag e s k : selected e s=Some (RFCSR.output k) ->
 is_zero (Store.acc 11610%num s)=false /\ CSRRead.enabled s (flag k)=true.
Proof.
 rewrite /selected. case Live:(is_zero _); first discriminate.
 move=> Hit. split; first reflexivity. exact (winner_flag _ _ _ _ (flags k) Hit).
Qed.
Lemma decoded k s : CSRRead.enabled s (flag k)=true -> A.decoded s=true.
Proof.
 unfold A.decoded,CSRRead.enabled,CSRPortData.CSRPortData.active.
 by case:k; cbn [flag]; move=> E; rewrite E ?orbT.
Qed.
Lemma not_nop {choices phase states st te} (snap:S.snapshot choices phase states st te) k :
 CSRRead.enabled (C.current_values st) (flag k)=true ->
 Store.acc 19145%num (C.current_values st) <> from_nat 32 19.
Proof.
 move=> Hit Nop.
 have Ty:=W.widths snap 19145%num 32 Logic.eq_refl.
 have Facts:Flow.frontier_facts te (C.current_values st) nop.
 { constructor; last constructor. split; [exact Ty|exact Nop]. }
 have Bad:=Flow.checked_value_target_sound _ _ _ _ choices phase [::] te _ Facts (equations snap _ bound) (excludes k).
 by rewrite /CSRRead.enabled Bad in Hit.
Qed.
Definition packet s :=
 Store.acc 8355%num s = sext 52 (A.address (J.payload (Store.acc 76023%num s))).
(* Projection at the issue operand boundary, as in CSRPortTransaction.projected. *)
Lemma projected word : J.adr (J.src (sext 52 (A.address word))) = A.address word.
Proof.
 have Len : size (A.address word) = 12 by rewrite /A.address size_extract.
 have Lo12 x : extract 11 0 x=low 12 x by symmetry; apply (@low_as_extract 12); reflexivity.
 have Lo64 x : extract 63 0 x=low 64 x by symmetry; apply (@low_as_extract 64); reflexivity.
 rewrite /J.adr /J.src Lo12 Lo64 !CSRRead.T.fit_uint_low.
 rewrite (low_low _ (leqnn 12)) (low_low _ (Logic.eq_refl true : 12<=64))
   (low_low _ (Logic.eq_refl true : 12<=64)).
 unfold sext. apply low_size_cat. exact Len.
Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem aligned e k : selected e y=Some (RFCSR.output k) -> packet x ->
 is_zero (Store.acc 8856%num x)=false /\ Store.acc 19671%num y=Store.acc 78886%num x.
Proof.
 move=> Sel Src. have [Live Flag]:=selected_flag _ _ _ Sel.
 have Snap:=RFStorage.snapshot u.
 have [Captured _]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 split; first exact Captured.
 have [Commit _]:=J.committed v w u Live (not_nop Snap k Flag).
 have [Port _]:=J.ports (RFStorage.snapshot v).
 have Addr:=A.reference Snap (negbT Live) (decoded k y Flag).
 unfold packet,lane_store in Src. unfold lane_store in Commit |- *.
 by rewrite Addr Commit Port Src projected.
Qed.
End Triple.
Inductive accepts e s prev : seq Store.t -> Prop :=
 | commit k origin rest :
   selected e s = Some (RFCSR.output k) -> wrote (index e) prev = true ->
   Store.acc 8279%num prev = from_nat 3 3 ->
   packet origin -> CSRXLen.rv64 s ->
   V.coherent (H.old_state k s) (M.dut_source (Store.acc 19671%num s) origin) ->
   accepts e s prev (origin::rest).
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final u Log Event.
 destruct Event as [k origin rest Sel Hit Unit Packet Mode Align].
 have [p [pre [i [w [Tail [Prev _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [old [j [v [_ [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst origin.
 have [Active Addr]:=aligned v w u _ _ Sel Packet.
 have Own:owner (lane_store v::rest)=Some (lane_store v) by rewrite /owner Active.
 apply (H.checked _ _ _ _ _ _ _ _ _ _ u Log).
 exact (H.commit _ _ _ _ k _ Sel Hit Own Unit (conj Addr (conj Mode Align))).
Qed.
Print Assumptions aligned.
Print Assumptions checked.
End RFCSRAddress.
