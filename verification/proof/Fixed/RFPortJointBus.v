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
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortForwardBank ForwardNodes.
Module RFJointBus.
Module H:=RFForwardHazard.
Module I:=RFForwardIssue.
Module A:=RFForwardOperands.
Module J:=RFJoint.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition port (mult right:bool):=if mult then (if right then 76046%num else 76047%num)
 else if right then 76116%num else 76117%num.
Definition sliced (right:bool):=if right then 75911%num else 75913%num.
Definition position (mult right:bool):=if mult then (if right then 23534 else 23533)
 else if right then 23468 else 23467.
Lemma route m r: chain S.table S.base regs 64 (port m r) (sliced r) [::position m r].
Proof. destruct m,r;vm_compute;reflexivity. Qed.
Lemma cut r: CSRRead.hit (sliced r) (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (I.held r))).
Proof. destruct r;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma value {choices phase states st te} (snap:S.snapshot choices phase states st te) m r:
 let s:=C.current_values st in Store.acc (port m r) s=low 64 (Store.acc (I.held r) s).
Proof.
 move=>s. have [_ V]:=CSRRead.read snap _ _ (cut r) Logic.eq_refl.
 change (Store.acc (sliced r) s=C.fit (Fuint 64) (extract 63 0 (Store.acc (I.held r) s))) in V.
 rewrite /s (path_value snap _ _ _ _ (route m r)). unfold s in V.
 by rewrite V !T.fit_idempotent -(@low_as_extract 64 _ Logic.eq_refl) T.fit_uint_low low_low.
Qed.
Lemma execution choices initial xs states stores :
 logged choices initial xs states stores -> ProtocolRun.execute choices initial xs states.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root];first reflexivity.
 unfold ProtocolRun.execute in IH |- *.
 rewrite -cats1 R.execute_samples_append add0n IH. exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.
Lemma samples choices initial xs states u past :
 logged choices initial xs states (u::past) -> xs<>[::].
Proof.
 move=>Log. remember (u::past) as l eqn:E in Log.
 destruct Log as [|p prev tail sample states st Log Eval Root];first discriminate.
 move=> Empty. have L:=congr1 size Empty. by rewrite size_rcons in L.
Qed.
(* A request may precede retirement by arbitrarily many EX stalls or MDU
   iterations. Exclude intervening clobbers only for this particular source. *)
Definition access (i:nat) r w newer x older :=
 exists stalls issue tail, older=stalls++issue::tail /\
 RFCSRIssue.issued older=Some issue /\
 Store.acc (A.source_kind r) issue=[::false] /\ H.number r issue = i /\
 H.running w /\ H.eligible r issue (newer++x::stalls).
Lemma bus choices init start xs final u w newer x older m r index :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 access index r w newer x older ->
 Store.acc (port m r) x = (if index==0 then zeros 64 else J.before index (w::newer++x::older)).
Proof.
 move=> Init Log [stalls [issue [tail [Eq [Pulse [Kind [Index [Running Grant]]]]]]]].
 subst older.
 have Exec:=execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have Scan:=RFForwardLedger.recorded _ _ _ _ _ _ Hist Log.
 have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
 have [p1 [s1 [i1 [v1 [Log2 _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log1.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log2 newer (x::stalls++issue::tail) Logic.eq_refl.
 have [px0 [sx0 [ix0 [vx [_ [_ [stx [tx [View X]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Dut:=value View m r. cbn zeta in Dut. rewrite X in Dut.
 have Forward:=I.actual _ _ _ _ _ _ _ r AtX Pulse Kind.
 have Ledger:=proj2 (proj2 Scan).
 have Adj:logged choices start p1 s1 ((newer++x::stalls)++issue::tail).
 { by rewrite -catA. }
 have L:RFForwardLedger.scanned ((newer++x::stalls)++issue::tail).
 { by rewrite -catA. }
 have Gr:=H.resolve _ _ _ _ _ _ _ r Adj Grant.
 have Data:=RFForwardSchedule.read _ _ _ _ _ _ _ r Adj L Gr.
 change (A.forwarded r issue=if H.number r issue==0 then zeros 64
   else source (latest (H.number r issue) ((newer++x::stalls)++issue::tail))) in Data.
 change (is_zero (Store.acc 8544%num w)=true) in Running.
 rewrite Dut Forward Data Index -catA /J.before /prior Running.
 case: (index==0);first exact J.low_zero.
 exact (J.low_source _).
Qed.
Print Assumptions bus.
End RFJointBus.
