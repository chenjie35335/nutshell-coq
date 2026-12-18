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
From NutFixed Require Import DUTAdd64Cone RFPortArithmetic RFPortLocalStep.

From NutFixed Require Import RFPortWriteback RFPortStorage CSRPortCursorBase
 RFPortProduct RFPortJoint CheckerRowsExact CSRPortLog.
From NutProof Require DUTImmediatePayloadFormats Word32SignExtensionFacts SignedWordQuotientAgreement.
From NutProof Require Import LoRFInitializationFacts.
From NutFixed Require Import RFPortCapture RFPortCommit RFPortJointUnitRegister RFPortJointUnitCapture RFPortJointLaneHistory RFPortJointUnitRange RFPortCompare RFPortLink
 RFPortLoadReference RFPortLoadReferenceShift FixedCSRReadResult FixedCSRCommon FixedCSRReadPorts
 FixedCSRPrefixWires FixedCSRPrefixTypes FixedCSRPresence FixedCSRXLen CSRPortCompressedRead CSRPortResetRun EventPortCommit
 RFPortCLUIReference RFPortDivUnsigned RFPortDivUnsignedWord RFPortMulMoreBindings RFPortShiftRef RFPortSignedReferenceSelect RFPortSignedRemainderSelect RFPortSignedWordReference RFPortWordReference.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
From NutFixed Require Import RFPortALU RFPortLogical RFPortShiftDUT RFPortWordDUT RFPortSub RFPortLoadRoute
 RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortMul RFPortJointCSRDUT RFPortCSRVisible
 CheckerSnapshot CheckerWiring RFPortLoadEffects.
From NutProof Require ValueFlowCertificates MUL64Arithmetic.
From NutFixed Require Import RFPortMulPipeline.
From NutFixed Require Import RFPortJointEffects RFPortJointSourceValues RFPortJointReads RFPortJointWindow RFPortJointActive
 RFPortJointBus RFPortCSRHistory RFPortForwardEX RFPortForwardBank RFPortForwardRead RFPortForwardOperands RFPortForwardSelect
 RFPortForwardTypes RFPortForwardMux RFPortForwardIssue RFPortForwardLedger RFPortJointPCIssue RFPortJointWBEnable
 RFPortJointWriteAtEX RFPortJointEnableOrigin ForwardNodes CommitPCContract.
Module RFJointIssuePayload.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFArithmetic RFJointEffects RFWriteback RFCapture
 ForwardNodes.ForwardNodes CSRRead RFForwardSelectors RFForwardMux.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
(* These are OR gates after four independent masks. Even a simultaneous
   literal and bypass selection is represented, with no hazard premise. *)
Definition packed (kind ex wb:bool) (lit forwarded bypass rf:bits):=
 C.fit (Fuint 64) (orB (C.fit (Fuint 64) (orB
  (C.fit (Fuint 64) (orB (operand_mask64 kind lit) (if ex then forwarded else zeros 64)))
  (if wb && ~~ex then bypass else zeros 64)))
  (operand_mask64 (~~kind && ~~ex && ~~wb) rf)).
Definition kind r x:=~~is_zero (Store.acc (RFForwardOperands.source_kind r) x).
Definition literal (r:bool) x:=if r then Store.acc 8488%num x else
 CommitPCContract.CommitPCContract.pc_sign_extension39 (Store.acc 8541%num x).
Definition input r s exdata wbdata rf:=
 packed (kind r s) (RFForwardOperands.ex r s) (RFForwardOperands.wb r s)
  (literal r s) exdata wbdata rf.
Lemma kind_path r:chain S.table S.base regs 1 (RFForwardOperands.source_kind r)
 (if r then 1213%num else 1215%num) (if r then [::93966;102376] else [::93965;102375]).
Proof. destruct r;vm_compute;reflexivity. Qed.
Section View.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma kind_bit r:exists b:bool,Store.acc (RFForwardOperands.source_kind r) s=[::b].
Proof. apply RFForwardTypes.bit1. by rewrite (path_value snap _ _ _ _ (kind_path r)) P.fit_uint_low size_low. Qed.
Lemma left_mux:Store.acc 8926%num s=
 input false s (low 64 (Store.acc 8417%num s)) (low 64 (Store.acc 8425%num s)) (RFForwardRead.bank_value false s).
Proof.
 have [tag Kind]:=kind_bit false. change (Store.acc 8503%num s=[::tag]) in Kind.
 have [ex Ex]:=W.bit81210 snap. have [wb Wb]:=W.bit81384 snap.

 have Facts:V.frontier_facts te s (left_frontier tag ex wb).
 { constructor;first exact (conj (W.t8503 snap) Kind).
   constructor;first exact (conj (W.t81210 snap) Ex).
   constructor;first exact (conj (W.t81384 snap) Wb). constructor. }
 have Eq:=equations snap _ left_ok.
 have [_ S0]:=selector_46144_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S1]:=selector_46142_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S2]:=selector_46141_value _ _ _ _ _ _ _ _ Facts Eq.
 have [T81342 M81342]:=mask snap _ _ _ _ n81342 (W.t81346 snap) S0.
 have [T81341 M81341]:=mask snap _ _ _ _ n81341 (W.t8417 snap) Ex.
 have [T81339 M81339]:=mask snap _ _ _ _ n81339 (W.t8425 snap) S1.
 have [T81337 M81337]:=mask snap _ _ _ _ n81337 (W.t81343 snap) S2.
 have [T81340 M81340]:=pair snap _ _ _ n81340 T81342 T81341.
 have [T81338 M81338]:=pair snap _ _ _ n81338 T81340 T81339.
 have [T81214 M81214]:=pair snap _ _ _ n81214 T81338 T81337.

 have [_ D]:=CSRRead.read snap _ _ n81208 Logic.eq_refl.
 have Ty:E.type_of_fexpr (ref 81226%num) te=Fuint 64:=T81214.
 rewrite Ty T.value_ref in D.
 have Bank:=RFForwardRead.actual snap false. change (Store.acc 81355%num s=RFForwardRead.bank_value false s) in Bank.
 rewrite (path_value snap _ _ _ _ lhs) D -!T.fit_uint_low !T.fit_idempotent
    M81214 M81338 M81340 M81342 M81341 M81339 M81337 Bank (RFJointPCIssue.sign_value snap).
 unfold input,kind,RFForwardOperands.ex,RFForwardOperands.wb,literal.
 cbn [RFForwardOperands.source_kind RFForwardOperands.ex_flag RFForwardOperands.wb_flag].
 rewrite Kind Ex Wb T.fit_idempotent /packed !T.fit_uint_low. destruct tag,ex,wb;reflexivity.
Qed.
Lemma right_mux:Store.acc 8925%num s=
 input true s (low 64 (Store.acc 8417%num s)) (low 64 (Store.acc 8425%num s)) (RFForwardRead.bank_value true s).
Proof.
 have [tag Kind]:=kind_bit true. change (Store.acc 8502%num s=[::tag]) in Kind.
 have [ex Ex]:=W.bit81209 snap. have [wb Wb]:=W.bit81333 snap.

 have Facts:V.frontier_facts te s (right_frontier tag ex wb).
 { constructor;first exact (conj (W.t8502 snap) Kind).
   constructor;first exact (conj (W.t81209 snap) Ex).
   constructor;first exact (conj (W.t81333 snap) Wb). constructor. }
 have Eq:=equations snap _ right_ok.
 have [_ S0]:=selector_46093_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S1]:=selector_46092_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S2]:=selector_46091_value _ _ _ _ _ _ _ _ Facts Eq.
 have [T81292 M81292]:=mask snap _ _ _ _ n81292 (W.t8488 snap) S0.
 have [T81291 M81291]:=mask snap _ _ _ _ n81291 (W.t8417 snap) Ex.
 have [T81289 M81289]:=mask snap _ _ _ _ n81289 (W.t8425 snap) S1.
 have [T81287 M81287]:=mask snap _ _ _ _ n81287 (W.t81293 snap) S2.
 have [T81290 M81290]:=pair snap _ _ _ n81290 T81292 T81291.
 have [T81288 M81288]:=pair snap _ _ _ n81288 T81290 T81289.
 have [T81213 M81213]:=pair snap _ _ _ n81213 T81288 T81287.

 have [_ D]:=CSRRead.read snap _ _ n81207 Logic.eq_refl.
 have Ty:E.type_of_fexpr (ref 81225%num) te=Fuint 64:=T81213.
 rewrite Ty T.value_ref in D.
 have Bank:=RFForwardRead.actual snap true. change (Store.acc 81305%num s=RFForwardRead.bank_value true s) in Bank.
 rewrite (path_value snap _ _ _ _ rhs) D -!T.fit_uint_low !T.fit_idempotent
    M81213 M81288 M81290 M81292 M81291 M81289 M81287 Bank.
 unfold input,kind,RFForwardOperands.ex,RFForwardOperands.wb,literal.
 cbn [RFForwardOperands.source_kind RFForwardOperands.ex_flag RFForwardOperands.wb_flag].
 rewrite Kind Ex Wb T.fit_idempotent /packed !T.fit_uint_low. destruct tag,ex,wb;reflexivity.
Qed.
End View.
(* Use each producer's actual pulse history. Forwarding from a killed
   load, if selected, remains present and is not assumed to retire. *)
Definition file r issue tail:=
 let n:=to_nat (Store.acc (RFForwardBank.src r) issue) in
 if n==0 then zeros 64 else physical (RFJointSourceValues.reg n) tail.
Definition read_issue r issue tail:=input r issue
 (performance (RFForwardEX.writer issue) issue) (captured tail) (file r issue tail).
Fixpoint issued (older:seq Store.t):option (Store.t*seq Store.t):=
 if older is issue::tail then
   if is_zero (Store.acc 8924%num issue) then issued tail else Some (issue,tail)
 else None.
Lemma project older:option_map fst (issued older)=RFCSRIssue.issued older.
Proof.
 elim:older=>[|s tail IH];first reflexivity.
 cbn [issued RFCSRIssue.issued]. case:(is_zero _);[exact IH|reflexivity].
Qed.
Lemma occurs older issue tail:issued older=Some (issue,tail) ->
 exists newer,older=newer++issue::tail.
Proof.
 elim:older=>[|s past IH];first discriminate. cbn [issued].
 case:(is_zero _).
 - move=> H. have [before E]:=IH H. exists (s::before). by rewrite E.
 move=> H. have E:=Some_inj H. injection E as L Q. subst s past. exists [::]. reflexivity.
Qed.
Lemma valid_index n:0<n ->n<32 ->index (RFJointSourceValues.reg n)=n.
Proof.
 move=> Pos Bound. have Member:n \in iota 1 31 by rewrite mem_iota Pos.
 rewrite -ReferenceLayout.indices in Member.
 have In:List.In n (map index lanes).
 { move:Member. generalize (map index lanes). elim=> [|a xs IH] //.
   rewrite inE. case/orP=>[/eqP ->|H];[by left|right;exact (IH H)]. }
 apply List.in_map_iff in In. have [e [Eq Hit]]:=In. subst n.
 by rewrite (RFJointSourceValues.reg_index e Hit).
Qed.
Section Origins.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Lemma file_ok xs final issue tail r:logged choices start xs final (issue::tail) ->
 RFForwardRead.bank_value r issue=file r issue tail.
Proof.
 move=> Log.
 have Exec:=RFJointBus.execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have Scan:=proj1 (RFForwardLedger.recorded _ _ _ _ _ _ Hist Log).
 have [p [prev [j [v [Tail [_ [s [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 pose addr:=Store.acc (RFForwardBank.src r) issue. pose n:=to_nat addr.
 have W:=RFForwardBank.index_width Snap r. rewrite Eq in W. change (size addr=5) in W.
 have Bound:n<32. { have B:=to_nat_bounded addr. rewrite W in B. exact B. }
 unfold RFForwardRead.bank_value,file. fold addr. fold n.
 case Zero:(n==0);first reflexivity.
 have Pos:0<n by rewrite lt0n Zero.
 pose e:=RFJointSourceValues.reg n.
 have EqN:index e=n:=valid_index n Pos Bound.
 have H:=RFJointWriteOrigin.history _ _ _ _ _ e Tail. rewrite EqN in H.
 exact (Logic.eq_trans (RFForwardLedger.read n _ _ Pos Bound Scan)
  (Logic.eq_trans H (Logic.eq_trans (RFJointUnitRange.history _ _ _ _ _ _ e Init Tail)
    (RFJointEffects.latest_issue _ _ _ _ _ _ e Init Tail)))).
Qed.
Lemma projected xs final issue tail r:logged choices start xs final (issue::tail) ->
 Store.acc (RFForwardOperands.operand r) issue=read_issue r issue tail.
Proof.
 move=> Log. have Bank:=file_ok _ _ _ _ r Log.
 have ALU:=List.Forall_inv (RFALU.results _ _ _ _ _ Log).
 have [p [prev [j [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst issue.
 pose snap:=RFStorage.snapshot v.
 have Sel:=RFForwardEX.actual snap.
 have Ex:low 64 (Store.acc 8417%num (lane_store v))=performance (RFForwardEX.writer (lane_store v)) (lane_store v).
 { rewrite Sel -P.fit_uint_low. exact (RFJointEffects.performance_at v _ ALU). }
 have [_ [_ Ok]]:=RFJointUnitRange.reachable _ _ _ p Init _ _ _ _ v (RFJointUnitRange.executed _ _ _ _ _ Tail).
 have WB:low 64 (Store.acc 8425%num (lane_store v))=captured tail.
 { rewrite (RFJointWriteOrigin.actual snap) (RFJointUnitRange.selected _ Ok) /RFJointUnitRange.result_at
      P.fit_uint_low (low_low _ (leqnn 64)) -P.fit_uint_low.
   exact (RFJointEffects.filled _ _ _ _ _ _ Init Tail _ _ _ v). }
 unfold read_issue. rewrite -Ex -WB -Bank. destruct r;[exact (right_mux snap)|exact (left_mux snap)].
Qed.
Definition operand r older:=if issued older is Some (issue,tail) then low 64 (read_issue r issue tail) else zeros 64.
Lemma buses xs final x older issue tail:logged choices start xs final (x::older) ->
 issued older=Some (issue,tail) ->forall m r,Store.acc (RFJointBus.port m r) x=operand r older.
Proof.
 move=> Log Pick m r. have [newer Split]:=occurs _ _ _ Pick.
 have Pulse:=project older. rewrite Pick in Pulse.
 have [p [prev [j [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have [z [old Sub]]:=RFProduct.suffix _ _ _ _ _ Tail newer (issue::tail) Split.
 have Own:RFCSRIssue.issued older=Some issue:=Logic.eq_sym Pulse.
 have Held:=RFCSRIssue.history _ _ _ _ Own _ _ _ _ _ v Tail.
 have E:Store.acc (RFForwardIssue.held r) (lane_store v)=C.fit (Fuint 64) (Store.acc (RFForwardOperands.operand r) issue).
 { destruct r;[exact (Held RFCSRIssue.G.Right)|exact (Held RFCSRIssue.G.Left)]. }
 rewrite (RFJointBus.value (RFStorage.snapshot v) m r) E P.fit_uint_low (low_low _ (leqnn 64))
    (projected _ _ _ _ r Sub) /operand Pick. reflexivity.
Qed.
(* The multiplier is a four-edge pipeline. Do not use operands at
   writeback as substitutes for the launch cycle's signed inputs. *)
Definition product issue:= C.fit (Fuint 130) (LoFirrtl.Sfull_mul
 (C.fit (Fsint 65) (C.fit (Fuint 65) (Store.acc 79615%num issue)))
 (C.fit (Fsint 65) (C.fit (Fuint 65) (Store.acc 79613%num issue)))).
Definition mul (x:Store.t) (older:seq Store.t):=
 if older is _::_::_::issue::_ then product issue else Store.acc 79656%num x.
Lemma four xs final x older:logged choices start xs final (x::older) ->
 Store.acc 79656%num x=mul x older.
Proof.
 destruct older as [|a [|b [|c [|issue tail]]]];try reflexivity. move=> Log.
 have [p4 [s3 [i4 [v4 [T4 [E4 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p3 [s2 [i3 [v3 [T3 [E3 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T4.
 have [p2 [s1 [i2 [v2 [T2 [E2 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T3.
 have [p1 [s0 [i1 [v1 [T1 [E1 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T2.
 have [p0 [s [i0 [v0 [T0 [E0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T1.
 have [_ [Left [Right Output]]]:=MDUMultiplierPipelineAlignment.four_edge_alignment
   choices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4.
 have Width:=DUTMULProductInputs.actual_product_width v1.
 rewrite !(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ Width) in Output.
 have Actual:=DUTMULFullProduct.actual_product v1. have [L R0]:=DUTMULProductInputs.actual_casts v1.
 rewrite E4 E0 (DUTMULFullPipelineArithmetic.actual_mul_output v4) Output Actual L R0 Left Right. reflexivity.
Qed.
Definition alu (s:Store.t) (lhs rhs:bits):=
 if (Store.acc 76115%num s)==from_nat 7 4 then C.fit (Fuint 64) (evaluate XorOp lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 6 then C.fit (Fuint 64) (evaluate OrOp lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 7 then C.fit (Fuint 64) (evaluate AndOp lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 64 then C.fit (Fuint 64) (evaluate AddOp lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 8 then C.fit (Fuint 64) (evaluate SubOp lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 1 then C.fit (Fuint 64) (ReferenceSLLActualArithmetic.calculate lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 5 then C.fit (Fuint 64) (ReferenceSRLActualArithmetic.calculate lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 13 then C.fit (Fuint 64) (ReferenceSRAActualArithmetic.calculate lhs rhs) else
 if (Store.acc 76115%num s)==from_nat 7 96 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.addB_ext lhs rhs)) else
 if (Store.acc 76115%num s)==from_nat 7 40 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (RFSub.dut_sub64_result65 lhs rhs)) else
 if (Store.acc 76115%num s)==from_nat 7 33 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SLLWArithmeticFacts.SLLWArithmeticFacts.unword lhs rhs)) else
 if (Store.acc 76115%num s)==from_nat 7 37 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SRLWArithmeticFacts.SRLWArithmeticFacts.unword lhs rhs)) else
 if (Store.acc 76115%num s)==from_nat 7 45 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SRAWArithmeticFacts.SRAWArithmeticFacts.unword lhs rhs)) else
 if (Store.acc 76115%num s)==from_nat 7 2 then C.fit (Fuint 64) (zext 63 [::(to_Z lhs <? to_Z rhs)%Z]) else
 if (Store.acc 76115%num s)==from_nat 7 3 then C.fit (Fuint 64) (zext 63 [::(to_Zpos lhs <? to_Zpos rhs)%Z]) else
 if (Store.acc 76115%num s==from_nat 7 88) && (Store.acc 80960%num s==[::true]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 3 4))) else
 if (Store.acc 76115%num s==from_nat 7 88) && (Store.acc 80960%num s==[::false]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 2 2))) else
 if (Store.acc 76115%num s==from_nat 7 90) && (Store.acc 80960%num s==[::true]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 3 4))) else
 if (Store.acc 76115%num s==from_nat 7 90) && (Store.acc 80960%num s==[::false]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 2 2))) else
 C.fit (Fuint 64) (Store.acc 8860%num s).
Definition mdu (s:Store.t) (mult:bits):=
 if (Store.acc 76045%num s)==from_nat 7 0 then C.fit (Fuint 64) (low 64 mult) else
 if (Store.acc 76045%num s)==from_nat 7 1 then C.fit (Fuint 64) (NBitsDef.extract 127 64 mult) else
 if (Store.acc 76045%num s)==from_nat 7 2 then C.fit (Fuint 64) (NBitsDef.extract 127 64 mult) else
 if (Store.acc 76045%num s)==from_nat 7 3 then C.fit (Fuint 64) (NBitsDef.extract 127 64 mult) else
 if (Store.acc 76045%num s)==from_nat 7 4 then C.fit (Fuint 64) (low 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 5 then C.fit (Fuint 64) (low 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 6 then C.fit (Fuint 64) (NBitsDef.extract 127 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 7 then C.fit (Fuint 64) (NBitsDef.extract 127 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 8 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate mult) else
 if (Store.acc 76045%num s)==from_nat 7 12 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 13 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 14 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 15 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 C.fit (Fuint 64) (Store.acc 8858%num s).
Definition execute x older:=
 match RFJointUnitRange.lane_of (C.fit (Fuint 3) (Store.acc 8367%num x)) with
 | AluLane=>alu x (operand false older) (operand true older)
 | MduLane=>mdu x (mul x older)
 | l=>performance l x
 end.
Lemma issued_result xs final x older:logged choices start xs final (x::older) ->
 is_zero (Store.acc 8363%num x)=false ->computed x=execute x older.
Proof.
 move=> Log On. have [p [prev [j [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite Eq in On. have [owner Pick]:=RFJointEnableOrigin.issue _ _ _ _ Init _ _ _ _ _ v Tail On.
 rewrite -(project older) in Pick.
 case Sel:(issued older)=>[[issue tail]|] in Pick;last discriminate Pick.
 have Bus:=buses _ _ _ _ _ _ Log Sel.
 unfold computed,execute.
 case:(RFJointUnitRange.lane_of _);try reflexivity.
 - rewrite -(Bus false false) -(Bus false true). reflexivity.
 - rewrite -(four _ _ _ _ Log). reflexivity.
Qed.
Definition winner e w tail:=
 if wrote (index e) w then
   if tail is x::older then execute x older else zeros 64
 else RFJointSourceValues.d_hold e w tail.
Lemma actual xs final e u w tail:logged choices start xs final (u::w::tail) ->
 RFJointSourceValues.d_winner e w tail=winner e w tail.
Proof.
 move=> Log.
 have Rule:RFJointActive.current
   (fun e u w tail=>RFJointSourceValues.d_winner e w tail=winner e w tail) e u (w::tail).
 { destruct tail as [|x older];first exact Logic.I. move=> Live Fire Owner EX.
   right. rewrite /RFJointSourceValues.d_winner /winner.
   case Write:(wrote (index e) w);last reflexivity.
   have [p2 [s1 [i2 [v2 [T2 [E2 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [p1 [s0 [i1 [v1 [T1 [E1 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T2.
   have [p0 [s [i0 [v0 [T0 [E0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T1.
   unfold RFJointActive.valid in Live. rewrite E2 in Live.
   have [_ W0]:=RFJointWriteAtEX.actual v0 v1 v2 (index e) Live.
   rewrite E1 W0 /RFJointWriteAtEX.writes (RFJointWBEnable.enabled (RFStorage.snapshot v0)) in Write.
   have On:is_zero (Store.acc 8363%num x)=false.
   { rewrite E0. case D:(is_zero (Store.acc 8363%num (lane_store v0))) in Write |- *;last reflexivity.
     discriminate Write. }
   rewrite /captured Owner. exact (issued_result _ _ _ _ T1 On). }
 have Done:=RFJointActive.step _ _ _ _ _ _ _ _ _ Init Log Rule.
 case:Done=>[[Ref Miss]|Good];last exact Good.
 rewrite /RFJointSourceValues.d_winner /winner Miss. reflexivity.
Qed.
Definition needed e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else (~RFJointSourceValues.recognized e u w tail ->
       winner e w tail=RFJointSourceValues.r_winner e u w tail).
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then needed e u w tail (remaining e past) else True
 else True.
Lemma replay e stores:forall xs final,logged choices start xs final stores ->
 (RFJointSourceValues.outcome e stores <->remaining e stores).
Proof.
 elim:stores=>[|u older IH] xs final Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointSourceValues.last_condition e u w tail (RFJointSourceValues.outcome e (w::tail)) <->
   needed e u w tail (remaining e (w::tail))).
 unfold needed,RFJointSourceValues.last_condition.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ _ Tail).
 rewrite (actual _ _ e _ _ _ Log). reflexivity.
Qed.
End Origins.
Import ReferenceTypes ReferenceLayout RFAssertions CheckerRows.CheckerRows.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 CheckerRows.CheckerRows.enabled (CheckerWiring.target (path e)) choices (phase inputs) state ->remaining e stores.
Theorem exact e choices inputs result:List.In e lanes ->generated_lo_run choices inputs=Some result ->
 (property (CheckerWiring.target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result).
Proof.
 move=> Member Run. refine (iff_trans (RFJointSourceValues.equivalent _ _ _ _ Member Run) _).
 split=> H st stores Root [start [Init Log]] On.
 - exact (proj1 (replay _ _ _ Init e _ _ _ Log) (H _ _ Root (ex_intro _ start (conj Init Log)) On)).
 exact (proj2 (replay _ _ _ Init e _ _ _ Log) (H _ _ Root (ex_intro _ start (conj Init Log)) On)).
Qed.
End RFJointIssuePayload.
Definition issue_payload_audit:=(
 @RFJointIssuePayload.kind_path,
 @RFJointIssuePayload.kind_bit,
 @RFJointIssuePayload.left_mux,
 @RFJointIssuePayload.right_mux,
 @RFJointIssuePayload.project,
 @RFJointIssuePayload.occurs,
 @RFJointIssuePayload.valid_index,
 @RFJointIssuePayload.file_ok,
 @RFJointIssuePayload.projected,
 @RFJointIssuePayload.buses,
 @RFJointIssuePayload.four,
 @RFJointIssuePayload.issued_result,
 @RFJointIssuePayload.actual,
 @RFJointIssuePayload.replay,
 @RFJointIssuePayload.exact).
Print Assumptions issue_payload_audit.
