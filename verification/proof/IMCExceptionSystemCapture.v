From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero DUTBreakCaptureValues DUTEcallCaptureValues DUTQueueFUDecoderRoute DUTQueueFunctionDecoderRoute DUTRawSourceKinds DUTRawDecodedImmediate DUTRVCImmediateInterpretation CSRRegisterSourceKindWord DecoderMaskProjection CSRExceptionCaptureFields.
From NutProof Require IMCExceptionSystemClass IMCExceptionFaultOwnerValid.
Module IMCExceptionSystemCapture.
Import IMCExceptionSystemClass.IMCExceptionSystemClass.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions : seq nat := [::10951;10952;10953;10954;10956;10957;11756].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_10951;
 lo_module_0_stmt_10952;
 lo_module_0_stmt_10953;
 lo_module_0_stmt_10954;
 lo_module_0_stmt_10956;
 lo_module_0_stmt_10957;
 lo_module_0_stmt_11756].
Definition fields : seq (VarOrder.T*nat) := [::(48372%num,1);(48497%num,1);(48463%num,3)].
Lemma types : all (fun f => TE.vtyp f.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) == Fuint f.2) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma frames : all (fun f => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filtered:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st:List.In st statements->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in Member. apply(selected_nth_member (@Sskip VarOrder.T)lo_module_0_stmts positions);last exact Member.
   move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filtered Member).
Qed.

Local Opaque LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states} (view:edge_view choices phase previous inputs states) id w :
 (id,w) \in fields -> TE.vtyp id (view_types view) = Fuint w.
Proof.
 move=> In. apply (lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   exact (eqP ((elimT allP types) (id,w) In)).
 - exact ((elimT allP frames) (id,w) In).
Qed.
Lemma statement n : n < size statements ->
 List.In (nth (@Sskip VarOrder.T) statements n) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intro Bound. apply pending. exact (nth_list_member _ _ _ _ Bound). Qed.

(* Only the compressed lookup selector is specialized. No bits above
   the compressed halfword participate in this certificate. *)
Lemma lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc 3388%num store)= 15 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=from_N 64 1.
Proof.
 move=> Tag Short.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900.
 rewrite Short.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50010,
 DUTImmediateLookup.DUTImmediateLookup.value_50013,
 DUTImmediateLookup.DUTImmediateLookup.value_50014,
 DUTImmediateLookup.DUTImmediateLookup.value_50046,
 DUTImmediateLookup.DUTImmediateLookup.guard_50046,
 DUTImmediateLookup.DUTImmediateLookup.value_50015,
 DUTImmediateLookup.DUTImmediateLookup.value_50016,
 DUTImmediateLookup.DUTImmediateLookup.value_50048,
 DUTImmediateLookup.DUTImmediateLookup.guard_50048,
 DUTImmediateLookup.DUTImmediateLookup.value_50017,
 DUTImmediateLookup.DUTImmediateLookup.value_50018,
 DUTImmediateLookup.DUTImmediateLookup.value_50050,
 DUTImmediateLookup.DUTImmediateLookup.guard_50050,
 DUTImmediateLookup.DUTImmediateLookup.value_50019,
 DUTImmediateLookup.DUTImmediateLookup.value_50020,
 DUTImmediateLookup.DUTImmediateLookup.value_50052,
 DUTImmediateLookup.DUTImmediateLookup.guard_50052,
 DUTImmediateLookup.DUTImmediateLookup.value_50021,
 DUTImmediateLookup.DUTImmediateLookup.value_50022,
 DUTImmediateLookup.DUTImmediateLookup.value_50054,
 DUTImmediateLookup.DUTImmediateLookup.guard_50054,
 DUTImmediateLookup.DUTImmediateLookup.value_50023,
 DUTImmediateLookup.DUTImmediateLookup.value_50024,
 DUTImmediateLookup.DUTImmediateLookup.value_50056,
 DUTImmediateLookup.DUTImmediateLookup.guard_50056,
 DUTImmediateLookup.DUTImmediateLookup.value_50025,
 DUTImmediateLookup.DUTImmediateLookup.value_50026,
 DUTImmediateLookup.DUTImmediateLookup.value_50058,
 DUTImmediateLookup.DUTImmediateLookup.guard_50058,
 DUTImmediateLookup.DUTImmediateLookup.value_50027,
 DUTImmediateLookup.DUTImmediateLookup.value_50028,
 DUTImmediateLookup.DUTImmediateLookup.value_50060,
 DUTImmediateLookup.DUTImmediateLookup.guard_50060,
 DUTImmediateLookup.DUTImmediateLookup.value_50029,
 DUTImmediateLookup.DUTImmediateLookup.value_50030,
 DUTImmediateLookup.DUTImmediateLookup.value_50062,
 DUTImmediateLookup.DUTImmediateLookup.guard_50062,
 DUTImmediateLookup.DUTImmediateLookup.value_50031,
 DUTImmediateLookup.DUTImmediateLookup.value_50032,
 DUTImmediateLookup.DUTImmediateLookup.value_50064,
 DUTImmediateLookup.DUTImmediateLookup.guard_50064,
 DUTImmediateLookup.DUTImmediateLookup.value_50033,
 DUTImmediateLookup.DUTImmediateLookup.value_50034,
 DUTImmediateLookup.DUTImmediateLookup.value_50066,
 DUTImmediateLookup.DUTImmediateLookup.guard_50066,
 DUTImmediateLookup.DUTImmediateLookup.value_50035,
 DUTImmediateLookup.DUTImmediateLookup.value_50036,
 DUTImmediateLookup.DUTImmediateLookup.value_50068,
 DUTImmediateLookup.DUTImmediateLookup.guard_50068,
 DUTImmediateLookup.DUTImmediateLookup.value_50037,
 DUTImmediateLookup.DUTImmediateLookup.value_50038,
 DUTImmediateLookup.DUTImmediateLookup.value_50070,
 DUTImmediateLookup.DUTImmediateLookup.guard_50070,
 DUTImmediateLookup.DUTImmediateLookup.value_50039,
 DUTImmediateLookup.DUTImmediateLookup.value_50040,
 DUTImmediateLookup.DUTImmediateLookup.value_50072,
 DUTImmediateLookup.DUTImmediateLookup.guard_50072,
 DUTImmediateLookup.DUTImmediateLookup.value_50041,
 DUTImmediateLookup.DUTImmediateLookup.value_50042,
 DUTImmediateLookup.DUTImmediateLookup.value_50074,
 DUTImmediateLookup.DUTImmediateLookup.guard_50074,
 DUTImmediateLookup.DUTImmediateLookup.value_50043,
 DUTImmediateLookup.DUTImmediateLookup.value_50044,
 DUTImmediateLookup.DUTImmediateLookup.value_50076,
 DUTImmediateLookup.DUTImmediateLookup.guard_50076,
 DUTImmediateLookup.DUTImmediateLookup.value_50045,
 DUTImmediateLookup.DUTImmediateLookup.value_50077,
 DUTImmediateLookup.DUTImmediateLookup.guard_50077.
 by rewrite Tag.
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).
Local Notation insn := (Store.acc 3388%num wires).
Definition frontend_clear :=
 Store.acc 49964%num wires=[::false] /\ Store.acc 48372%num wires=[::false] /\
 Store.acc 48497%num wires=[::false].
Theorem input_clear : frontend_clear -> Store.acc 49924%num wires=[::false] ->
 forall field, field<16 ->
 Store.acc (CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field field) wires=[::false].
Proof.
 move=> [_ [PF Access]] Illegal field Bound.
 rewrite (CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs view field Bound)
   /CSRExceptionCaptureFields.CSRExceptionCaptureFields.remaining PF Access Illegal.
 destruct (field== 3), (field== 13), (field== 14);reflexivity.
Qed.
Lemma gates : frontend_clear ->
 Store.acc 50659%num wires=[::false] /\ Store.acc 50656%num wires=[::false].
Proof.
 move=> [I [P A]].
 have U : TE.vtyp 50661%num te=Fuint 1 := proj1 (view_nodes view 50661%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (49966%num))) (statement 0 Logic.eq_refl)).
 have T := proj1 (view_nodes view 49964%num (@Eref VarOrder.T (50661%num)) (statement 1 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T. rewrite U in T.
 have TP := field_type view 48372%num 1 Logic.eq_refl.
 have TA := field_type view 48497%num 1 Logic.eq_refl.
 have [T50660 E50660] := IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.binary
   view false 50660%num 49964%num 48372%num false false (statement 2 Logic.eq_refl) T TP I P.
 have [T50659 E50659] := IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.binary
   view false 50659%num 50660%num 48497%num false false (statement 3 Logic.eq_refl) T50660 TA E50660 A.
 have [T50657 E50657] := IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.binary
   view false 50657%num 49964%num 48372%num false false (statement 4 Logic.eq_refl) T TP I P.
 have [T50656 E50656] := IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.binary
   view false 50656%num 50657%num 48497%num false false (statement 5 Logic.eq_refl) T50657 TA E50657 A.
 exact (conj E50659 E50656).
Qed.
Lemma unit_capture unit : frontend_clear ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 wires=from_nat 3 unit ->
 Store.acc 3347%num wires=from_nat 3 unit.
Proof.
 move=> Clear Fu. have [_ Gate] := gates Clear.
 have [_ [_ Low]] := DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 Gate in Low.
 change (low 3 (Store.acc 49909%num wires)=DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 wires) in Low.
 have Q := DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false.
 change (Store.acc 3347%num wires=LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc 48463%num wires)) in Q.
 rewrite Q (lane_reference_connection view 48463%num 49909%num 3 (statement 6 Logic.eq_refl) (field_type view 48463%num 3 Logic.eq_refl)) !fit_uint_low Low Fu.
 by rewrite -{1}(size_from_nat 3 unit) low_size.
Qed.
Theorem hint_capture r : r \in hint_rows -> RVCInstructionPatterns.RVCInstructionPatterns.class_guard r insn -> frontend_clear ->
 Store.acc 49924%num wires=[::false] /\ Store.acc 3347%num wires=from_nat 3 0.
Proof.
 move=> Row Guard Clear. have [G _] := gates Clear.
 have [Legal FU] := hint_decode view r Row Guard ltac:(by rewrite G).
 exact (conj Legal (unit_capture 0 Clear FU)).
Qed.
Definition system_payload (b:bool) :=
 Store.acc 49924%num wires=[::false] /\ Store.acc 3347%num wires=from_nat 3 3 /\
 Store.acc 3346%num wires=zeros 7 /\ Store.acc 3348%num wires=[::true] /\
 Store.acc 3333%num wires=(if b then from_N 64 1 else from_N 64 0).
Theorem ordinary_capture b :
 low 32 insn=system_instruction b -> frontend_clear -> system_payload b.
Proof.
 move=> Word Clear. have [Gate _] := gates Clear.
 have Sel := ordinary b insn Word.
 have [Fn FU] := actual_decode view _ Sel.
 have NZ : tag (system_index b)!= 0 by destruct b.
 split; first exact (clear_illegal view _ Sel NZ ltac:(by rewrite Gate)).
 split.
 { apply (unit_capture 3 Clear). destruct b;exact FU. }
 have [I [P A]] := Clear.
 destruct b.
 - have [F [K Imm]] := DUTBreakCaptureValues.DUTBreakCaptureValues.actual_capture0 view Word.
   rewrite I P A in Imm. exact (conj F (conj K Imm)).
 - have [F [K Imm]] := DUTEcallCaptureValues.DUTEcallCaptureValues.actual_capture0 view Word.
   rewrite I P A in Imm. exact (conj F (conj K Imm)).
Qed.
Theorem compressed_capture :
 low 16 insn=from_N 16 36866 -> frontend_clear -> system_payload true.
Proof.
 move=> Word Clear. have [Gate _] := gates Clear.
 have Sel := compressed_break insn Word.
 have [Fn FU] := actual_decode view _ Sel.
 split; first exact (clear_illegal view 92 Sel Logic.eq_refl ltac:(by rewrite Gate)).
 split; first exact (unit_capture 3 Clear FU).
 have [TF [SF VF]] := DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [TU [SU VU]] := DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite -SF low_size Fn in VF. rewrite -SU low_size FU in VU.
 have Out := DUTBreakCaptureValues.DUTBreakCaptureValues.complete0 view (conj TF VF) (conj TU VU).
 have Queue := DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function view false.
 change (Store.acc 3346%num wires=LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 48462%num wires)) in Queue.
 split; first by rewrite Queue Out.
 have [_ Kind] := DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2,DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag,
   DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Kind.
 change (Store.acc 3348%num wires=[::SourceKindTableSemantics.SourceKindTableSemantics.immediate_source
   (if is_zero (Store.acc 50659%num wires) then DUTClassBitPatternTags.DUTClassBitPatternTags.decode false insn else 0)]) in Kind.
 rewrite Gate (class_selection 92 insn Sel) in Kind.
 split; first exact Kind.
 have G := compressed_guard insn Word.
 have Tag := DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate 28 _ Logic.eq_refl G.
 have D := DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation insn. rewrite Tag in D.
 rewrite (DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 apply lookup;first exact D.
 unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed,DUTRawRegisterSource.DUTRawRegisterSource.instruction_word.
 rewrite CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2.
 have Bottom := f_equal (low 2) Word.
 rewrite (low_low _ (Logic.eq_refl true:2<=16)) in Bottom.
 by rewrite Bottom.
Qed.
End Actual.
Print Assumptions input_clear.
Print Assumptions hint_capture.
Print Assumptions ordinary_capture.
Print Assumptions compressed_capture.
End IMCExceptionSystemCapture.
