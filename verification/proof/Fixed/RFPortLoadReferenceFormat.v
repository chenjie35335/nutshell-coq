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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadFormats RFPortLoadSelect.
Module ReferenceNarrowLoadDataBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_38561;lo_module_0_stmt_38562;lo_module_0_stmt_38563;lo_module_0_stmt_38564;lo_module_0_stmt_38565;lo_module_0_stmt_38567;lo_module_0_stmt_39057;lo_module_0_stmt_39058;lo_module_0_stmt_39059;lo_module_0_stmt_39060;lo_module_0_stmt_39061;lo_module_0_stmt_39063;lo_module_0_stmt_39550;lo_module_0_stmt_39551;lo_module_0_stmt_39552;lo_module_0_stmt_39553;lo_module_0_stmt_39554;lo_module_0_stmt_39556;lo_module_0_stmt_40043;lo_module_0_stmt_40044;lo_module_0_stmt_40046;lo_module_0_stmt_40533;lo_module_0_stmt_40534;lo_module_0_stmt_40536;lo_module_0_stmt_44245;lo_module_0_stmt_44246;lo_module_0_stmt_44248].
Definition positions : seq nat := [::38561;38562;38563;38564;38565;38567;39057;39058;39059;39060;39061;39063;39550;39551;39552;39553;39554;39556;40043;40044;40046;40533;40534;40536;44245;44246;44248].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceNarrowLoadDataBindings.
Module ReferenceNarrowLoadDataTypes.
Definition table := propagate_node_types ReferenceNarrowLoadDataBindings.statements (frontier_type_table [::]).
Definition targets8:seq VarOrder.T := [::64657%num;63467%num].
Lemma checked8 : check_type_targets targets8 (Fuint 8) table=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets16:seq VarOrder.T := [::64270%num;63067%num].
Lemma checked16 : check_type_targets targets16 (Fuint 16) table=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets32:seq VarOrder.T := [::63867%num;59655%num].
Lemma checked32 : check_type_targets targets32 (Fuint 32) table=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets64:seq VarOrder.T := [::64655%num;64268%num;63865%num;63465%num;63065%num;59653%num].
Lemma checked64 : check_type_targets targets64 (Fuint 64) table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ReferenceNarrowLoadDataBindings.statements.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations : List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) ReferenceNarrowLoadDataBindings.statements.
Proof.
 apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceNarrowLoadDataBindings.source_nodes Member.
 have Pending:=ReferenceNarrowLoadDataBindings.pending st Member.
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma actual targets width : check_type_targets targets (Fuint width) table=true ->
 forall id, List.In id targets -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=>Check id Member. unfold table in Check.
 exact (checked_type_targets_sound [::] ReferenceNarrowLoadDataBindings.statements targets (Fuint width) (ActualFlatEdgeView.view_types view) ltac:(constructor) equations Check id Member).
Qed.
Lemma node8 id : List.In id targets8 -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 8.
Proof. exact (actual _ _ checked8 id). Qed.
Lemma node16 id : List.In id targets16 -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 16.
Proof. exact (actual _ _ checked16 id). Qed.
Lemma node32 id : List.In id targets32 -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 32.
Proof. exact (actual _ _ checked32 id). Qed.
Lemma node64 id : List.In id targets64 -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact (actual _ _ checked64 id). Qed.
End Actual.
End ReferenceNarrowLoadDataTypes.
Module ReferenceNarrowLoadDataShape.
Definition leaf(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64656%num
|DUTLoadFormatGuards.SignedHalf=>64269%num
|DUTLoadFormatGuards.SignedWord=>63866%num
|DUTLoadFormatGuards.UnsignedByte=>63466%num
|DUTLoadFormatGuards.UnsignedHalf=>63066%num
|DUTLoadFormatGuards.UnsignedWord=>59654%num end.
Definition catid(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64655%num
|DUTLoadFormatGuards.SignedHalf=>64268%num
|DUTLoadFormatGuards.SignedWord=>63865%num
|DUTLoadFormatGuards.UnsignedByte=>63465%num
|DUTLoadFormatGuards.UnsignedHalf=>63065%num
|DUTLoadFormatGuards.UnsignedWord=>59653%num end.
Definition payload(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64657%num
|DUTLoadFormatGuards.SignedHalf=>64270%num
|DUTLoadFormatGuards.SignedWord=>63867%num
|DUTLoadFormatGuards.UnsignedByte=>63467%num
|DUTLoadFormatGuards.UnsignedHalf=>63067%num
|DUTLoadFormatGuards.UnsignedWord=>59655%num end.
Definition masked(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64661%num
|DUTLoadFormatGuards.SignedHalf=>64274%num
|DUTLoadFormatGuards.SignedWord=>63871%num
|DUTLoadFormatGuards.UnsignedByte=>63468%num
|DUTLoadFormatGuards.UnsignedHalf=>63068%num
|DUTLoadFormatGuards.UnsignedWord=>59656%num end.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma equation sink expr : List.In (@Snode VarOrder.T sink expr) ReferenceNarrowLoadDataBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.view_types view) store sink expr.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _ (ReferenceNarrowLoadDataBindings.pending _ Member)). Qed.
Lemma actual_extension k:
 Store.acc(leaf k)store=DUTLoadNarrowFormatSelect.calculate k(Store.acc(masked k)store).
Proof.
 destruct k.
 - have NI:=equation 64657%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (64661%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S1:=equation 64660%num (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (64657%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S2:=equation 64659%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (64660%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S3:=equation 64658%num (@Emux VarOrder.T (@Eref VarOrder.T (64659%num)) (@Econst VarOrder.T (Fuint 56) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S4:=equation 64655%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (64658%num)) (@Eref VarOrder.T (64657%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 64656%num (@Eref VarOrder.T (64655%num)) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=ReferenceNarrowLoadDataTypes.node8 view 64657%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets8 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 64657%num _ 8 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)store 64657%num 64660%num 64659%num 64658%num 64655%num 7 56 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=ReferenceNarrowLoadDataTypes.node64 view 64655%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 64657%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0(Store.acc 64661%num store)))in Extract.
   have E word:extract 7 0 word=low 8 word by symmetry;exact(@low_as_extract 8 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 64656%num store=sext 56(low 8(Store.acc 64661%num store))).
   rewrite AliasValue Value.
   have W:size(sext 56(Store.acc 64657%num store))= 64 by rewrite size_sext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 64270%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (64274%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S1:=equation 64273%num (@Eprim_unop VarOrder.T (Uextr 15 15) (@Eref VarOrder.T (64270%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S2:=equation 64272%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (64273%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S3:=equation 64271%num (@Emux VarOrder.T (@Eref VarOrder.T (64272%num)) (@Econst VarOrder.T (Fuint 48) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 48) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S4:=equation 64268%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (64271%num)) (@Eref VarOrder.T (64270%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 64269%num (@Eref VarOrder.T (64268%num)) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=ReferenceNarrowLoadDataTypes.node16 view 64270%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets16 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 64270%num _ 16 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)store 64270%num 64273%num 64272%num 64271%num 64268%num 15 48 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=ReferenceNarrowLoadDataTypes.node64 view 64268%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 64270%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 16)(extract 15 0(Store.acc 64274%num store)))in Extract.
   have E word:extract 15 0 word=low 16 word by symmetry;exact(@low_as_extract 16 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 64269%num store=sext 48(low 16(Store.acc 64274%num store))).
   rewrite AliasValue Value.
   have W:size(sext 48(Store.acc 64270%num store))= 64 by rewrite size_sext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 63867%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (63871%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S1:=equation 63870%num (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (63867%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S2:=equation 63869%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (63870%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S3:=equation 63868%num (@Emux VarOrder.T (@Eref VarOrder.T (63869%num)) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S4:=equation 63865%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (63868%num)) (@Eref VarOrder.T (63867%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 63866%num (@Eref VarOrder.T (63865%num)) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=ReferenceNarrowLoadDataTypes.node32 view 63867%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets32 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 63867%num _ 32 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)store 63867%num 63870%num 63869%num 63868%num 63865%num 31 32 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=ReferenceNarrowLoadDataTypes.node64 view 63865%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 63867%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 63871%num store)))in Extract.
   have E word:extract 31 0 word=low 32 word by symmetry;exact(@low_as_extract 32 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 63866%num store=sext 32(low 32(Store.acc 63871%num store))).
   rewrite AliasValue Value.
   have W:size(sext 32(Store.acc 63867%num store))= 64 by rewrite size_sext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 63467%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (63468%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Cat:=equation 63465%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63467%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 63466%num (@Eref VarOrder.T (63465%num)) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=ReferenceNarrowLoadDataTypes.node8 view 63467%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets8 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 63467%num _ 8 NI IT.
   have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 63465%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 56(Store.acc 63467%num store)))in Value.
   have CW:size(zext 56(Store.acc 63467%num store))= 64 by rewrite size_zext Width.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=ReferenceNarrowLoadDataTypes.node64 view 63465%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 63467%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0(Store.acc 63468%num store)))in Extract.
   have E word:extract 7 0 word=low 8 word by symmetry;exact(@low_as_extract 8 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 63466%num store=zext 56(low 8(Store.acc 63468%num store))).
   rewrite AliasValue Value.
   have W:size(zext 56(Store.acc 63467%num store))= 64 by rewrite size_zext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 63067%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (63068%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Cat:=equation 63065%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 48) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63067%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 63066%num (@Eref VarOrder.T (63065%num)) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=ReferenceNarrowLoadDataTypes.node16 view 63067%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets16 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 63067%num _ 16 NI IT.
   have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 63065%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 48(Store.acc 63067%num store)))in Value.
   have CW:size(zext 48(Store.acc 63067%num store))= 64 by rewrite size_zext Width.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=ReferenceNarrowLoadDataTypes.node64 view 63065%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 63067%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 16)(extract 15 0(Store.acc 63068%num store)))in Extract.
   have E word:extract 15 0 word=low 16 word by symmetry;exact(@low_as_extract 16 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 63066%num store=zext 48(low 16(Store.acc 63068%num store))).
   rewrite AliasValue Value.
   have W:size(zext 48(Store.acc 63067%num store))= 64 by rewrite size_zext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 59655%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (59656%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Cat:=equation 59653%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (59655%num))) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 59654%num (@Eref VarOrder.T (59653%num)) ltac:(cbn[ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=ReferenceNarrowLoadDataTypes.node32 view 59655%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets32 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 59655%num _ 32 NI IT.
   have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 59653%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(Store.acc 59655%num store)))in Value.
   have CW:size(zext 32(Store.acc 59655%num store))= 64 by rewrite size_zext Width.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=ReferenceNarrowLoadDataTypes.node64 view 59653%num ltac:(cbn[ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 59655%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 59656%num store)))in Extract.
   have E word:extract 31 0 word=low 32 word by symmetry;exact(@low_as_extract 32 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 59654%num store=zext 32(low 32(Store.acc 59656%num store))).
   rewrite AliasValue Value.
   have W:size(zext 32(Store.acc 59655%num store))= 64 by rewrite size_zext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
Qed.
End Actual.
Print Assumptions actual_extension.
End ReferenceNarrowLoadDataShape.
