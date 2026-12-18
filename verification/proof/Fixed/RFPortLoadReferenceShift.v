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
From NutFixed Require Import CheckerSnapshot.
Module RefLoadShiftBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_38555;lo_module_0_stmt_38545;lo_module_0_stmt_38546;lo_module_0_stmt_38547;lo_module_0_stmt_38548;lo_module_0_stmt_38549;lo_module_0_stmt_38550;lo_module_0_stmt_38551;lo_module_0_stmt_38552;lo_module_0_stmt_38553;lo_module_0_stmt_38554;lo_module_0_stmt_38556;lo_module_0_stmt_38557;lo_module_0_stmt_39042;lo_module_0_stmt_39043;lo_module_0_stmt_39044;lo_module_0_stmt_39045;lo_module_0_stmt_39046;lo_module_0_stmt_39047;lo_module_0_stmt_39048;lo_module_0_stmt_39049;lo_module_0_stmt_39050;lo_module_0_stmt_39051;lo_module_0_stmt_39052;lo_module_0_stmt_39053;lo_module_0_stmt_39535;lo_module_0_stmt_39536;lo_module_0_stmt_39537;lo_module_0_stmt_39538;lo_module_0_stmt_39539;lo_module_0_stmt_39540;lo_module_0_stmt_39541;lo_module_0_stmt_39542;lo_module_0_stmt_39543;lo_module_0_stmt_39544;lo_module_0_stmt_39545;lo_module_0_stmt_39546;lo_module_0_stmt_40028;lo_module_0_stmt_40029;lo_module_0_stmt_40030;lo_module_0_stmt_40031;lo_module_0_stmt_40032;lo_module_0_stmt_40033;lo_module_0_stmt_40034;lo_module_0_stmt_40035;lo_module_0_stmt_40036;lo_module_0_stmt_40037;lo_module_0_stmt_40038;lo_module_0_stmt_40039;lo_module_0_stmt_40518;lo_module_0_stmt_40519;lo_module_0_stmt_40520;lo_module_0_stmt_40521;lo_module_0_stmt_40522;lo_module_0_stmt_40523;lo_module_0_stmt_40524;lo_module_0_stmt_40525;lo_module_0_stmt_40526;lo_module_0_stmt_40527;lo_module_0_stmt_40528;lo_module_0_stmt_40529;lo_module_0_stmt_44230;lo_module_0_stmt_44231;lo_module_0_stmt_44232;lo_module_0_stmt_44233;lo_module_0_stmt_44234;lo_module_0_stmt_44235;lo_module_0_stmt_44236;lo_module_0_stmt_44237;lo_module_0_stmt_44238;lo_module_0_stmt_44239;lo_module_0_stmt_44240;lo_module_0_stmt_44241].
Definition positions : seq nat := [::38555;38545;38546;38547;38548;38549;38550;38551;38552;38553;38554;38556;38557;39042;39043;39044;39045;39046;39047;39048;39049;39050;39051;39052;39053;39535;39536;39537;39538;39539;39540;39541;39542;39543;39544;39545;39546;40028;40029;40030;40031;40032;40033;40034;40035;40036;40037;40038;40039;40518;40519;40520;40521;40522;40523;40524;40525;40526;40527;40528;40529;44230;44231;44232;44233;44234;44235;44236;44237;44238;44239;44240;44241].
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
End RefLoadShiftBindings.
Module RefLoadShiftTypes.
Definition fields:seq(VarOrder.T*fgtyp):=[::(11609%num,Fuint 64)].
Definition table:=propagate_node_types RefLoadShiftBindings.statements(frontier_type_table fields).
Lemma input_checked : check_wire CheckerSnapshot.CheckerSnapshot.table CheckerSnapshot.CheckerSnapshot.base 11609%num 64=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets64:seq VarOrder.T := [::53066%num;64661%num;64274%num;63871%num;63468%num;63068%num;59656%num;64665%num;64278%num;63875%num;63472%num;63072%num;59660%num;64664%num;64277%num;63874%num;63471%num;63071%num;59659%num].
Lemma checked64 : check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp RefLoadShiftBindings.statements.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontiers : frontier_type_facts (ActualFlatEdgeView.view_types view) fields.
Proof. constructor;last constructor. exact(CheckerRows.CheckerRows.wire (RFStorage.snapshot view) _ _ input_checked). Qed.
Lemma equations : List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) RefLoadShiftBindings.statements.
Proof.
 apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ RefLoadShiftBindings.source_nodes Member.
 have Pending:=RefLoadShiftBindings.pending st Member.
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma actual targets width : check_type_targets targets (Fuint width) table=true ->
 forall id, List.In id targets -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=>Check id Member. unfold table in Check.
 exact (checked_type_targets_sound fields RefLoadShiftBindings.statements targets (Fuint width) (ActualFlatEdgeView.view_types view) frontiers equations Check id Member).
Qed.
Lemma node64 id : List.In id targets64 -> TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(actual _ _ checked64 id). Qed.
End Actual.
End RefLoadShiftTypes.
Module RefLoadShiftMath.
Definition read_shift address value:=shrB(to_nat(cat(zeros 3)(low 3 address)))value.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_raw : TE.vtyp 53066%num(ActualFlatEdgeView.view_types view)=Fuint 64 /\ size(Store.acc 53066%num(ActualRegisterLane.lane_store view))=64.
Proof.
 have T:=RefLoadShiftTypes.node64 view 53066%num ltac:(cbn[RefLoadShiftTypes.targets64 List.In];tauto).
 have N:=ActualFlatEdgeView.view_nodes view 53066%num (@Eref VarOrder.T 11609%num) ltac:(apply RefLoadShiftBindings.pending;cbn[RefLoadShiftBindings.statements List.In];left;reflexivity).
 split;first exact T. exact(typed_node_value_width choices phase [::] _ _ _ _ 64 N T).
Qed.
End Actual.
End RefLoadShiftMath.
Module RefLoadShift.
Definition masked(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64661%num
|DUTLoadFormatGuards.SignedHalf=>64274%num
|DUTLoadFormatGuards.SignedWord=>63871%num
|DUTLoadFormatGuards.UnsignedByte=>63468%num
|DUTLoadFormatGuards.UnsignedHalf=>63068%num
|DUTLoadFormatGuards.UnsignedWord=>59656%num end.
Definition shifted(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64665%num
|DUTLoadFormatGuards.SignedHalf=>64278%num
|DUTLoadFormatGuards.SignedWord=>63875%num
|DUTLoadFormatGuards.UnsignedByte=>63472%num
|DUTLoadFormatGuards.UnsignedHalf=>63072%num
|DUTLoadFormatGuards.UnsignedWord=>59660%num end.
Definition maskid(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64664%num
|DUTLoadFormatGuards.SignedHalf=>64277%num
|DUTLoadFormatGuards.SignedWord=>63874%num
|DUTLoadFormatGuards.UnsignedByte=>63471%num
|DUTLoadFormatGuards.UnsignedHalf=>63071%num
|DUTLoadFormatGuards.UnsignedWord=>59659%num end.
Definition amount(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64666%num
|DUTLoadFormatGuards.SignedHalf=>64279%num
|DUTLoadFormatGuards.SignedWord=>63876%num
|DUTLoadFormatGuards.UnsignedByte=>63473%num
|DUTLoadFormatGuards.UnsignedHalf=>63073%num
|DUTLoadFormatGuards.UnsignedWord=>59661%num end.
Definition offset(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64674%num
|DUTLoadFormatGuards.SignedHalf=>64287%num
|DUTLoadFormatGuards.SignedWord=>63884%num
|DUTLoadFormatGuards.UnsignedByte=>63481%num
|DUTLoadFormatGuards.UnsignedHalf=>63081%num
|DUTLoadFormatGuards.UnsignedWord=>59669%num end.
Definition address(k:DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|DUTLoadFormatGuards.SignedByte=>64675%num
|DUTLoadFormatGuards.SignedHalf=>64288%num
|DUTLoadFormatGuards.SignedWord=>63885%num
|DUTLoadFormatGuards.UnsignedByte=>63482%num
|DUTLoadFormatGuards.UnsignedHalf=>63082%num
|DUTLoadFormatGuards.UnsignedWord=>59670%num end.
Definition width(k:DUTLoadFormatGuards.kind):nat:=match k with DUTLoadFormatGuards.SignedByte|DUTLoadFormatGuards.UnsignedByte=>8|DUTLoadFormatGuards.SignedHalf|DUTLoadFormatGuards.UnsignedHalf=>16|_=>32 end.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member k:=destruct k;cbn[masked shifted maskid amount offset address RefLoadShiftBindings.statements List.In];tauto.
Ltac typ64 k:=destruct k;apply RefLoadShiftTypes.node64;cbn[masked shifted maskid amount offset address RefLoadShiftTypes.targets64 List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)RefLoadShiftBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _ (RefLoadShiftBindings.pending _ Member)). Qed.
Lemma actual_amount k:
 TE.vtyp(amount k)(ActualFlatEdgeView.view_types view)=Fuint 6 /\
 Store.acc(amount k)store=cat(zeros 3)(low 3(Store.acc(address k)store)).
Proof.
 have NI:=equation(offset k)(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T(address k)))ltac:(member k).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
 change(TE.vtyp(offset k)(ActualFlatEdgeView.view_types view)=Fuint 3)in IT.
 change(Store.acc(offset k)store=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(extract 2 0(Store.acc(address k)store)))in IV.
 have Extract word:extract 2 0 word=low 3 word by symmetry;exact(@low_as_extract 3 word erefl).
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 have Width:size(Store.acc(offset k)store)= 3 by rewrite IV size_low.
 have NS:=equation(amount k)(@Eprim_unop VarOrder.T(Ushl 3)(@Eref VarOrder.T(offset k)))ltac:(member k).
 have[ST SV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NS erefl.
 cbn[LoFirrtl.type_of_fexpr]in ST,SV. rewrite IT in ST,SV.
 change(Store.acc(amount k)store=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc(offset k)store)))in SV.
 have W:size(cat(zeros 3)(Store.acc(offset k)store))= 6 by rewrite size_cat size_zeros Width.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ W)IV in SV.
 exact(conj ST SV).
Qed.
Lemma actual_shift k:
 Store.acc(shifted k)store=RefLoadShiftMath.read_shift(Store.acc(address k)store)(Store.acc 53066%num store).
Proof.
 have[RT RW]:=RefLoadShiftMath.actual_raw view.
 have[AT Amount]:=actual_amount k.
 have NS:=equation(shifted k)(@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 53066%num)(@Eref VarOrder.T(amount k)))ltac:(member k).
 have[_ SV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NS erefl.
 rewrite value_binary in SV. cbn[LoFirrtl.type_of_fexpr]in SV.
 rewrite RT AT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in SV. cbn[LoFirrtl.ebinop_op]in SV.
 have W:size(shrB(to_nat(Store.acc(amount k)store))(Store.acc 53066%num store))= 64 by rewrite size_shrB RW.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Amount in SV.
Qed.
Lemma actual_masked k:
 Store.acc(masked k)store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(andB(RefLoadShiftMath.read_shift(Store.acc(address k)store)(Store.acc 53066%num store))(Store.acc(maskid k)store)).
Proof.
 have Left:TE.vtyp(shifted k)(ActualFlatEdgeView.view_types view)=Fuint 64 by typ64 k.
 have Right:TE.vtyp(maskid k)(ActualFlatEdgeView.view_types view)=Fuint 64 by typ64 k.
 have NN:=equation(masked k)(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(shifted k))(@Eref VarOrder.T(maskid k)))ltac:(member k).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN erefl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.ebinop_op]in Value.
 by rewrite ?maxnn ?subnn ?zext0(actual_shift k)in Value.
Qed.
End Actual.
Print Assumptions actual_amount.
Print Assumptions actual_shift.
Print Assumptions actual_masked.
End RefLoadShift.
