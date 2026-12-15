From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoTypedNodeWidth NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadNarrowFormatSelect DUTLoadFormatGuards ReferenceLDDataShape LoadSignExtensionDirectCone DecoderMaskProjection ReferenceNarrowLoadDataBindings ReferenceNarrowLoadDataTypes.
Module ReferenceNarrowLoadDataShape.









Definition leaf(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32536%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32193%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31834%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31476%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31173%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28856%num end.
Definition catid(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32537%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32194%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31835%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31477%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31174%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28857%num end.
Definition payload(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32538%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32195%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31836%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31478%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31175%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28858%num end.
Definition masked(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32542%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32199%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31840%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31479%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31176%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28859%num end.
Definition shifted(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32544%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32201%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31842%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31481%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31178%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28861%num end.
Definition maskid(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32543%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32200%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31841%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31480%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31177%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28860%num end.
Definition amount(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32545%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32202%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31843%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31482%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31179%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28862%num end.
Definition offset(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32736%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32393%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>32034%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31674%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31370%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>29053%num end.
Definition address(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):VarOrder.T:=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>32548%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>32205%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>31846%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>31486%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>31182%num
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>28865%num end.
Definition width(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):nat:=match k with NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>8|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>16|_=>32 end.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member k:=destruct k;cbn[leaf catid payload masked shifted maskid amount offset address NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto.
Ltac typ64 k:=destruct k;apply NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node64;cbn[leaf catid payload masked shifted maskid amount offset address NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets64 List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.member_pending _ Member)). Qed.
Lemma actual_amount k:
 TE.vtyp(amount k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 /\
 Store.acc(amount k)store=cat(zeros 3)(low 3(Store.acc(address k)store)).
Proof.
 have NI:=equation(offset k)(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T(address k)))ltac:(member k).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
 change(TE.vtyp(offset k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3)in IT.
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
 Store.acc(shifted k)store=NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(address k)store)(Store.acc 24316%num store).
Proof.
 have[RT RW]:=NutProof.ReferenceLDDataShape.ReferenceLDDataShape.actual_raw view.
 have[AT Amount]:=actual_amount k.
 have NS:=equation(shifted k)(@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 24316%num)(@Eref VarOrder.T(amount k)))ltac:(member k).
 have[_ SV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NS erefl.
 rewrite value_binary in SV. cbn[LoFirrtl.type_of_fexpr]in SV.
 rewrite RT AT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in SV. cbn[LoFirrtl.ebinop_op]in SV.
 have W:size(shrB(to_nat(Store.acc(amount k)store))(Store.acc 24316%num store))= 64 by rewrite size_shrB RW.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Amount in SV.
Qed.
Lemma actual_masked k:
 Store.acc(masked k)store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(andB(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(address k)store)(Store.acc 24316%num store))(Store.acc(maskid k)store)).
Proof.
 have Left:TE.vtyp(shifted k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ64 k.
 have Right:TE.vtyp(maskid k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ64 k.
 have NN:=equation(masked k)(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(shifted k))(@Eref VarOrder.T(maskid k)))ltac:(member k).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN erefl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.ebinop_op]in Value.
 by rewrite ?maxnn ?subnn ?zext0(actual_shift k)in Value.
Qed.
Lemma actual_extension k:
 Store.acc(leaf k)store=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate k(Store.acc(masked k)store).
Proof.
 destruct k.
 - have NI:=equation 32538%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (32542%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S1:=equation 32541%num (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (32538%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S2:=equation 32540%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (32541%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S3:=equation 32539%num (@Emux VarOrder.T (@Eref VarOrder.T (32540%num)) (@Econst VarOrder.T (Fuint 56) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S4:=equation 32537%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (32539%num)) (@Eref VarOrder.T (32538%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 32536%num (@Eref VarOrder.T (32537%num)) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node8 view 32538%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets8 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32538%num _ 8 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32538%num 32541%num 32540%num 32539%num 32537%num 7 56 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node64 view 32537%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 32538%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0(Store.acc 32542%num store)))in Extract.
   have E word:extract 7 0 word=low 8 word by symmetry;exact(@low_as_extract 8 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 32536%num store=sext 56(low 8(Store.acc 32542%num store))).
   rewrite AliasValue Value.
   have W:size(sext 56(Store.acc 32538%num store))= 64 by rewrite size_sext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 32195%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (32199%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S1:=equation 32198%num (@Eprim_unop VarOrder.T (Uextr 15 15) (@Eref VarOrder.T (32195%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S2:=equation 32197%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (32198%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S3:=equation 32196%num (@Emux VarOrder.T (@Eref VarOrder.T (32197%num)) (@Econst VarOrder.T (Fuint 48) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 48) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S4:=equation 32194%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (32196%num)) (@Eref VarOrder.T (32195%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 32193%num (@Eref VarOrder.T (32194%num)) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node16 view 32195%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets16 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32195%num _ 16 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 32195%num 32198%num 32197%num 32196%num 32194%num 15 48 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node64 view 32194%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 32195%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 16)(extract 15 0(Store.acc 32199%num store)))in Extract.
   have E word:extract 15 0 word=low 16 word by symmetry;exact(@low_as_extract 16 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 32193%num store=sext 48(low 16(Store.acc 32199%num store))).
   rewrite AliasValue Value.
   have W:size(sext 48(Store.acc 32195%num store))= 64 by rewrite size_sext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 31836%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (31840%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S1:=equation 31839%num (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (31836%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S2:=equation 31838%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (31839%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S3:=equation 31837%num (@Emux VarOrder.T (@Eref VarOrder.T (31838%num)) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have S4:=equation 31835%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (31837%num)) (@Eref VarOrder.T (31836%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 31834%num (@Eref VarOrder.T (31835%num)) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node32 view 31836%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets32 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31836%num _ 32 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31836%num 31839%num 31838%num 31837%num 31835%num 31 32 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node64 view 31835%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 31836%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 31840%num store)))in Extract.
   have E word:extract 31 0 word=low 32 word by symmetry;exact(@low_as_extract 32 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 31834%num store=sext 32(low 32(Store.acc 31840%num store))).
   rewrite AliasValue Value.
   have W:size(sext 32(Store.acc 31836%num store))= 64 by rewrite size_sext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 31478%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (31479%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Cat:=equation 31477%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31478%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 31476%num (@Eref VarOrder.T (31477%num)) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node8 view 31478%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets8 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31478%num _ 8 NI IT.
   have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 31477%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 56(Store.acc 31478%num store)))in Value.
   have CW:size(zext 56(Store.acc 31478%num store))= 64 by rewrite size_zext Width.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node64 view 31477%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 31478%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0(Store.acc 31479%num store)))in Extract.
   have E word:extract 7 0 word=low 8 word by symmetry;exact(@low_as_extract 8 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 31476%num store=zext 56(low 8(Store.acc 31479%num store))).
   rewrite AliasValue Value.
   have W:size(zext 56(Store.acc 31478%num store))= 64 by rewrite size_zext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 31175%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (31176%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Cat:=equation 31174%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 48) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31175%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 31173%num (@Eref VarOrder.T (31174%num)) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node16 view 31175%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets16 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 31175%num _ 16 NI IT.
   have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 31174%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 48(Store.acc 31175%num store)))in Value.
   have CW:size(zext 48(Store.acc 31175%num store))= 64 by rewrite size_zext Width.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node64 view 31174%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 31175%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 16)(extract 15 0(Store.acc 31176%num store)))in Extract.
   have E word:extract 15 0 word=low 16 word by symmetry;exact(@low_as_extract 16 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 31173%num store=zext 48(low 16(Store.acc 31176%num store))).
   rewrite AliasValue Value.
   have W:size(zext 48(Store.acc 31175%num store))= 64 by rewrite size_zext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
 - have NI:=equation 28858%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (28859%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Cat:=equation 28857%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (28858%num))) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have Alias:=equation 28856%num (@Eref VarOrder.T (28857%num)) ltac:(cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements List.In];tauto).
   have IT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node32 view 28858%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets32 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 28858%num _ 32 NI IT.
   have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 28857%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(Store.acc 28858%num store)))in Value.
   have CW:size(zext 32(Store.acc 28858%num store))= 64 by rewrite size_zext Width.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.node64 view 28857%num ltac:(cbn[NutProof.ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in AliasValue.
   have[_ Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 28858%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 28859%num store)))in Extract.
   have E word:extract 31 0 word=low 32 word by symmetry;exact(@low_as_extract 32 word erefl).
   rewrite E NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 28856%num store=zext 32(low 32(Store.acc 28859%num store))).
   rewrite AliasValue Value.
   have W:size(zext 32(Store.acc 28858%num store))= 64 by rewrite size_zext Width.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ W)Extract.
Qed.
Theorem actual_masked_response_leaf k:
 Store.acc(leaf k)store=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate k(andB(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(address k)store)(Store.acc 24316%num store))(Store.acc(maskid k)store)).
Proof.
 rewrite(actual_extension k)(actual_masked k).
 destruct k;unfold NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate;rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low;reflexivity.
Qed.
End Actual.
Print Assumptions actual_shift.
Print Assumptions actual_masked_response_leaf.
End ReferenceNarrowLoadDataShape.
