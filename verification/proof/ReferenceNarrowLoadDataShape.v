From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoTypedNodeWidth NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadNarrowFormatSelect DUTLoadFormatGuards ReferenceLDDataShape LoadSignExtensionDirectCone DecoderMaskProjection ReferenceNarrowLoadDataBindings ReferenceNarrowLoadDataTypes.
Module ReferenceNarrowLoadDataShape.
Module B:=ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.
Module T:=ReferenceNarrowLoadDataTypes.ReferenceNarrowLoadDataTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module G:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module LD:=ReferenceLDDataShape.ReferenceLDDataShape.
Definition leaf(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32536%num
|G.SignedHalf=>32193%num
|G.SignedWord=>31834%num
|G.UnsignedByte=>31476%num
|G.UnsignedHalf=>31173%num
|G.UnsignedWord=>28856%num end.
Definition catid(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32537%num
|G.SignedHalf=>32194%num
|G.SignedWord=>31835%num
|G.UnsignedByte=>31477%num
|G.UnsignedHalf=>31174%num
|G.UnsignedWord=>28857%num end.
Definition payload(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32538%num
|G.SignedHalf=>32195%num
|G.SignedWord=>31836%num
|G.UnsignedByte=>31478%num
|G.UnsignedHalf=>31175%num
|G.UnsignedWord=>28858%num end.
Definition masked(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32542%num
|G.SignedHalf=>32199%num
|G.SignedWord=>31840%num
|G.UnsignedByte=>31479%num
|G.UnsignedHalf=>31176%num
|G.UnsignedWord=>28859%num end.
Definition shifted(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32544%num
|G.SignedHalf=>32201%num
|G.SignedWord=>31842%num
|G.UnsignedByte=>31481%num
|G.UnsignedHalf=>31178%num
|G.UnsignedWord=>28861%num end.
Definition maskid(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32543%num
|G.SignedHalf=>32200%num
|G.SignedWord=>31841%num
|G.UnsignedByte=>31480%num
|G.UnsignedHalf=>31177%num
|G.UnsignedWord=>28860%num end.
Definition amount(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32545%num
|G.SignedHalf=>32202%num
|G.SignedWord=>31843%num
|G.UnsignedByte=>31482%num
|G.UnsignedHalf=>31179%num
|G.UnsignedWord=>28862%num end.
Definition offset(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32736%num
|G.SignedHalf=>32393%num
|G.SignedWord=>32034%num
|G.UnsignedByte=>31674%num
|G.UnsignedHalf=>31370%num
|G.UnsignedWord=>29053%num end.
Definition address(k:G.kind):VarOrder.T:=match k with
|G.SignedByte=>32548%num
|G.SignedHalf=>32205%num
|G.SignedWord=>31846%num
|G.UnsignedByte=>31486%num
|G.UnsignedHalf=>31182%num
|G.UnsignedWord=>28865%num end.
Definition width(k:G.kind):nat:=match k with G.SignedByte|G.UnsignedByte=>8|G.SignedHalf|G.UnsignedHalf=>16|_=>32 end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member k:=destruct k;cbn[leaf catid payload masked shifted maskid amount offset address B.statements List.In];tauto.
Ltac typ64 k:=destruct k;apply T.node64;cbn[leaf catid payload masked shifted maskid amount offset address T.targets64 List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)B.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)store sink expr.
Proof. move=>Member. exact(V.view_nodes view _ _ (B.member_pending _ Member)). Qed.
Lemma actual_amount k:
 TE.vtyp(amount k)(V.view_types view)=Fuint 6 /\
 Store.acc(amount k)store=cat(zeros 3)(low 3(Store.acc(address k)store)).
Proof.
 have NI:=equation(offset k)(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T(address k)))ltac:(member k).
 have[IT IV]:=P.node_legacy choices phase[::]_ _ _ _ NI erefl.
 change(TE.vtyp(offset k)(V.view_types view)=Fuint 3)in IT.
 change(Store.acc(offset k)store=C.fit(Fuint 3)(extract 2 0(Store.acc(address k)store)))in IV.
 have Extract word:extract 2 0 word=low 3 word by symmetry;exact(@low_as_extract 3 word erefl).
 rewrite Extract P.fit_uint_low low_low in IV;last reflexivity.
 have Width:size(Store.acc(offset k)store)= 3 by rewrite IV size_low.
 have NS:=equation(amount k)(@Eprim_unop VarOrder.T(Ushl 3)(@Eref VarOrder.T(offset k)))ltac:(member k).
 have[ST SV]:=P.node_legacy choices phase[::]_ _ _ _ NS erefl.
 cbn[LoFirrtl.type_of_fexpr]in ST,SV. rewrite IT in ST,SV.
 change(Store.acc(amount k)store=C.fit(Fuint 6)(cat(zeros 3)(Store.acc(offset k)store)))in SV.
 have W:size(cat(zeros 3)(Store.acc(offset k)store))= 6 by rewrite size_cat size_zeros Width.
 rewrite(P.fit_at_width 6 _ W)IV in SV.
 exact(conj ST SV).
Qed.
Lemma actual_shift k:
 Store.acc(shifted k)store=LD.read_shift(Store.acc(address k)store)(Store.acc 24316%num store).
Proof.
 have[RT RW]:=LD.actual_raw view.
 have[AT Amount]:=actual_amount k.
 have NS:=equation(shifted k)(@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 24316%num)(@Eref VarOrder.T(amount k)))ltac:(member k).
 have[_ SV]:=P.node_legacy choices phase[::]_ _ _ _ NS erefl.
 rewrite value_binary in SV. cbn[LoFirrtl.type_of_fexpr]in SV.
 rewrite RT AT !P.value_ref in SV. cbn[LoFirrtl.ebinop_op]in SV.
 have W:size(shrB(to_nat(Store.acc(amount k)store))(Store.acc 24316%num store))= 64 by rewrite size_shrB RW.
 by rewrite(P.fit_at_width 64 _ W)Amount in SV.
Qed.
Lemma actual_masked k:
 Store.acc(masked k)store=C.fit(Fuint 64)(andB(LD.read_shift(Store.acc(address k)store)(Store.acc 24316%num store))(Store.acc(maskid k)store)).
Proof.
 have Left:TE.vtyp(shifted k)(V.view_types view)=Fuint 64 by typ64 k.
 have Right:TE.vtyp(maskid k)(V.view_types view)=Fuint 64 by typ64 k.
 have NN:=equation(masked k)(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(shifted k))(@Eref VarOrder.T(maskid k)))ltac:(member k).
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ NN erefl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !P.value_ref in Value. cbn[LoFirrtl.ebinop_op]in Value.
 by rewrite ?maxnn ?subnn ?zext0(actual_shift k)in Value.
Qed.
Lemma actual_extension k:
 Store.acc(leaf k)store=N.calculate k(Store.acc(masked k)store).
Proof.
 destruct k.
 - have NI:=equation 32538%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (32542%num))) ltac:(cbn[B.statements List.In];tauto).
   have S1:=equation 32541%num (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (32538%num))) ltac:(cbn[B.statements List.In];tauto).
   have S2:=equation 32540%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (32541%num))) ltac:(cbn[B.statements List.In];tauto).
   have S3:=equation 32539%num (@Emux VarOrder.T (@Eref VarOrder.T (32540%num)) (@Econst VarOrder.T (Fuint 56) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have S4:=equation 32537%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (32539%num)) (@Eref VarOrder.T (32538%num))) ltac:(cbn[B.statements List.In];tauto).
   have Alias:=equation 32536%num (@Eref VarOrder.T (32537%num)) ltac:(cbn[B.statements List.In];tauto).
   have IT:=T.node8 view 32538%num ltac:(cbn[T.targets8 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](V.view_types view)store 32538%num _ 8 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::](V.view_types view)store 32538%num 32541%num 32540%num 32539%num 32537%num 7 56 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=P.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=T.node64 view 32537%num ltac:(cbn[T.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT P.value_ref in AliasValue.
   have[_ Extract]:=P.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 32538%num store=C.fit(Fuint 8)(extract 7 0(Store.acc 32542%num store)))in Extract.
   have E word:extract 7 0 word=low 8 word by symmetry;exact(@low_as_extract 8 word erefl).
   rewrite E P.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 32536%num store=sext 56(low 8(Store.acc 32542%num store))).
   rewrite AliasValue Value.
   have W:size(sext 56(Store.acc 32538%num store))= 64 by rewrite size_sext Width.
   by rewrite(P.fit_at_width 64 _ W)Extract.
 - have NI:=equation 32195%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (32199%num))) ltac:(cbn[B.statements List.In];tauto).
   have S1:=equation 32198%num (@Eprim_unop VarOrder.T (Uextr 15 15) (@Eref VarOrder.T (32195%num))) ltac:(cbn[B.statements List.In];tauto).
   have S2:=equation 32197%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (32198%num))) ltac:(cbn[B.statements List.In];tauto).
   have S3:=equation 32196%num (@Emux VarOrder.T (@Eref VarOrder.T (32197%num)) (@Econst VarOrder.T (Fuint 48) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 48) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have S4:=equation 32194%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (32196%num)) (@Eref VarOrder.T (32195%num))) ltac:(cbn[B.statements List.In];tauto).
   have Alias:=equation 32193%num (@Eref VarOrder.T (32194%num)) ltac:(cbn[B.statements List.In];tauto).
   have IT:=T.node16 view 32195%num ltac:(cbn[T.targets16 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](V.view_types view)store 32195%num _ 16 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::](V.view_types view)store 32195%num 32198%num 32197%num 32196%num 32194%num 15 48 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=P.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=T.node64 view 32194%num ltac:(cbn[T.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT P.value_ref in AliasValue.
   have[_ Extract]:=P.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 32195%num store=C.fit(Fuint 16)(extract 15 0(Store.acc 32199%num store)))in Extract.
   have E word:extract 15 0 word=low 16 word by symmetry;exact(@low_as_extract 16 word erefl).
   rewrite E P.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 32193%num store=sext 48(low 16(Store.acc 32199%num store))).
   rewrite AliasValue Value.
   have W:size(sext 48(Store.acc 32195%num store))= 64 by rewrite size_sext Width.
   by rewrite(P.fit_at_width 64 _ W)Extract.
 - have NI:=equation 31836%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (31840%num))) ltac:(cbn[B.statements List.In];tauto).
   have S1:=equation 31839%num (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (31836%num))) ltac:(cbn[B.statements List.In];tauto).
   have S2:=equation 31838%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (31839%num))) ltac:(cbn[B.statements List.In];tauto).
   have S3:=equation 31837%num (@Emux VarOrder.T (@Eref VarOrder.T (31838%num)) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[B.statements List.In];tauto).
   have S4:=equation 31835%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (31837%num)) (@Eref VarOrder.T (31836%num))) ltac:(cbn[B.statements List.In];tauto).
   have Alias:=equation 31834%num (@Eref VarOrder.T (31835%num)) ltac:(cbn[B.statements List.In];tauto).
   have IT:=T.node32 view 31836%num ltac:(cbn[T.targets32 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](V.view_types view)store 31836%num _ 32 NI IT.
   have[_ Value]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::](V.view_types view)store 31836%num 31839%num 31838%num 31837%num 31835%num 31 32 IT Width S1 S2 S3 S4.
   have[_ AliasValue]:=P.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=T.node64 view 31835%num ltac:(cbn[T.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT P.value_ref in AliasValue.
   have[_ Extract]:=P.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 31836%num store=C.fit(Fuint 32)(extract 31 0(Store.acc 31840%num store)))in Extract.
   have E word:extract 31 0 word=low 32 word by symmetry;exact(@low_as_extract 32 word erefl).
   rewrite E P.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 31834%num store=sext 32(low 32(Store.acc 31840%num store))).
   rewrite AliasValue Value.
   have W:size(sext 32(Store.acc 31836%num store))= 64 by rewrite size_sext Width.
   by rewrite(P.fit_at_width 64 _ W)Extract.
 - have NI:=equation 31478%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (31479%num))) ltac:(cbn[B.statements List.In];tauto).
   have Cat:=equation 31477%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31478%num))) ltac:(cbn[B.statements List.In];tauto).
   have Alias:=equation 31476%num (@Eref VarOrder.T (31477%num)) ltac:(cbn[B.statements List.In];tauto).
   have IT:=T.node8 view 31478%num ltac:(cbn[T.targets8 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](V.view_types view)store 31478%num _ 8 NI IT.
   have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !P.value_ref !P.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 31477%num store=C.fit(Fuint 64)(zext 56(Store.acc 31478%num store)))in Value.
   have CW:size(zext 56(Store.acc 31478%num store))= 64 by rewrite size_zext Width.
   rewrite(P.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=P.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=T.node64 view 31477%num ltac:(cbn[T.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT P.value_ref in AliasValue.
   have[_ Extract]:=P.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 31478%num store=C.fit(Fuint 8)(extract 7 0(Store.acc 31479%num store)))in Extract.
   have E word:extract 7 0 word=low 8 word by symmetry;exact(@low_as_extract 8 word erefl).
   rewrite E P.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 31476%num store=zext 56(low 8(Store.acc 31479%num store))).
   rewrite AliasValue Value.
   have W:size(zext 56(Store.acc 31478%num store))= 64 by rewrite size_zext Width.
   by rewrite(P.fit_at_width 64 _ W)Extract.
 - have NI:=equation 31175%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (31176%num))) ltac:(cbn[B.statements List.In];tauto).
   have Cat:=equation 31174%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 48) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (31175%num))) ltac:(cbn[B.statements List.In];tauto).
   have Alias:=equation 31173%num (@Eref VarOrder.T (31174%num)) ltac:(cbn[B.statements List.In];tauto).
   have IT:=T.node16 view 31175%num ltac:(cbn[T.targets16 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](V.view_types view)store 31175%num _ 16 NI IT.
   have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !P.value_ref !P.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 31174%num store=C.fit(Fuint 64)(zext 48(Store.acc 31175%num store)))in Value.
   have CW:size(zext 48(Store.acc 31175%num store))= 64 by rewrite size_zext Width.
   rewrite(P.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=P.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=T.node64 view 31174%num ltac:(cbn[T.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT P.value_ref in AliasValue.
   have[_ Extract]:=P.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 31175%num store=C.fit(Fuint 16)(extract 15 0(Store.acc 31176%num store)))in Extract.
   have E word:extract 15 0 word=low 16 word by symmetry;exact(@low_as_extract 16 word erefl).
   rewrite E P.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 31173%num store=zext 48(low 16(Store.acc 31176%num store))).
   rewrite AliasValue Value.
   have W:size(zext 48(Store.acc 31175%num store))= 64 by rewrite size_zext Width.
   by rewrite(P.fit_at_width 64 _ W)Extract.
 - have NI:=equation 28858%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (28859%num))) ltac:(cbn[B.statements List.In];tauto).
   have Cat:=equation 28857%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (28858%num))) ltac:(cbn[B.statements List.In];tauto).
   have Alias:=equation 28856%num (@Eref VarOrder.T (28857%num)) ltac:(cbn[B.statements List.In];tauto).
   have IT:=T.node32 view 28858%num ltac:(cbn[T.targets32 List.In];tauto).
   have Width:=typed_node_value_width choices phase[::](V.view_types view)store 28858%num _ 32 NI IT.
   have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ Cat erefl.
   rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite IT !P.value_ref !P.value_literal in Value. cbn[LoFirrtl.ebinop_op]in Value.
   change(Store.acc 28857%num store=C.fit(Fuint 64)(zext 32(Store.acc 28858%num store)))in Value.
   have CW:size(zext 32(Store.acc 28858%num store))= 64 by rewrite size_zext Width.
   rewrite(P.fit_at_width 64 _ CW)in Value.
   have[_ AliasValue]:=P.node_legacy choices phase[::]_ _ _ _ Alias erefl.
   have CT:=T.node64 view 28857%num ltac:(cbn[T.targets64 List.In];tauto).
   cbn[LoFirrtl.type_of_fexpr]in AliasValue. rewrite CT P.value_ref in AliasValue.
   have[_ Extract]:=P.node_legacy choices phase[::]_ _ _ _ NI erefl.
   change(Store.acc 28858%num store=C.fit(Fuint 32)(extract 31 0(Store.acc 28859%num store)))in Extract.
   have E word:extract 31 0 word=low 32 word by symmetry;exact(@low_as_extract 32 word erefl).
   rewrite E P.fit_uint_low low_low in Extract;last reflexivity.
   change(Store.acc 28856%num store=zext 32(low 32(Store.acc 28859%num store))).
   rewrite AliasValue Value.
   have W:size(zext 32(Store.acc 28858%num store))= 64 by rewrite size_zext Width.
   by rewrite(P.fit_at_width 64 _ W)Extract.
Qed.
Theorem actual_masked_response_leaf k:
 Store.acc(leaf k)store=N.calculate k(andB(LD.read_shift(Store.acc(address k)store)(Store.acc 24316%num store))(Store.acc(maskid k)store)).
Proof.
 rewrite(actual_extension k)(actual_masked k).
 destruct k;unfold N.calculate;rewrite P.fit_uint_low low_low;reflexivity.
Qed.
End Actual.
Print Assumptions actual_shift.
Print Assumptions actual_masked_response_leaf.
End ReferenceNarrowLoadDataShape.
