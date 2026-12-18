From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 RFPortStorage RFPortLoadBindings RFPortLoadSelect RFPortLoadOffset RFPortLoadHistoryControl.
Module EventReplayNarrow.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DUTLoadNarrowFormatSelect
 DUTLoadByteOffsetGuards DUTLoadFormatGuards.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp.
Lemma comparison row (a:bits):size a= 7 ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint (literal_width row)) (Fuint 7)
  (zext (literal_width row-size (from_nat (literal_width row) (code row))) (from_nat (literal_width row) (code row))) a)=
 [::a==from_nat 7 (code row)].
Proof.
 move=> Len. rewrite size_from_nat subnn zext0.
 set b:=from_nat (literal_width row) (code row).
 change (C.fit (Fuint 1) [::zext (maxn (size b) (size a)-size b) b == zext (maxn (size b) (size a)-size a) a]=[::a==from_nat 7 (code row)]).
 rewrite Len eq_sym. unfold b. rewrite size_from_nat.
 have W:maxn (literal_width row) 7= 7 by destruct row. rewrite W subnn zext0.
 have Pad:zext (7-literal_width row) (from_nat (literal_width row) (code row))=from_nat 7 (code row) by destruct row.
 rewrite Pad. by case:(a==_).
Qed.
Section Current.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation store:=(ActualRegisterLane.lane_store view).
Lemma control row:Store.acc (guard row) store=[::Store.acc 80169%num store==from_nat 7 (code row)].
Proof.
 have SourceType:TE.vtyp 80169%num(ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLoadResultRouteBindings.wire_type;unfold DUTLoadResultRouteBindings.wires;cbn[List.In];tauto. }
 have Member:List.In(@Snode VarOrder.T(guard row)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(literal_width row))(from_nat(literal_width row)(code row)))(@Eref VarOrder.T 80169%num)))DUTLoadResultRouteBindings.statements.
 { destruct row;unfold guard,literal_width,code;unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]). }
 have N:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 have Len:size (Store.acc 80169%num store)= 7.
 { unfold lane_store. rewrite (path_value (RFStorage.snapshot view) _ _ _ _ RFLoadControl.p80157) fit_uint_low size_low. reflexivity. }
 exact (Logic.eq_trans Value (comparison row _ Len)).
Qed.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply DUTLoadFormatSelectorTypes.actual_type;unfold DUTLoadFormatSelectorTypes.targets;cbn[List.In];tauto.
Lemma no_format:
 (Store.acc 80169%num store==from_nat 7 (code SignedByte))=false ->
 (Store.acc 80169%num store==from_nat 7 (code SignedHalf))=false ->
 (Store.acc 80169%num store==from_nat 7 (code SignedWord))=false ->
 (Store.acc 80169%num store==from_nat 7 (code UnsignedByte))=false ->
 (Store.acc 80169%num store==from_nat 7 (code UnsignedHalf))=false ->
 (Store.acc 80169%num store==from_nat 7 (code UnsignedWord))=false ->
 Store.acc 80518%num store=zeros 64.
Proof.
 move=> H0 H1 H2 H3 H4 H5.
 have B8:=gate64 view 80547%num 80559%num 80558%num ltac:(member)ltac:(typ).
 have B16:=gate64 view 80546%num 80557%num 80556%num ltac:(member)ltac:(typ).
 have B32:=gate64 view 80544%num 80555%num 80554%num ltac:(member)ltac:(typ).
 have U8:=gate64 view 80542%num 80553%num 80552%num ltac:(member)ltac:(typ).
 have U16:=gate64 view 80540%num 80551%num 80550%num ltac:(member)ltac:(typ).
 have U32:=gate64 view 80538%num 80549%num 80548%num ltac:(member)ltac:(typ).
 have O1:=or64 view 80545%num 80547%num 80546%num ltac:(member)ltac:(typ)ltac:(typ).
 have O2:=or64 view 80543%num 80545%num 80544%num ltac:(member)ltac:(typ)ltac:(typ).
 have O3:=or64 view 80541%num 80543%num 80542%num ltac:(member)ltac:(typ)ltac:(typ).
 have O4:=or64 view 80539%num 80541%num 80540%num ltac:(member)ltac:(typ)ltac:(typ).
 have O5:=or64 view 80520%num 80539%num 80538%num ltac:(member)ltac:(typ)ltac:(typ).
 have N:=equation view 80518%num (@Eref VarOrder.T 80520%num)ltac:(member).
 have[_ Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have SourceType:TE.vtyp 80520%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias.
 rewrite Alias O5 O4 O3 O2 O1 B8 B16 B32 U8 U16 U32.
 have G0:=control SignedByte. cbn [guard] in G0. rewrite G0 H0.
 have G1:=control SignedHalf. cbn [guard] in G1. rewrite G1 H1.
 have G2:=control SignedWord. cbn [guard] in G2. rewrite G2 H2.
 have G3:=control UnsignedByte. cbn [guard] in G3. rewrite G3 H3.
 have G4:=control UnsignedHalf. cbn [guard] in G4. rewrite G4 H4.
 have G5:=control UnsignedWord. cbn [guard] in G5. rewrite G5 H5.
 reflexivity.
Qed.
End Current.
Definition displacement a:=
 if low 3 a==from_nat 3 0 then Byte0 else if low 3 a==from_nat 3 1 then Byte1 else
 if low 3 a==from_nat 3 2 then Byte2 else if low 3 a==from_nat 3 3 then Byte3 else
 if low 3 a==from_nat 3 4 then Byte4 else if low 3 a==from_nat 3 5 then Byte5 else
 if low 3 a==from_nat 3 6 then Byte6 else Byte7.
Definition formats:=[::SignedByte;SignedHalf;SignedWord;UnsignedByte;UnsignedHalf;UnsignedWord].
Fixpoint previous_format rows x a data:=match rows with
 | [::]=>Store.acc 80518%num x
 | k::rest=>if Store.acc 80169%num x==from_nat 7 (DUTLoadFormatGuards.code k)
   then DUTLoadNarrowFormatSelect.calculate k (shifted (displacement a) data)
   else previous_format rest x a data
 end.
Fixpoint formatted rows x a data:=match rows with
 | [::]=>zeros 64
 | k::rest=>if Store.acc 80169%num x==from_nat 7 (DUTLoadFormatGuards.code k)
   then DUTLoadNarrowFormatSelect.calculate k (shifted (displacement a) data)
   else formatted rest x a data
 end.
Definition result x a data:=formatted formats x a data.
Theorem actual {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) a data:
 previous_format formats (lane_store v) a data=result (lane_store v) a data.
Proof.
 unfold result,formats. cbn [formatted previous_format].
 case H0:(Store.acc 80169%num (lane_store v)==from_nat 7 (code SignedByte));first reflexivity.
 case H1:(Store.acc 80169%num (lane_store v)==from_nat 7 (code SignedHalf));first reflexivity.
 case H2:(Store.acc 80169%num (lane_store v)==from_nat 7 (code SignedWord));first reflexivity.
 case H3:(Store.acc 80169%num (lane_store v)==from_nat 7 (code UnsignedByte));first reflexivity.
 case H4:(Store.acc 80169%num (lane_store v)==from_nat 7 (code UnsignedHalf));first reflexivity.
 case H5:(Store.acc 80169%num (lane_store v)==from_nat 7 (code UnsignedWord));first reflexivity.
 exact (no_format v H0 H1 H2 H3 H4 H5).
Qed.
Print Assumptions actual.
End EventReplayNarrow.
