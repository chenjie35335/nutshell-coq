From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRImplemented FixedCSRReadHas
 FixedCSRReadPorts FixedCSRBank FixedCSRRaw FixedCSRConstants FixedCSRXLen
 FixedCSRRawValue FixedCSRMaskValue FixedCSRPrefixTypes FixedCSRPrefixWires.
From NutFixed Require Import CSRPortIAlign FixedCSRReadResult.
Module CSRPortCompressedRead.
Import FixedCSRReadPorts.FixedCSRReadPorts FixedCSRPrefixWires.FixedCSRPrefixWires.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma wires f :
 TE.vtyp 19671%num te=Fuint 12 -> size (Store.acc 19671%num s) = 12 ->
 TE.vtyp (mask f) te=Fuint 64 -> X.rv64 s ->
 Store.acc (present f) s=[::true] -> extract 2 2 (Store.acc 20533%num s)=[::true] ->
 Store.acc (result f) s = low 64 (run_binop Band 64 64 (low 64 (Store.acc (raw f) s)) (Store.acc (mask f) s)).
Proof.
 move=> Address Size Mask Mode Has Ordinary.
 have [Small Adj]:=A.widths snap f Mask. have [Narrow Wide]:=X.actual snap f Mode.
 have E0:=S.nodes snap _ _ (member f (@Snode VarOrder.T (sliced f) (@Eprim_unop VarOrder.T (Uextr 63 0) (r (raw f)))) ltac:(by left)).
 have E1:=S.nodes snap _ _ (member f (@Snode VarOrder.T (masked f) (@Eprim_binop VarOrder.T Band (r (sliced f)) (r (mask f)))) ltac:(do 1 right;by left)).
 have E2:=S.nodes snap _ _ (member f (@Snode VarOrder.T (ordinary f) (mux (r (present f)) (r (masked f)) empty)) ltac:(do 2 right;by left)).
 have E3:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.epc f) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 12) code) (r 19671%num))) ltac:(do 3 right;by left)).
 have E4:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.special f) (mux (r (A.epc f)) (r (A.adjust f)) (r (ordinary f)))) ltac:(do 4 right;by left)).
 have E5:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.wide f) (mux (r (X.is64 f)) (r (A.special f)) empty)) ltac:(do 5 right;by left)).
 have E6:=S.nodes snap _ _ (member f (@Snode VarOrder.T (xl f) (mux (r (X.is32 f)) (r (A.rv32 f)) (r (A.wide f)))) ltac:(do 6 right;by left)).
 have E7:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.link f) (r (xl f))) ltac:(do 7 right;by left)).
 have E8:=S.nodes snap _ _ (member f (@Snode VarOrder.T (result f) (@Eprim_unop VarOrder.T (Uextr 63 0) (r (A.link f)))) ltac:(do 8 right;by left)).
 have T0:TE.vtyp (sliced f) te=Fuint 64:=proj1 E0.
 have V0:=slice _ _ _ _ _ _ _ _ E0. rewrite bottom in V0.
 have T1:TE.vtyp (masked f) te=Fuint 64.
 { have T:=proj1 E1. cbn [L.type_of_fexpr r] in T. by rewrite T T0 Mask. }
 have V1:=pair _ _ _ _ _ _ _ _ _ E1 T0 Mask.
 have [T2 V2]:=gate _ _ _ _ E2 Logic.eq_refl Logic.eq_refl T1 Logic.eq_refl.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (leqnn 12) (size_from_nat 12 833) Size Address E3.
 change (Store.acc (A.epc f) s=[::zext (12-12) code == Store.acc 19671%num s]) in Eq.
 rewrite subnn zext0 in Eq.
 have [T4 V4]:=gate _ _ _ _ E4 Logic.eq_refl Logic.eq_refl Adj T2.
 have [T5 V5]:=gate _ _ _ _ E5 Logic.eq_refl Logic.eq_refl T4 Logic.eq_refl.
 have [T6 V6]:=gate _ _ _ _ E6 Logic.eq_refl Logic.eq_refl Small T5.
 have [_ V7]:=node_legacy _ _ _ _ _ _ _ E7 Logic.eq_refl.
 change (Store.acc (A.link f) s=C.fit (TE.vtyp (xl f) te) (Store.acc (xl f) s)) in V7.
 have V8:=slice _ _ _ _ _ _ _ _ E8.
 rewrite V8 bottom V7 T6 fit_uint_low V6 Narrow.
 change (Store.acc (A.wide f) s=low 64 (if is_zero (Store.acc (X.is64 f) s) then C.value empty s te else Store.acc (A.special f) s)) in V5.
 rewrite Wide in V5. rewrite Eq in V4. rewrite Has in V2.
 change (low 64 (low 64 (low 64 (Store.acc (A.wide f) s))) = low 64 (run_binop Band 64 64 (low 64 (Store.acc (raw f) s)) (Store.acc (mask f) s))).
 change (Store.acc (A.wide f) s=low 64 (Store.acc (A.special f) s)) in V5.
 change (Store.acc (A.special f) s=low 64 (if is_zero [::code == Store.acc 19671%num s] then Store.acc (ordinary f) s else Store.acc (A.adjust f) s)) in V4.
 change (Store.acc (ordinary f) s=low 64 (Store.acc (masked f) s)) in V2.
 have V:=CSRPortIAlign.CSRPortIAlign.compressed snap f Mask T2 Ordinary.
 rewrite V5 V4 V V2 V1 V0. case:(code == Store.acc 19671%num s);by rewrite !twice.
Qed.
Local Notation addr := (Store.acc 19671%num s).
Local Notation implemented := FixedCSRReadResult.FixedCSRReadResult.implemented.
Local Notation visible := FixedCSRReadResult.FixedCSRReadResult.visible.
Local Notation rv64 := FixedCSRXLen.FixedCSRXLen.rv64.
Theorem actual f : rv64 s -> implemented addr -> extract 2 2 (Store.acc 20533%num s)=[::true] ->
 Store.acc (result f) s=visible s addr.
Proof.
 move=> Mode I Ne.
 have [Ty Size]:=FixedCSRGuards.FixedCSRGuards.address snap.
 have Hit:=FixedCSRReadHas.FixedCSRReadHas.hit (S.nodes snap) Ty f I Size.
 have [MT MV]:=FixedCSRMaskValue.FixedCSRMaskValue.actual snap f.
 have [_ Old]:=FixedCSRRawValue.FixedCSRRawValue.actual snap f.
 have Eq:=wires f Ty Size MT Mode Hit Ne.
 by rewrite Eq Old MV.
Qed.
End Runtime.
Print Assumptions actual.
End CSRPortCompressedRead.
