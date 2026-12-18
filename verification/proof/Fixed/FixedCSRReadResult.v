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
Module FixedCSRReadResult.
Import FixedCSRReadPorts.FixedCSRReadPorts.
Local Notation row := FixedCSRRaw.FixedCSRRaw.rows.
Local Notation pick := FixedCSRBank.FixedCSRBank.pick.
Local Notation lookup := FixedCSRBank.FixedCSRBank.lookup.
Local Notation entries := FixedCSRConstants.FixedCSRConstants.entries.
Local Notation mask_lookup := FixedCSRMaskValue.FixedCSRMaskValue.lookup.
Local Notation rv64 := FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation code := FixedCSRPrefixWires.FixedCSRPrefixWires.code.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Definition old s a := pick s (lookup a (row ReadRW)).
Definition visible s a := low 64 (run_binop Band 64 64 (low 64 (old s a)) (mask_lookup a entries)).
Definition implemented a := List.In a
 (map FixedCSRImplemented.FixedCSRImplemented.key
  (FixedCSRImplemented.FixedCSRImplemented.rows FixedCSRImplemented.FixedCSRImplemented.GateRW)).
Definition gpr f := match f with | RW=>(43897%num) | RS=>(29384%num) | RC=>(27214%num) | RWI=>(25043%num) | RSI=>(22847%num) | RCI=>(20515%num) end.
Definition position f := match f with | RW=>60978 | RS=>76549 | RC=>78540 | RWI=>80532 | RSI=>82549 | RCI=>84534 end.
Definition alias f := @Snode VarOrder.T (gpr f) (@Eref VarOrder.T (result (read f))).
Lemma location f : nth (@Sskip VarOrder.T) lo_module_0_stmts (position f) = alias f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : position f < size lo_module_0_stmts.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma member f : List.In (alias f) lo_module_0_stmts.
Proof. rewrite -(location f). exact (nth_list_member _ _ _ _ (bounds f)). Qed.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Local Notation addr := (Store.acc 19671%num s).
Theorem actual f : rv64 s -> implemented addr -> (code == addr)=false ->
 Store.acc (result f) s=visible s addr.
Proof.
 move=> Mode I Ne.
 have [Ty Size]:=FixedCSRGuards.FixedCSRGuards.address snap.
 have Hit:=FixedCSRReadHas.FixedCSRReadHas.hit (nodes snap) Ty f I Size.
 have [MT MV]:=FixedCSRMaskValue.FixedCSRMaskValue.actual snap f.
 have [_ Old]:=FixedCSRRawValue.FixedCSRRawValue.actual snap f.
 have Eq:=FixedCSRPrefixWires.FixedCSRPrefixWires.actual snap f Ty Size MT Mode Hit Ne.
 by rewrite Eq Old MV.
Qed.
Theorem readback f : rv64 s -> implemented addr -> (code == addr)=false ->
 Store.acc (gpr f) s=visible s addr.
Proof.
 move=> Mode Inc Ne. have V:=actual (read f) Mode Inc Ne.
 have E:=nodes snap _ _ (member f).
 have Slice:=nodes snap _ _ (FixedCSRPrefixWires.FixedCSRPrefixWires.member (read f)
   (@Snode VarOrder.T (result (read f)) (@Eprim_unop VarOrder.T (Uextr 63 0)
     (@Eref VarOrder.T (FixedCSRPrefixTypes.FixedCSRPrefixTypes.link (read f))))) ltac:(do 8 right;by left)).
 have Ty:TE.vtyp (result (read f)) te=Fuint 64:=proj1 Slice.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 change (Store.acc (gpr f) s=C.fit (TE.vtyp (result (read f)) te) (Store.acc (result (read f)) s)) in A.
 rewrite A Ty V fit_uint_low /visible. exact (FixedCSRPrefixWires.FixedCSRPrefixWires.twice _).
Qed.
End Runtime.
Print Assumptions actual.
Print Assumptions readback.
End FixedCSRReadResult.
