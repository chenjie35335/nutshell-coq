From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoVerification LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot
 X0Logic MemoryLane MemoryAssertion ForwardNodes CheckerWiring.
From NutProof Require MscratchWriteOwnerZero.
Module MemoryPayloadEnable.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Definition route a b c ls:=check_wire S.table S.base a 1 &&
 (CheckerWiring.chain S.table S.base CheckerWiring.regs 1 a b ls && hit b (ref c)).
Lemma facts:
 route 10094%num 13828%num 19033%num [::90185;88503] &&
 (route 10097%num 13831%num 19036%num [::90182;88500] &&
  route 10100%num 13834%num 19039%num [::90179;88497]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma canonical req:check_wire S.table S.base req 1 -> TE.vtyp req S.canonical=Fuint 1.
Proof.
 move=>/andP[/eqP Absent /eqP Ty].
 have [Frame _]:=S.scan_absent req lo_module_0_stmts (S.M.empty bool) Absent.
 unfold S.canonical. rewrite (MemoryAssertion.MemoryAssertion.complete_types_frame _ _ Frame). exact Ty.
Qed.
Local Opaque S.table ForwardNodes.ForwardNodes.dictionary.
Section Runtime.
Context {choices phase states state te}
 (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma actual n req guard b c ls :
 route req b c ls ->
 P.expr_true choices phase [::] (F.PropertyEnable n) lo_module_0_ports lo_module_0_stmts
 (MemoryAssertion.MemoryAssertion.enable req guard) state ->
 is_zero (Store.acc c s)=false.
Proof.
 move=> /andP[Checked /andP[Path Link]] [_ V].
 have Value:=CheckerWiring.path_value snap _ _ _ _ Path.
 have [_ Eq]:=ForwardNodes.CSRRead.read snap _ _ Link Logic.eq_refl.
 have Canon:=canonical req Checked.
 rewrite (F.invalid_free_value (MemoryAssertion.MemoryAssertion.enable req guard)
    choices phase [::] (F.PropertyEnable n) s S.canonical Logic.eq_refl) in V.
 have TrueBit:=Some_inj V.
 case Zero:(is_zero (Store.acc c s));last reflexivity.
 have Req:is_zero (Store.acc req s)=true.
 { rewrite Value Eq value_ref. exact (zero_fit _ _ (zero_fit _ _ Zero)). }
 have Wrong:is_zero (C.value (MemoryAssertion.MemoryAssertion.enable req guard) s S.canonical)=true.
 { unfold MemoryAssertion.MemoryAssertion.enable,MemoryAssertion.MemoryAssertion.band,
     X0Logic.X0Logic.ref,MemoryLane.MemoryLane.bit1.
   rewrite !LoExpressionFacts.value_binary.
   apply zero_band_left. apply zero_band_left. cbn [LoFirrtl.type_of_fexpr].
   rewrite Canon. exact (zero_band_uint_right 1 1 _ _ Req). }
 rewrite TrueBit in Wrong. discriminate.
Qed.
Theorem valid :
 (CheckerRows.CheckerRows.enabled TLB_Anotherread_2_addr choices phase state ->
    is_zero (Store.acc 19033%num s)=false) /\
 (CheckerRows.CheckerRows.enabled TLB_Anotherread_1_addr choices phase state ->
    is_zero (Store.acc 19036%num s)=false) /\
 (CheckerRows.CheckerRows.enabled TLB_Anotherread_0_addr choices phase state ->
    is_zero (Store.acc 19039%num s)=false).
Proof.
 have /andP[A /andP[B D]]:=facts.
 exact (conj (actual 78 _ 10093%num _ _ _ A)
    (conj (actual 79 _ 10096%num _ _ _ B) (actual 80 _ 10099%num _ _ _ D))).
Qed.
End Runtime.
Print Assumptions valid.
End MemoryPayloadEnable.
