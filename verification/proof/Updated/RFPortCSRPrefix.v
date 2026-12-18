From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutUpdated Require Import RFPortCSRColumns.
Module CSRPrefix.
Import CSRRead CSRColumns.
Record path := Path { output:id; slice:id; oldRead:id; selectXL:id; other:id; data32:id;
 is32:id; data64:id; is64:id; normal:id; special:id; mepc:id; aligned:id; ialign:id;
 epcData:id; epcMask:id; common:id; implemented:id; maskRoot:id; loData:id; dataRoot:id }.
Definition row k := match k with
| RCI => Path 20515%num 20514%num 19668%num 20516%num 20517%num 20518%num 20519%num 20520%num 20521%num 20522%num 20523%num 20524%num 20525%num 20526%num 20527%num 20528%num 20534%num 20535%num 20536%num 20537%num 20538%num
| RSI => Path 22847%num 22846%num 22001%num 22848%num 22849%num 22850%num 22851%num 22852%num 22853%num 22854%num 22855%num 22856%num 22857%num 22858%num 22859%num 22860%num 22864%num 22865%num 22866%num 22867%num 22868%num
| RWI => Path 25043%num 25042%num 25008%num 25044%num 25045%num 25046%num 25047%num 25048%num 25049%num 25050%num 25051%num 25052%num 25053%num 25054%num 25055%num 25056%num 25060%num 25061%num 25062%num 25063%num 25064%num
| RC => Path 27214%num 27213%num 26369%num 27215%num 27216%num 27217%num 27218%num 27219%num 27220%num 27221%num 27222%num 27223%num 27224%num 27225%num 27226%num 27227%num 27231%num 27232%num 27233%num 27234%num 27235%num
| RS => Path 29384%num 29383%num 28539%num 29385%num 29386%num 29387%num 29388%num 29389%num 29390%num 29391%num 29392%num 29393%num 29394%num 29395%num 29396%num 29397%num 29401%num 29402%num 29403%num 29404%num 29405%num
| RW => Path 43897%num 43896%num 43862%num 43898%num 43899%num 43900%num 43901%num 43902%num 43903%num 43904%num 43905%num 43906%num 43907%num 43908%num 43909%num 43910%num 43914%num 43915%num 43916%num 43917%num 43918%num
end.
Definition clip x := @Eprim_unop VarOrder.T (Uextr 63 0) (ref x).
Definition choose c a b := gate (ref c) (ref a) (ref b).
Definition guard c a := gate (ref c) (ref a) (num 64 zeros64).
Definition good p :=
 [&& hit (output p) (ref (slice p)), hit (slice p) (clip (oldRead p)),
     hit (oldRead p) (ref (selectXL p)), hit (selectXL p) (choose (is32 p) (data32 p) (other p)) &
     hit (other p) (guard (is64 p) (data64 p))] &&
 ([&& hit (data64 p) (choose (mepc p) (special p) (normal p)),
      hit (special p) (choose (ialign p) (aligned p) (normal p)),
      hit (normal p) (guard (implemented p) (common p)) &
      hit (aligned p) (bin Band (ref (epcMask p)) (ref (epcData p)))] &&
 [&& hit (epcData p) (clip 20529%num), hit (common p) (bin Band (ref (loData p)) (ref (maskRoot p))),
     hit (loData p) (clip (dataRoot p)), W.certified (data32 p) 64 & W.certified (epcMask p) 64]).
Lemma checked k : good (row k).
Proof. case:k; vm_compute; reflexivity. Qed.
Lemma epc_wide : W.certified 20529%num 64.
Proof. vm_compute. reflexivity. Qed.
Definition special_active s p := enabled s (mepc p) && enabled s (ialign p).
Definition normal_data s p :=
 if enabled s (implemented p)
 then low 64 (andB (low 64 (Store.acc (dataRoot p) s)) (Store.acc (maskRoot p) s))
 else zeros64.
Definition value s p := if enabled s (is64 p) then
 if special_active s p then low 64 (andB (Store.acc (epcMask p) s) (low 64 (Store.acc 20529%num s)))
 else normal_data s p else zeros64.
Lemma trim b : low 64 (low 64 b) = low 64 b.
Proof. by rewrite -!T.fit_uint_low T.fit_idempotent. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma alias x y : hit x (ref y) -> shape te y ->
 shape te x /\ Store.acc x s=low 64 (Store.acc y s).
Proof.
 move=> H W. have [Ty V]:=read snap _ _ H Logic.eq_refl.
 unfold shape in *. cbn [ref E.type_of_fexpr] in Ty,V.
 by rewrite W in Ty V; rewrite T.fit_uint_low T.value_ref in V.
Qed.
Lemma clip64 x y : hit x (clip y) -> shape te x /\ Store.acc x s=low 64 (Store.acc y s).
Proof.
 move=> H. have [Ty V]:=read snap _ _ H Logic.eq_refl. split; first exact Ty.
 change (Store.acc x s=C.fit (Fuint 64) (extract 63 0 (Store.acc y s))) in V.
 have Eq:low 64 (Store.acc y s)=extract 63 0 (Store.acc y s) by apply (@low_as_extract 64); reflexivity.
 by rewrite T.fit_uint_low -Eq trim in V.
Qed.
Lemma gate64 x c a : hit x (guard c a) -> shape te a ->
 shape te x /\ Store.acc x s=(if enabled s c then low 64 (Store.acc a s) else zeros64).
Proof.
 move=> H W. have [Ty V]:=read snap _ _ H Logic.eq_refl.
 rewrite -Ty /guard /gate T.value_mux !T.value_ref in V.
 cbn [guard gate ref num E.type_of_fexpr] in Ty,V.
 unfold shape in *. rewrite W in Ty V.
 have Width:TE.vtyp x te=Fuint 64:=Ty. split; first exact Width.
 rewrite Width T.fit_uint_low in V. cbn beta iota in V.
 rewrite Nat.max_id subnn zext0 in V. rewrite V /enabled. by case: (~~is_zero _).
Qed.
Lemma both x a b : hit x (bin Band (ref a) (ref b)) ->
 shape te a -> shape te b ->
 shape te x /\ Store.acc x s=low 64 (andB (Store.acc a s) (Store.acc b s)).
Proof.
 move=> H A B. have [W V]:=binary64 snap Band _ _ _ (or_introl Logic.eq_refl) H A B.
 split; first exact W. rewrite V. cbn [E.ebinop_op]. by rewrite maxnn subnn !zext0.
Qed.
Lemma select64 x c a b : hit x (choose c a b) -> shape te a -> shape te b ->
 shape te x /\ Store.acc x s=low 64 (if enabled s c then Store.acc a s else Store.acc b s).
Proof. move=> H A B. exact (mux snap x c (Wire a) (Some b) H A B). Qed.
Theorem decode p : good p -> shape te (maskRoot p) -> enabled s (is32 p)=false ->
 low 64 (Store.acc (output p) s) = value s p.
Proof.
 move/andP=> [/andP [D1 /andP [D2 /andP [D3 /andP [D4 D5]]]]
  /andP [/andP [D6 /andP [D7 /andP [D8 D9]]]
  /andP [D10 /andP [D11 /andP [D12 /andP [W1 W2]]]]]] Mask XL.
 have [Wa Va]:=clip64 _ _ D10.
 have [Wb Vb]:=clip64 _ _ D12.
 have [Wc Vc]:=both _ _ _ D11 Wb Mask.
 have [Wd Vd]:=both _ _ _ D9 (W.width snap _ _ W2) Wa.
 have [We Ve]:=gate64 _ _ _ D8 Wc.
 have [Wf Vf]:=select64 _ _ _ _ D7 Wd We.
 have [Wg Vg]:=select64 _ _ _ _ D6 Wf We.
 have [Wh Vh]:=gate64 _ _ _ D5 Wg.
 have [Wi Vi]:=select64 _ _ _ _ D4 (W.width snap _ _ W1) Wh.
 have [Wj Vj]:=alias _ _ D3 Wi.
 have [Wk Vk]:=clip64 _ _ D2.
 have [_ Vl]:=alias _ _ D1 Wk.
 rewrite Vl Vk Vj Vi XL Vh Vg Vf Ve Vd Vc Vb Va /value /special_active /normal_data.
 by case: (enabled s (is64 p)); case: (enabled s (mepc p)); case: (enabled s (ialign p));
    case: (enabled s (implemented p)); rewrite !trim.
Qed.
End Runtime.
End CSRPrefix.
