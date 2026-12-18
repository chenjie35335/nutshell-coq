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
Module CSRDUT.
Import CSRRead.
Record row := R { tag:bits; decision:id; root:id; one:id; product:id; raw:id; mask:field }.
Definition code r := target (tag r).
Definition rw r := if (raw r == 79353%num) || (raw r == 79408%num) then 12 else 64.
Definition pw r := if raw r == 79408%num then 12 else 64.
Definition start (xs:seq row) := if xs is r::_ then Some (root r) else None.
Definition link r rest := if start rest is Some x then hit (root r) (bin Bor (ref x) (ref (one r)))
 else (root r == one r) && (pw r == 64).
Fixpoint bound adr xs :=
 if xs is r::rs then
 ((((branch adr (tag r) (decision r) &&
  hit (product r) (bin Band (ref (raw r)) (body (mask r)))) &&
  hit (one r) (gate (ref (decision r)) (body (Wire (product r))) (mux_rhs None))) &&
  link r rs) && bound adr rs) else true.
Fixpoint lookup (a:bits) xs :=
 if xs is r::rs then if a == code r then Some r else lookup a rs else None.
Definition mw f := if f is Lit w _ then w else 64.
Definition adequate te r := TE.vtyp (raw r) te=Fuint (rw r) /\ E.type_of_fexpr (body (mask r)) te=Fuint (mw (mask r)) /\ maxn (rw r) (mw (mask r))=pw r.
Definition visible s r := zext (pw r-mw (mask r)) (field_val s (mask r)).
Definition source s r := zext (pw r-rw r) (Store.acc (raw r) s).
Definition portion s r := low (pw r) (andB (source s r) (visible s r)).
Definition projection s r := zext (64-pw r) (portion s r).
Lemma psize s r : size(projection s r) = 64.
Proof. rewrite /projection /portion size_zext size_low /pw. by case: (_ == _). Qed.
Definition pick s y := if y is Some r then projection s r else zeros64.
Lemma absent a xs : a \notin map code xs -> lookup a xs=None.
Proof. induction xs as [|r rs IH]; first reflexivity. rewrite in_cons negb_or. move/andP=>[/negPf A B]. by rewrite /= A IH. Qed.
Lemma pick_size s o : size (pick s o) = 64.
Proof. case:o=>[r|]; last reflexivity. apply psize. Qed.
Lemma trim x : size x = 64 -> low 64 x=x.
Proof. rewrite -T.fit_uint_low. apply T.fit_at_width. Qed.
Lemma merge s a r rs : code r \notin map code rs ->
 low 64 (orB (pick s (lookup a rs)) (if a==code r then projection s r else zeros64))=
 pick s (lookup a (r::rs)).
Proof.
 move=> H. cbn [lookup]. case E0:(a==code r).
 - move/eqP:E0=>->. rewrite (absent _ _ H).
   have Size:size(projection s r) = 64 by apply psize.
   change (low 64 (orB (zeros 64) (projection s r))=projection s r).
   by rewrite -{2}Size or0B (trim _ Size).
 - have Size:=pick_size s (lookup a rs).
   by rewrite /zeros64 -{2}Size orB0 (trim _ Size).
Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma masked r : hit (product r) (bin Band (ref (raw r)) (body (mask r))) ->
 adequate te r -> TE.vtyp (product r) te=Fuint (pw r) /\ Store.acc (product r) s=portion s r.
Proof.
 move=> H [A [B Le]].
 have Free:T.F.invalid_free (bin Band (ref (raw r)) (body (mask r)))=true by case:(mask r).
 have [Ty V]:=read snap _ _ H Free.
 rewrite -Ty /bin LoExpressionFacts.value_binary T.value_ref value_field in V.
 unfold shape in *. change (E.type_of_fexpr (ref (raw r)) te=Fuint (rw r)) in A.
 rewrite A B in V.
 have W:TE.vtyp (product r) te=Fuint (pw r).
 { cbn [bin ref E.type_of_fexpr] in Ty. unfold ref in A. cbn [E.type_of_fexpr] in A.
   rewrite A B Le in Ty. exact Ty. }
 split; first exact W. rewrite W T.fit_uint_low in V.
 cbn [E.ebinop_op] in V. rewrite Le in V. exact V.
Qed.
Lemma permit r :
 hit (one r) (gate (ref (decision r)) (body (Wire (product r))) (mux_rhs None)) ->
 TE.vtyp (product r) te=Fuint (pw r) -> Store.acc (product r) s=portion s r ->
 TE.vtyp (one r) te=Fuint (pw r) /\ zext (64-pw r) (Store.acc (one r) s)=
 (if enabled s (decision r) then projection s r else zeros64).
Proof.
 move=> H A D.
 have [Ty V]:=read snap _ _ H Logic.eq_refl.
 rewrite -Ty /gate T.value_mux /body !T.value_ref in V.
 cbn [gate body ref E.type_of_fexpr mux_rhs blank num] in Ty, V.
 rewrite A in Ty V. cbn beta iota in Ty,V.
 have W:TE.vtyp (one r) te=Fuint (pw r) by unfold pw in Ty |- *; case: (_ == _) in Ty *; exact Ty.
 rewrite W T.fit_uint_low D in V.
 rewrite V /projection /portion /enabled. unfold pw in W |- *.
 case X:(raw r==79408%num) in W *; split; try exact W;
 case Y:(~~ is_zero (Store.acc (decision r) s)); try reflexivity;
 rewrite ?(Nat.max_l 64 1 ltac:(lia)) ?(Nat.max_l 12 1 ltac:(lia)) ?subnn ?zext0 -!T.fit_uint_low T.fit_idempotent; reflexivity.
Qed.
Lemma joined r rs : link r rs -> TE.vtyp (one r) te=Fuint (pw r) -> trailing te (start rs) ->
 size (zext (64-pw r) (Store.acc (one r) s)) = 64 ->
 shape te (root r) /\ Store.acc (root r) s =
 low 64 (orB (arm_val s (start rs)) (zext (64-pw r) (Store.acc (one r) s))).
Proof.
 unfold link. destruct (start rs) as [x|].
 - move=> H A B _. have [W V]:=read snap _ _ H Logic.eq_refl.
   unfold trailing,shape in B. rewrite -W /bin LoExpressionFacts.value_binary !T.value_ref in V.
   cbn [bin ref E.type_of_fexpr] in W, V. rewrite A B in W V.
   have Le:pw r<=64 by rewrite /pw; case: (_ == _).
   rewrite (maxn_idPl Le) in W. split; first exact W.
   rewrite V W T.fit_uint_low. cbn [E.ebinop_op]. by rewrite (maxn_idPl Le) subnn zext0.
 - move/andP=> [/eqP -> /eqP ->] A _ Size. split; first exact A.
   rewrite subnn zext0 in Size *. change (Store.acc (one r) s=low 64 (orB (zeros 64) (Store.acc (one r) s))).
   by rewrite -{2}Size or0B (trim _ Size).
Qed.
Theorem decode adr xs :
 TE.vtyp adr te=Fuint 12 -> size (Store.acc adr s) = 12 ->
 bound adr xs -> List.Forall (adequate te) xs -> uniq (map code xs) ->
 trailing te (start xs) /\ arm_val s (start xs)=pick s (lookup (Store.acc adr s) xs).
Proof.
 move=> A B. induction xs as [|r rs IH]; first by split.
 cbn [bound]. move/andP=> [/andP [/andP [/andP [Eq Prod] Gate] Link] Tail] Types.
 cbn [map uniq]. move/andP=> [Fresh Rest].
 have [W Data]:=IH Tail (List.Forall_inv_tail Types) Rest.
 have [WP VP]:=masked _ Prod (List.Forall_inv Types).
 have [WG VG]:=permit _ Gate WP VP.
 have Size:size(zext (64-pw r) (Store.acc (one r) s)) = 64 by rewrite VG; case: (enabled _ _); [apply psize|reflexivity].
 have [WW D]:=joined _ _ Link WG W Size.
 split; first exact WW.
 change (Store.acc (root r) s=pick s (lookup (Store.acc adr s) (r::rs))).
 rewrite D Data VG (cmp snap _ _ _ Eq A B).
 exact (merge s (Store.acc adr s) r rs Fresh).
Qed.
End Runtime.
End CSRDUT.
