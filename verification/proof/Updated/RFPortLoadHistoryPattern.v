From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CheckerRows CSRPortPriority CSRPortDecoderTable RFPortLoadReference.
Module RFLoadPattern.
Import CSRPortPriority.CSRPortPriority.
(* The existing CSR decoder priority proof uses fixed 0x707f.
   Only the instruction mask changes for compressed loads. *)
Section Mask.
Variable mask64:bits.
Hypothesis SizeMask:size mask64=64.
Definition exact_match target r := (mask64 == padded 64 (mask r)) && (target == padded 64 (tag r)).
Definition conflict target r := andB target (padded 64 (mask r)) != andB (padded 64 (tag r)) mask64.

Fixpoint evaluate target last (xs:seq row) : option bits :=
 if xs is r::tail then
 if bounded r then
 if exact_match target r then Some (low (width last xs) (padded (width last xs) (payload r)))
 else if conflict target r then
    if evaluate target last tail is Some t then Some (low (width last xs) (zext (width last xs - width last tail) t)) else None
 else None else None else None.
Section Proofs.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T) (last:footer).
Hypothesis Word : TE.vtyp src te = Fuint 64.
Theorem priority xs target word :
 equations choices phase s te src last xs -> target = low 64 (andB (Store.acc src s) mask64) ->
 evaluate target last xs = Some word -> Store.acc (root last xs) s = word.
Proof.
 move=> H Pattern. elim: xs H word => [|r tail IH] H word //.
 cbn [evaluate]. case Bound:(bounded r); last discriminate.
 have T:=tested choices phase s te src last Word _ _ H Bound. have V:=select choices phase s te src last _ _ H. rewrite T in V.
 case Hit:(exact_match target r).
 - move/andP:Hit=>[/eqP Mask /eqP Tag]. unfold padded in Mask,Tag,V. rewrite -Tag -Mask -Pattern eqxx in V.
   move=> Eq. exact (Logic.eq_trans V (congr1 (fun t => odflt word t) Eq)).
 case Bad:(conflict target r); last discriminate.
 have /andP[M _]:=Bound. have Size:size (padded 64 (mask r)) = 64 by rewrite /padded size_zext addnC subnK.
 have Miss:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 64 (Store.acc src s)
   mask64 (padded 64 (mask r)) target (padded 64 (tag r)) SizeMask Size Bad (introT eqP Pattern).
 rewrite (negbTE Miss) in V.
 case Eval:(evaluate target last tail)=>[v|]; last discriminate.
 rewrite (IH (rest choices phase s te src last _ _ H) v Eval) in V.
 move=> Eq. exact (Logic.eq_trans V (congr1 (fun t => odflt word t) Eq)).
Qed.
End Proofs.
End Mask.
Import ReferenceLoads CSRPortDecoderTable.CSRPortDecoderTable.
Definition mask_for op := from_nat 64
 (match op with CLW|CLD|CLWSP|CLDSP=>14*4096+3|_=>28799 end).
(* ReferenceLoads constructors name frozen row identifiers. The emitted
   regular and stack compression labels are reversed in that table.
   Resolve the architecture name before decoding the instruction. *)
Definition architecture row := match row with
 | CLW=>CLWSP | CLWSP=>CLW | CLD=>CLDSP | CLDSP=>CLD | _=>row end.
Definition code op := from_nat 64
 (match architecture op with CLW=>4*4096 | CLD=>6*4096 | CLWSP=>4*4096+2 | CLDSP=>6*4096+2
 | _=>3+4096*ReferenceLoads.tag op end).
Definition pattern op word := code op = low 64 (andB word (mask_for op)).
Definition result k op := match k with
 | Kind=>from_nat 4 4 | FU=>from_nat 3 1 | Function=>from_nat 7 (ReferenceLoads.tag op) end.
Lemma verified p k op :
 evaluate (mask_for op) (code op) (bottom p k) (program p k) = Some (result k op).
Proof. destruct p,k,op;vm_compute;reflexivity. Qed.
Import CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp program bottom positions.
Theorem selected {choices phase states state te} (snap:S.snapshot choices phase states state te) p k op :
 pattern op (Store.acc (src p) (C.current_values state)) ->
 Store.acc (root (bottom p k) (program p k)) (C.current_values state) = result k op.
Proof.
 move=> H.
 refine (priority (mask_for op) (size_from_nat _ _) choices phase _ te (src p) (bottom p k)
    (wire snap _ _ (wires p)) (program p k) _ _ _ H (verified p k op)).
 move=> d e M. exact (S.nodes snap _ _ (member _ _ _ M)).
Qed.
Print Assumptions selected.
End RFLoadPattern.
