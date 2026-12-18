From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPriority.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 RFPortJointWBEvaluate RFPortJointCompressedTable RFPortJointCompressedRFTable RFPortJointCRightTable
 MemoryPayloadTable CSRPortDecoderTable.
Module MemoryPayloadFooter.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 DecoderMaskSemantics.DecoderMaskSemantics CSRPortPriority.CSRPortPriority RFJointWBEvaluate.
Definition m:=from_nat 16 57347.
Definition t:=from_nat 16 57346.
Definition condition_id (p:bool):=if p then 85989%num else 84604%num.
Definition cut (p:bool):=if p then 86086%num else 84701%num.
Definition src (p:bool):=if p then 83858%num else 83813%num.
Definition tail p:=[::@Snode VarOrder.T (cut p) (@Eprim_binop VarOrder.T Band (ref (src p)) (lit m));
 @Snode VarOrder.T (condition_id p) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit t) (ref (cut p)))].
Definition ids (p:bool):=if p then [::11028;11029] else [::12575;12576].
Lemma locations p: CheckerWiring.select (ids p)=tail p.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma bounds p:all (fun i=>i<size lo_module_0_stmts) (ids p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp S.table.
Lemma include_td p st:List.In st (tail p) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations p). apply (selected_nth_member (@Sskip VarOrder.T) _ (ids p)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds p) M).
Qed.
Definition maskref:=padded 64 m.
Definition targetref:=padded 64 t.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variable p:bool.
Hypothesis Enc:targetref=low 64 (andB (Store.acc (src p) s) maskref).
Lemma flag: ~~is_zero (Store.acc (condition_id p) s).
Proof.
 have Word:TE.vtyp (src p) te=Fuint 64:=wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires p).
 have H d e (In:List.In (@Snode VarOrder.T d e) (tail p)):=S.nodes snap _ _ (include_td _ _ In).
 have [Ty Eq]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (Logic.eq_refl true:size m<=64) Logic.eq_refl Word
   (H (cut p) (@Eprim_binop VarOrder.T Band (ref (src p)) (lit m)) ltac:(by left)).
 rewrite fit_uint_low in Eq. have Len:size (Store.acc (cut p) s)=64 by rewrite Eq size_low.
 have E:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (Logic.eq_refl true:size t<=64) Logic.eq_refl Len Ty
  (H (condition_id p) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit t) (ref (cut p))) ltac:(right;by left)).
 unfold targetref,maskref,padded in Enc.
 by rewrite E Eq -Enc eqxx.
Qed.
Fixpoint reaches last (xs:seq row) : option bits :=
 if xs is r::more then
 if bounded r then
 if apart maskref targetref r then
    if reaches last more is Some v then Some (low (width last xs) (zext (width last xs - width last more) v)) else None
 else None else None else Some (low (width last xs) (padded (width last xs) (left last))).
Theorem traverse last xs word:
 condition last=condition_id p ->
 equations choices phase s te (src p) last xs ->
 reaches last xs=Some word -> Store.acc (root last xs) s = word.
Proof.
 move=> Cond H. elim: xs H word => [|r more IH] H word.
 - have [_ E]:=node_legacy _ _ _ _ _ _ _ (H (final last)
      (@Emux VarOrder.T (ref (condition last)) (lit (left last)) (lit (right last))) ltac:(by left)) Logic.eq_refl.
   unfold ref,lit in E. rewrite value_mux value_ref !value_literal in E.
   cbn [L.type_of_fexpr] in E. rewrite Cond flag fit_uint_low in E.
   cbn [reaches root width]. rewrite E !maximum /padded !subnn !zext0. move=> Eq. exact (congr1 (fun t => odflt word t) Eq).
 cbn [reaches]. case Bound:(bounded r);last discriminate.
 case Bad:(apart maskref targetref r);last discriminate.
 have Word:TE.vtyp (src p) te=Fuint 64:=wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires p).
 have T:=tested choices phase s te (src p) last Word _ _ H Bound.
 have V:=select choices phase s te (src p) last _ _ H. rewrite T in V.
 have /andP[M _]:=Bound. have Size:size (padded 64 (mask r)) = 64 by rewrite /padded size_zext addnC subnK.
 have Miss:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 64 (Store.acc (src p) s)
  maskref (padded 64 (mask r)) targetref (padded 64 (tag r)) (Logic.eq_refl 64) Size Bad (introT eqP Enc).
 rewrite (negbTE Miss) in V.
 case Eval:(reaches last more)=>[v|];last discriminate.
 rewrite (IH (rest choices phase s te (src p) last _ _ H) v Eval) in V.
 move=> Eq. exact (Logic.eq_trans V (congr1 (fun t => odflt word t) Eq)).
Qed.
End Run.
Section Output.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem immediate p:
 targetref=low 64 (andB (Store.acc (src p) s) maskref) ->
 Store.acc (MemoryPayloadTable.dest0 p) s=from_nat 5 3.
Proof.
 case:p=> E.
 - change (Store.acc 85546%num s=from_nat 5 3).
   rewrite -RFJointCompressedTable.output.
   refine (traverse snap true E RFJointCompressedTable.bottom RFJointCompressedTable.table (from_nat 5 3) Logic.eq_refl _ ltac:(vm_compute;reflexivity)).
   move=> d e M. exact (S.nodes snap _ _ (RFJointCompressedTable.member _ M)).
 change (Store.acc 84161%num s=from_nat 5 3).
 rewrite -MemoryPayloadLowerTable.output.
 refine (traverse snap false E MemoryPayloadLowerTable.bottom MemoryPayloadLowerTable.table (from_nat 5 3) Logic.eq_refl _ ltac:(vm_compute;reflexivity)).
 move=> d e M. exact (S.nodes snap _ _ (MemoryPayloadLowerTable.member _ M)).
Qed.
Theorem base:
 targetref=low 64 (andB (Store.acc (src true) s) maskref) ->
 Store.acc 85831%num s=from_nat 4 9.
Proof.
 move=> E. rewrite -RFJointCompressedRFTable.output.
 refine (traverse snap true E RFJointCompressedRFTable.bottom RFJointCompressedRFTable.table (from_nat 4 9) Logic.eq_refl _ ltac:(vm_compute;reflexivity)).
 move=> d e M. exact (S.nodes snap _ _ (RFJointCompressedRFTable.member _ M)).
Qed.
Theorem payload_port:
 targetref=low 64 (andB (Store.acc (src true) s) maskref) ->
 Store.acc 85800%num s=from_nat 3 5.
Proof.
 move=> E. rewrite -RFJointCRightTable.output.
 refine (traverse snap true E RFJointCRightTable.bottom RFJointCRightTable.table (from_nat 3 5) Logic.eq_refl _ ltac:(vm_compute;reflexivity)).
 move=> d e M. exact (S.nodes snap _ _ (RFJointCRightTable.member _ M)).
Qed.
End Output.
Definition audit:=(@immediate,@base,@payload_port).
Print Assumptions audit.
End MemoryPayloadFooter.
