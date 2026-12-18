From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 RFPortJointSignature RFPortJointSignatureMask
 CSRPortPriority CSRPortDecoderPaths CSRPortDecoderTable CSRPortDecoderFault
 CSRPortQueueRead CSRPortQueuePush CSRPortDecoderOverride CSRPortInverseOverride.
From NutProof Require Import DecoderMaskProjection.
From NutFixed Require Import CSRPortPriority CSRPortDecoderTable CSRPortDecoderOverride CSRPortInverseOverride
 CSRPortAtomInverse CSRPortAtomTable CSRPortOpcode CSRPortQueuePush CSRPortDecoderPaths
 RFPortJointNonwriter RFPortJointNonwriterMask RFPortJointImmOther RFPortJointImmOtherMask.
Import CheckerRows.CheckerRows.
Module MemoryWidthStoreInverse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPriority.CSRPortPriority.
(* The two priority trees are inverted in lockstep. Stores have eight
   reference rows, including SP-relative compressed operations without rd. *)
Definition stores:=[::52573%num;53286%num;56287%num;57044%num;58815%num;62106%num;62369%num;62631%num].
Definition rows:=filter (fun k=>RFJointSignature.gate k \in stores)
 (List.app RFJointNonwriter.others RFJointImmOther.others).
Definition code k:=let g:=RFJointSignature.gate k in
 from_nat 7 (if g==62631%num then 8 else if g==62369%num then 9
   else if g \in [::56287%num;57044%num;62106%num] then 10 else 11).
Definition read_tag f := (extract 3 3 f == [::true]) && ~~nth false f 5.
Definition decoded word f := exists k,List.In k rows /\
 RFJointSignatureMask.pattern k (low 32 word) /\ low 7 f=code k.
Definition leaf_ok r f := bounded r && has (fun k=>
 ((RFJointSignatureMask.padded (RFJointSignature.literal k)==low 32 (padded 64 (tag r))) &&
 (RFJointSignatureMask.padded (RFJointSignature.pattern_bits k)==low 32 (padded 64 (mask r)))) &&
 (low 7 f==code k)) rows.
Lemma pick {A:Type} (p:A->bool) (xs:seq A):has p xs->exists k,List.In k xs /\ p k.
Proof.
 elim:xs=>[|x tail IH] //=. move/orP=>[M|N].
 - exists x;split;[by left|exact M].
 have [k [In E]]:=IH N. exists k;split;[by right|exact E].
Qed.
Lemma direct:all (fun k=>(RFJointSignature.gate k==RFJointSignature.cmp k) &&
 (RFJointSignature.gate k \in stores)) rows.
Proof. vm_compute;reflexivity. Qed.
Lemma reference {choices phase states state te} (snap:S.snapshot choices phase states state te) k:
 List.In k rows -> Store.acc (RFJointSignature.gate k) (C.current_values state)=
 [::RFJointSignatureMask.pattern k (Store.acc 19145%num (C.current_values state))].
Proof.
 move=> M. have /andP[/eqP A _]:=N.all_list_member _ _ _ _ direct M.
 rewrite A. have K:List.In k (List.app RFJointNonwriter.others RFJointImmOther.others).
 { move:M. unfold rows. generalize (List.app RFJointNonwriter.others RFJointImmOther.others).
   elim=>[|x tail IH];first by [].
   cbn [filter]. case:(RFJointSignature.gate x \in stores).
   - by move=> [Eq|In]; [left|right;apply IH].
   by move=> In;right;apply IH. }
 case:(List.in_app_or _ _ _ K)=>[U|V].
 - exact (RFJointNonwriterMask.compare snap _ U).
 exact (RFJointImmOtherMask.compare snap _ V).
Qed.
Definition extend n m x := low n (zext (n-m) x).
Definition wins u (n:nat) f := (low 3 u == from_nat 3 1) && read_tag (low 7 f).
Fixpoint checked a b us fs :=
 match us,fs with
 | [::],[::] =>
   let n:=width b [::] in
   (condition a == condition b) && (width a [::] == 3) &&
   ~~wins (low 3 (padded 3 (left a))) n (low n (padded n (left b))) &&
   ~~wins (low 3 (padded 3 (right a))) n (low n (padded n (right b)))
 | u::tail, f::rest =>
   let n:=width b fs in let m:=width b rest in
   (test u == test f) && (width a us == 3) && (width a tail == 3) &&
   (extend n m (zeros m) == zeros n) &&
   (wins (low 3 (padded 3 (payload u))) n (low n (padded n (payload f))) ==> leaf_ok u (low n (padded n (payload f)))) &&
   checked a b tail rest
 | _,_=>false
 end.
Lemma low_zext_any n padding word : low n(zext padding word)=low n word.
Proof.
 elim:n word=>[word|n IH word]; first by rewrite !low0.
 destruct word as [|bit tail].
 - by rewrite zext_nil low_zeros low_nil.
 - by rewrite zext_cons !low_cons IH.
Qed.
Lemma padded_size width source_width word :
 source_width<=width -> size word=source_width -> size(zext(width-source_width)word)=width.
Proof. intros Bound Size. rewrite size_zext Size. exact (subnKC Bound). Qed.
Lemma extend7 n m f: m<=n -> size f=m -> low 7 (extend n m f)=low 7 f.
Proof.
 move=> Bound Size. have Size':=padded_size _ _ _ Bound Size.
 unfold extend. rewrite -{1}Size' low_size. exact (low_zext_any _ _ _).
Qed.
Section Runtime.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T).
Hypothesis Word:TE.vtyp src te=Fuint 64.
Lemma bottom b: equations choices phase s te src b [::] ->
 Store.acc (final b) s =
 low (width b [::]) (if ~~is_zero (Store.acc (condition b) s)
   then padded (width b [::]) (left b) else padded (width b [::]) (right b)).
Proof. exact (CSRPortAtomInverse.CSRPortAtomInverse.bottom choices phase s te src b). Qed.
Lemma size_at b fs:equations choices phase s te src b fs ->
 size (Store.acc (root b fs) s)=width b fs.
Proof.
 case:fs=>[|f rest'] E.
 - change (size (Store.acc (final b) s)=width b [::]). by rewrite (bottom b E) size_low.
 - change (size (Store.acc (dest f) s)=width b (f::rest')).
   by rewrite (select choices phase s te src b f rest' E) size_low.
Qed.
Lemma recover a u f tail b rest':
 equations choices phase s te src a (u::tail) ->
 ~~is_zero (Store.acc (test u) s) ->
 leaf_ok u (low (width b (f::rest')) (padded (width b (f::rest')) (payload f))) ->
 decoded (Store.acc src s) (low (width b (f::rest')) (padded (width b (f::rest')) (payload f))).
Proof.
 move=> E Hit /andP[B Found].
 have [op [Member /andP[/andP[/eqP Lit /eqP Mask] /eqP Tag]]]:=pick _ _ Found.
 have T:=tested choices phase s te src a Word u tail E B.
 have Match:=eqP (Logic.eq_trans (Logic.eq_sym T) Hit).
 exists op. split;first exact Member. split;last exact Tag.
 rewrite /RFJointSignatureMask.pattern Lit Mask Match (low_low _ (Logic.eq_refl true:32<=64)).
 by rewrite -DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ (leqnn 32)) eqxx.
Qed.
Theorem reverse a b us fs :
 equations choices phase s te src a us ->
 equations choices phase s te src b fs ->
 checked a b us fs ->
 wins (Store.acc (root a us) s) (width b fs) (Store.acc (root b fs) s) ->
 decoded (Store.acc src s) (Store.acc (root b fs) s).
Proof.
 elim:us fs=>[|u tail IH] [|f rest'] U F //.
 - move/andP=>[/andP[/andP[/eqP P /eqP Q] A] B].
   cbn [root]. rewrite (bottom a U) (bottom b F) -P Q.
   case:(~~ is_zero (Store.acc (condition a) s));[by rewrite (negbTE A)|by rewrite (negbTE B)].
 - move/andP=>[/andP[/andP[/andP[/andP[/eqP Test /eqP W] /eqP Len] /eqP Z] /implyP Pack] OK].
   have A:=select choices phase s te src a u tail U.
   have B:=select choices phase s te src b f rest' F.
   rewrite W Len subnn zext0 in A. rewrite -Test in B.
   cbn [root]. rewrite A B. case Hit:(~~is_zero (Store.acc (test u) s)).
   + move=> H. exact (recover a u f tail b rest' U Hit (Pack H)).
   + have Rest:=CSRPortPriority.CSRPortPriority.rest choices phase s te src b _ _ F.
     have Same:=extend7 (width b (f::rest')) (width b rest') (Store.acc (root b rest') s)
       (leq_maxr _ _) (size_at b rest' Rest).
     unfold extend in Same. unfold wins,decoded. rewrite Same. move/andP=>[/eqP Unit NZ].
     have R:=IH rest' (CSRPortPriority.CSRPortPriority.rest choices phase s te src a _ _ U)
       (CSRPortPriority.CSRPortPriority.rest choices phase s te src b _ _ F) OK.
     apply R. apply/andP. split.
     * apply/eqP. by rewrite (low_low _ (leqnn 3)) in Unit.
     * exact NZ.
Qed.
End Runtime.
Import CSRPortDecoderTable.CSRPortDecoderTable.
Lemma pair p:checked (CSRPortDecoderTable.CSRPortDecoderTable.bottom p FU) (CSRPortDecoderTable.CSRPortDecoderTable.bottom p Function) (program p FU) (program p Function).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table TE.vtyp program.
Theorem invert {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 let s:=C.current_values state in
 low 3 (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.ubase p) s)=from_nat 3 1 ->
 read_tag (low 7 (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.fbase p) s)) ->
 decoded (Store.acc (src p) s) (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.fbase p) s).
Proof.
 move=> s U F.
 have E k:equations choices phase s te (src p) (CSRPortDecoderTable.CSRPortDecoderTable.bottom p k) (program p k).
 { move=> d e M. exact (S.nodes snap _ _ (member _ _ _ M)). }
 have R:=reverse choices phase s te (src p) (wire snap _ _ (wires p)) _ _ _ _ (E FU) (E Function) (pair p).
 rewrite /wins (CSRPortAtomTable.CSRPortAtomTable.unit_at p) (CSRPortAtomTable.CSRPortAtomTable.function_at p) U eqxx in R.
 exact (R F).
Qed.
Print Assumptions invert.
End MemoryWidthStoreInverse.

Module MemoryWidthStoreOverride.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderFault.CSRPortDecoderFault CSRPortDecoderOverride.CSRPortDecoderOverride.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem classified p :
 C.fit (Fuint 3) (decoded FunctionalUnit p s) = from_nat 3 1 ->
 MemoryWidthStoreInverse.read_tag (C.fit (Fuint 7) (decoded Op p s)) ->
 is_zero (Store.acc (fctl p) s)=true /\
 MemoryWidthStoreInverse.decoded (Store.acc (word p) s) (C.fit (Fuint 7) (decoded Op p s)).
Proof.
 move=> OpUnit Nonzero.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0,E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E0,E1,E2,E3,E4.
 rewrite TU in T1,E1. rewrite TF in T2,E2. rewrite TK in E0.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 have Unit:Store.acc (unit p) s = from_nat 3 1.
 { rewrite (unit_value snap) in OpUnit.
   change (C.fit (Fuint 3) (C.fit (Fuint 3) (Store.acc (unit p) s)) = from_nat 3 1) in OpUnit.
   rewrite E1 !fitted_twice in OpUnit. exact (Logic.eq_trans E1 OpUnit). }
 rewrite Unit in E3. change (Store.acc (alu p) s = [::false]) in E3.

 have Sync:is_zero (Store.acc (uctl p) s)=true.
 { case Flag:(is_zero (Store.acc (uctl p) s));first reflexivity.
   rewrite E1 Flag in Unit. discriminate. }
 have Normal:is_zero (Store.acc (fctl p) s)=true.
 { change (is_zero (Store.acc (CSRPortInverseOverride.CSRPortInverseOverride.uflag p) s)=true) in Sync.
   rewrite (CSRPortInverseOverride.CSRPortInverseOverride.twins snap p) in Sync. exact Sync. }
 split;first exact Normal.
 have Base:low 3 (Store.acc (ubase p) s)=from_nat 3 1 by rewrite E1 Sync zext0 fit_uint_low in Unit.
 have Value:C.fit (Fuint 7) (decoded Op p s)=low 7 (Store.acc (fbase p) s).
 { rewrite (function_value snap) E4 E3 E2 Normal.
   change (C.fit (Fuint 7) (C.fit (Fuint 7)
    (C.fit (Fuint 7) (zext 0 (C.fit (Fuint 7) (zext 0 (Store.acc (fbase p) s))))))=low 7 (Store.acc (fbase p) s)).
   by rewrite !zext0 !fitted_twice fit_uint_low. }
 rewrite Value in Nonzero |- *.
 have [k [Member [Hit Tag]]]:=MemoryWidthStoreInverse.invert snap p Base Nonzero.
 exists k. split;first exact Member. split;first exact Hit. by rewrite (low_low _ (leqnn 7)).
Qed.
End Runtime.
Print Assumptions classified.
End MemoryWidthStoreOverride.
