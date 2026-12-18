From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot
 RFPortJointSignature RFPortJointNonwriter RFPortJointImmOther
 RFPortJointSignatureMask RFPortJointNonwriterMask RFPortJointImmOtherMask RFPortJointWriterDefined.
Module MemoryLaneDecode.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 RFJointSignature RFJointSignatureMask.
(* Loads and stores have distinct decode masks even for compressed accesses.
   This table is deliberately independent of the writeback destination. *)
Definition access:=[::52573%num;53286%num;56287%num;57044%num;58815%num;62106%num;62369%num;62631%num;
 52876%num;53552%num;56615%num;57309%num;59078%num;59479%num;62891%num;63291%num;63691%num;64094%num;64497%num].
Definition other:=[::53958%num;59878%num;59887%num;45115%num;45344%num;
 30588%num;28418%num;26247%num;24051%num;21887%num;19553%num;
 64884%num;64910%num;64936%num;64962%num;64988%num;65014%num;65038%num;65191%num].
Definition book:=List.app columns (List.app RFJointNonwriter.others RFJointImmOther.others).
Definition relevant:=filter (fun k=>gate k \in access ++ other) book.
Definition conflict a b := (gate a==gate b) ||
 (andB (padded (literal a)) (padded (pattern_bits b)) !=
  andB (padded (literal b)) (padded (pattern_bits a))).
Definition admissible a:=(size (padded (pattern_bits a))==32) &&
 (if gate a \in access then (~~pattern a (from_nat 32 19)) && all (conflict a) relevant else true).
Lemma certificate:all (fun i=>i \in map gate relevant) (access++other) /\
 all admissible relevant /\ all (fun i=>i \notin access) other /\
 all (fun i=>i \in map snd RFJointWriterDefined.stages) access.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp
 access other columns RFJointNonwriter.others RFJointImmOther.others.
Section Snapshot.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma decoded q : q \in access++other -> is_zero (Store.acc q s)=false ->
 exists a,List.In a relevant /\ q=gate a /\ pattern a (Store.acc 19145%num s).
Proof.
 move=> M On. have P:=elimT allP (proj1 certificate) q M.
 have [a [E A]]:=proj1 (List.in_map_iff gate relevant q) (N.mem_to_list_in _ _ P).
 subst q. exists a. split;first exact A. split;first reflexivity.
 have Member:List.In a book.
 { move:A. rewrite /relevant. generalize book.
   elim=> [|k ls IH];first by [].
   cbn [filter]. case:(gate k \in access ++ other).
   - by move=> [Eq|In]; [left|right;apply IH].
   by move=> In;right;apply IH. }
 unfold book in Member. case:(List.in_app_or _ _ _ Member)=>[W|Tail];first exact (RFJointSignatureMask.from_gate snap _ W On).
 case:(List.in_app_or _ _ _ Tail)=>[B|I];first exact (RFJointNonwriterMask.from_gate snap _ B On).
 rewrite (eqP (N.all_list_member _ _ _ _ RFJointImmOtherMask.direct I))
   (RFJointImmOtherMask.compare snap _ I) in On.
 case D:(pattern a (Store.acc 19145%num s));first reflexivity.
 by rewrite D in On.
Qed.
Theorem unique g : g \in access -> is_zero (Store.acc g s)=false ->
 Store.acc 19145%num s<>from_nat 32 19 /\
 (forall q,q \in access -> is_zero (Store.acc q s)=false -> g=q) /\
 (forall q,q \in other -> is_zero (Store.acc q s)=true).
Proof.
 move=> M On.
 have K:g \in access++other by rewrite mem_cat M.
 have [a [A [E P]]]:=decoded _ K On.
 have /andP[/eqP W T]:=N.all_list_member _ _ _ _ (proj1 (proj2 certificate)) A.
 rewrite -E M in T. have /andP[Nonop All]:=T.
 have Eq q (Q:q \in access++other) (U:is_zero (Store.acc q s)=false):g=q.
 { have [b [B [D Y]]]:=decoded q Q U.
   have /andP[/eqP Z _]:=N.all_list_member _ _ _ _ (proj1 (proj2 certificate)) B.
   have /orP[/eqP H|Bad]:=N.all_list_member _ _ _ _ All B;first by rewrite E D H.
   have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _ W Z Bad P.
   by exfalso;apply (elimT negP No). }
 split;first by move=> Word;rewrite Word (negbTE Nonop) in P.
 split.
 - move=> q Q. apply (Eq q). by rewrite mem_cat Q.
 move=> q Q. case U:(is_zero (Store.acc q s));first reflexivity.
 have G:=Eq q ltac:(by rewrite mem_cat Q orbT) U.
 have NQ:=elimT allP (proj1 (proj2 (proj2 certificate))) _ Q.
 by rewrite -G M in NQ.
Qed.
End Snapshot.
Print Assumptions unique.
End MemoryLaneDecode.
