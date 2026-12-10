From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require DUTClassMaskConditions DUTMemoryFunctionSelection ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion.
Module DUTIMNormalFU3Tables.
Module B:=DUTClassMaskConditions.DUTClassMaskConditions.
Module T:=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module R:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module RB:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Definition mask64 e:=zext(64-B.mask_width e)(B.mask_word e).
Definition literal64 e:=zext(64-B.literal_width e)(B.literal_word e).
Definition non_system_rows:=filter(fun r=>(RB.class_id r!=30276%num)&&(RB.class_id r!=30289%num))G.im_rows.
Definition fu3_guards:=map T.guard(filter(fun r=>match T.kind r with T.FU3=>true|_=>false end)T.table).
Definition non3_guards:=map T.guard(filter(fun r=>match T.kind r with T.FU3=>false|_=>true end)T.table).
Definition fu3_entries:=filter(fun e=>B.condition_node e\in fu3_guards)(B.entries false).
Definition same_mask r e:=(R.mask32 r==low 32(mask64 e))&&(R.literal32 r==low 32(literal64 e)).
Lemma coverage:all(fun r=>has(fun e=>same_mask r e&&(B.condition_node e\in non3_guards))(B.entries false))non_system_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fu3_disjoint:all(fun r=>all(fun e=>andB(R.literal32 r)(low 32(mask64 e))!=andB(low 32(literal64 e))(R.mask32 r))fu3_entries)non_system_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma padding:all(fun e=>(mask64 e==low 32(mask64 e)++zeros 32)&&(literal64 e==low 32(literal64 e)++zeros 32))(B.entries false)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fu3_entry_coverage:all(fun guard=>has(fun e=>B.condition_node e==guard)fu3_entries)fu3_guards=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_default_fu3 rows store:
 (forall r,List.In r rows ->T.kind r=T.FU3 ->is_zero(Store.acc(T.guard r)store)=true) ->
 (exists r,List.In r rows /\T.kind r<>T.FU3 /\is_zero(Store.acc(T.guard r)store)=false) ->
 T.fu_fold rows store<>from_nat 3 3.
Proof.
 elim:rows=>[|head tail IH]Disabled Witness;first by destruct Witness as[r[Absent _]].
 cbn[T.fu_fold]. case Active:(is_zero(Store.acc(T.guard head)store)).
 - apply IH.
   + move=>r Member Kind. exact(Disabled r(or_intror Member)Kind).
   + destruct Witness as[r[Member[Kind Live]]].
     destruct Member as[Same|Member].
       * subst r. rewrite Active in Live. discriminate Live.
       * exists r. exact(conj Member(conj Kind Live)).
 - destruct(T.kind head)eqn:Kind;cbn[T.fu_bits];try discriminate.
   have Clear:=Disabled head(or_introl Logic.eq_refl)Kind.
   rewrite Active in Clear. discriminate Clear.
Qed.
End DUTIMNormalFU3Tables.
Print Assumptions DUTIMNormalFU3Tables.coverage.
Print Assumptions DUTIMNormalFU3Tables.fu3_disjoint.
