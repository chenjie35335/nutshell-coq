From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require DUTClassMaskConditions DUTMemoryFunctionSelection ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion.
Module DUTIMNormalFU3Tables.





Definition mask64 e:=zext(64-NutProof.DUTClassMaskConditions.DUTClassMaskConditions.mask_width e)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.mask_word e).
Definition literal64 e:=zext(64-NutProof.DUTClassMaskConditions.DUTClassMaskConditions.literal_width e)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.literal_word e).
Definition non_system_rows:=filter(fun r=>(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=30276%num)&&(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=30289%num))NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows.
Definition fu3_guards:=map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(filter(fun r=>match NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r with NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3=>true|_=>false end)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
Definition non3_guards:=map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(filter(fun r=>match NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r with NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3=>false|_=>true end)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
Definition fu3_entries:=filter(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e\in fu3_guards)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Definition same_mask r e:=(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r==low 32(mask64 e))&&(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==low 32(literal64 e)).
Lemma coverage:all(fun r=>has(fun e=>same_mask r e&&(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e\in non3_guards))(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false))non_system_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fu3_disjoint:all(fun r=>all(fun e=>andB(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)(low 32(mask64 e))!=andB(low 32(literal64 e))(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r))fu3_entries)non_system_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma padding:all(fun e=>(mask64 e==low 32(mask64 e)++zeros 32)&&(literal64 e==low 32(literal64 e)++zeros 32))(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fu3_entry_coverage:all(fun guard=>has(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard)fu3_entries)fu3_guards=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_default_fu3 rows store:
 (forall r,List.In r rows ->NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 ->is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)=true) ->
 (exists r,List.In r rows /\NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r<>NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 /\is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)=false) ->
 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold rows store<>from_nat 3 3.
Proof.
 elim:rows=>[|head tail IH]Disabled Witness;first by destruct Witness as[r[Absent _]].
 cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold]. case Active:(is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard head)store)).
 - apply IH.
   + move=>r Member Kind. exact(Disabled r(or_intror Member)Kind).
   + destruct Witness as[r[Member[Kind Live]]].
     destruct Member as[Same|Member].
       * subst r. rewrite Active in Live. discriminate Live.
       * exists r. exact(conj Member(conj Kind Live)).
 - destruct(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind head)eqn:Kind;cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits];try discriminate.
   have Clear:=Disabled head(or_introl Logic.eq_refl)Kind.
   rewrite Active in Clear. discriminate Clear.
Qed.
End DUTIMNormalFU3Tables.
Print Assumptions DUTIMNormalFU3Tables.coverage.
Print Assumptions DUTIMNormalFU3Tables.fu3_disjoint.
