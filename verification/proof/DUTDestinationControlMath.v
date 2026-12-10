From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
Module DUTDestinationControlMath.
Definition nodes0 : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (49905%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (49965%num))));(@Snode VarOrder.T (50256%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (49965%num))));(@Snode VarOrder.T (49999%num) (@Emux VarOrder.T (@Eref VarOrder.T (50011%num)) (@Eref VarOrder.T (50263%num)) (@Eref VarOrder.T (50262%num))));(@Snode VarOrder.T (49904%num) (@Emux VarOrder.T (@Eref VarOrder.T (50256%num)) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))].
Definition nodes1 : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (48519%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48580%num))));(@Snode VarOrder.T (48871%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48580%num))));(@Snode VarOrder.T (48614%num) (@Emux VarOrder.T (@Eref VarOrder.T (48626%num)) (@Eref VarOrder.T (48878%num)) (@Eref VarOrder.T (48877%num))));(@Snode VarOrder.T (48518%num) (@Emux VarOrder.T (@Eref VarOrder.T (48871%num)) (@Eref VarOrder.T (48614%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))].
Definition nodes second := if second then nodes1 else nodes0.
Definition class_writes tag := nth false (from_nat 4 tag) 2.
Definition frontier second tag compressed (rvc standard:bits) :=
 [::(if second then (48580%num) else (49965%num),(Fuint 4,from_nat 4 tag));
 (if second then (48626%num) else (50011%num),(Fuint 1,[::compressed]));
 (if second then (48878%num) else (50263%num),(Fuint 5,rvc));
 (if second then (48877%num) else (50262%num),(Fuint 5,standard))].
Definition targets second tag compressed (rvc standard:bits) : seq (VarOrder.T*(fgtyp*bits)) :=
 [::(if second then (48519%num) else (49905%num),(Fuint 1,[::class_writes tag]));
 (if second then (48871%num) else (50256%num),(Fuint 1,[::class_writes tag]));
 (if second then (48518%num) else (49904%num),(Fuint 5,
 if class_writes tag then (if compressed then rvc else standard) else zeros 5))].
Ltac bits_shape word width fact :=
 lazymatch width with
 | O => let b:=fresh "extra" in destruct word as [|b word]; [|discriminate fact]
 | S ?n => let b:=fresh "bit" in destruct word as [|b word]; [discriminate fact|bits_shape word n fact]
 end.
Lemma certificate second tag compressed rvc standard :
 tag < 16 -> size rvc=5 -> size standard=5 ->
 all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier second tag compressed rvc standard) (nodes second)))
 (targets second tag compressed rvc standard)=true.
Proof.
 move=> Tag RVC Standard.
 bits_shape rvc 5 RVC. bits_shape standard 5 Standard.
 destruct second,compressed.
 all: destruct tag as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|tag]]]]]]]]]]]]]]]]; try discriminate Tag.
 all: vm_compute; repeat match goal with b:bool |- _ => match goal with |- context[b] => destruct b end end; reflexivity.
Qed.
Theorem control_value choices phase path te store second tag compressed rvc standard identifier typ word :
 tag < 16 -> size rvc=5 -> size standard=5 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier second tag compressed rvc standard) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) (nodes second) ->
 List.In (identifier,(typ,word)) (targets second tag compressed rvc standard) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Tag RVC Standard Frontier Equations Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate second tag compressed rvc standard Tag RVC Standard) Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTDestinationControlMath.
