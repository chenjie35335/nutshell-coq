From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From Coq Require Import Lia.
From NutFixed Require Import QueueRingWrittenAlgebra QueueRingActualControlAlgebra QueueSinglePacketFIFO
 CSRPortHistoryExtras PCPortQueue.
Module CSRPortPCFIFO.
Import CheckerRows.CheckerRows PCPortQueue.PCPortQueue QueueSinglePacketFIFO.QueueSinglePacketFIFO
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition slot_of p:=match p with 0=>A|1=>B|2=>D|_=>E end.
Definition origins past n:=RFCSRPush.written (slot_of n) past.
Definition cold s:=~~is_zero (Store.acc 2%num s).
Definition clear s:=~~is_zero (Store.acc 8559%num s).
Definition pop s:=~~is_zero (Store.acc 8924%num s).
Definition push s:=~~is_zero (Store.acc 2225%num s).
Definition delta (b:bool):=if b then 1 else 0.
Definition after s n b:=pointer_next (cold s) (clear s) n (delta b).
Fixpoint walk (past:seq Store.t):seq (option (Store.t*bool)) :=
 if past is s::older then
   if cold s || clear s then [::]
   else drop (delta (pop s)) (walk older) ++ (if push s then [::Some(s,true)] else [::])
 else [::].
Definition state past h t:=h<4 /\ t<4 /\ contents h t (origins past)=walk past.
Definition valid s h t:=
 valid_step h t (delta (push s)) (delta (pop s)) /\
 Store.acc 3223%num s=from_nat 2 h /\
 (push s=true -> Store.acc 3002%num s=[::true] /\ Store.acc 2450%num s=[::false] /\ Store.acc 3334%num s=[::true]).
Lemma member_slot n:n<4 -> index (slot_of n)=from_nat 2 n.
Proof. move/ltP=>Bound. destruct n as [|[|[|[|n]]]];try lia;reflexivity. Qed.
Lemma selection p h:p<4 -> h<4 ->
 RFCSRPush.misses (slot_of p) (from_nat 2 h)= (p != h).
Proof.
 move/ltP=>P. move/ltP=>H. destruct p as [|[|[|[|p]]]];try lia;
 destruct h as [|[|[|[|h]]]];try lia;reflexivity.
Qed.
Lemma stored s past h t :
 h<4 -> valid s h t ->
 forall p,p<4 ->
 origins (s::past) p=update None (cold s) h (push s) (Some(s,true)) (origins past) p.
Proof.
 move=> H [_ [Head Gate]] p P.
 unfold origins,update,cold. cbn [RFCSRPush.written].
 case:(is_zero (Store.acc 2%num s));last reflexivity.
 unfold RFCSRPush.select. case En:(push s).
 - have [A0 [A1 A2]]:=Gate En.
   rewrite (negbTE En) A0 A1 A2 Head (selection _ _ P H).
   by case:(p==h).
 by rewrite (negbFE En).
Qed.
Lemma bound s n b:after s n b<4.
Proof.
 unfold after,pointer_next. case:(_ || _);first reflexivity.
 apply/ltP. apply Nat.mod_upper_bound. lia.
Qed.
Theorem advance s past h t :
 state past h t -> valid s h t ->
 state (s::past) (after s h (push s)) (after s t (pop s)).
Proof.
 move=> [H [T Old]] V. split;first apply bound. split;first apply bound.
 rewrite (contents_ext _ _ _ _ (stored s past h t H V)).
 unfold after.
 rewrite (step_contents None (Some (s,true)) (origins past) h t (push s) (delta (pop s)) (cold s) (clear s)
    H T (proj1 V)) Old. reflexivity.
Qed.
Lemma first past h t:
 state past h t -> h!=t -> exists tok,walk past=tok::behead (walk past) /\ tok=origins past t.
Proof.
 move=> [H [T Old]] NZ. rewrite -Old.
 exists (origins past t). split;last reflexivity.
 move/ltP:H=>H. move/ltP:T=>T.
 destruct h as [|[|[|[|h]]]];try lia;destruct t as [|[|[|[|t]]]];try lia;try discriminate;reflexivity.
Qed.
Lemma present past tok :
 List.In tok (walk past) -> exists packet,tok=Some(packet,true).
Proof.
 elim:past=>[|x xs IH];first by move=> [].
 cbn [walk]. case:(_ || _);first by move=> [].
 move=> M. have [Old|New]:=List.in_app_or _ _ _ M.
 - apply IH. rewrite -(cat_take_drop (delta (pop x)) (walk xs)).
   apply List.in_or_app. by right.
 case:(push x) in New;last by case:New.
 exists x. by case:New=> [<-|[]].
Qed.
Theorem selected s past h t:
 state past h t -> valid s h t -> pop s=true ->
 exists packet,walk past=Some(packet,true)::behead (walk past) /\
 RFCSRPush.written (slot_of t) past=Some(packet,true).
Proof.
 move=> At [V _] Pop. have /andP[/andP[_ OK] _]:=V.
 rewrite Pop in OK. have NZ:h!=t.
 { apply/eqP=>Same. subst h. have [_ [T _]]:=At.
   move/ltP:T=>T. destruct t as [|[|[|[|t]]]];try lia;discriminate OK. }
 have [tok [Head Eq]]:=first _ _ _ At NZ.
 have M:List.In tok (walk past) by rewrite Head;left.
 have [pkt SomeT]:=present _ _ M.
 exists pkt. rewrite -SomeT. split;first exact Head. exact (Logic.eq_sym Eq).
Qed.
Print Assumptions selected.
Print Assumptions advance.
End CSRPortPCFIFO.
