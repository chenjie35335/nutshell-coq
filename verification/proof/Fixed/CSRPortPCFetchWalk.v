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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot PCPortQueue CSRPortPCFIFO
 CSRPortPCFetchOrder FetchQueueRingAlgebra CSRPortPCFetchFrontier CSRPortPCFetchStep
 CSRPortPCFetchRead CSRPortPCFetchWrite.
Module CSRPortPCFetchWalk.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 CSRPortPCFIFO.CSRPortPCFIFO FetchQueueRingAlgebra.FetchQueueRingAlgebra
 CSRPortPCFetchRead.CSRPortPCFetchRead CSRPortPCFetchWrite.CSRPortPCFetchWrite
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier CSRPortPCFetchOrder.CSRPortPCFetchOrder.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition seat n:=match n with 0=>A|1=>B|2=>D|_=>E end.
Definition key x n:=C.fit (Fuint 39) (Store.acc n x).
Definition payload x:=(key x 81609%num,key x 81607%num).
Definition row x n:=(key x (lane Current (seat n)),key x (lane Predicted (seat n))).
Fixpoint pending (past:seq Store.t) :=
 if past is x::older then
 if cold x || clear x then [::] else
 (if deq x then behead (pending older) else pending older) ++
 (if enq x then [::x] else [::])
 else [::].
Definition represented past x :=exists h t b,
 position x h t b /\ map payload (pending past)=ordered _ h t b (row x).
Lemma code n:n<4 ->from_nat 2 n=index (seat n).
Proof. destruct n as [|[|[|[|n]]]];try discriminate;reflexivity. Qed.
Lemma same h i:h<4 ->i<4 ->(index (seat i)==index (seat h))=(i==h).
Proof.
 destruct h as [|[|[|[|h]]]];try discriminate;
 destruct i as [|[|[|[|i]]]];try discriminate;reflexivity.
Qed.
Section Walk.
Context {choices p0 prev i0 s0} (v:edge_view choices p0 prev i0 s0).
Local Notation x:=(lane_store v).
Lemma init sample:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some prev ->
 represented [::] x.
Proof.
 move=> Init. exists 0,0,false. split;last reflexivity.
 exact (CSRPortPCFetchStep.CSRPortPCFetchStep.cold_start v _ Init).
Qed.
Theorem read past:represented past x -> entering x=true ->
 exists old rest,pending past=old::rest /\ (Store.acc 81781%num x,Store.acc 81779%num x)=payload old.
Proof.
 move=> [h [t [b [At Contents]]]] Live.
 have [H [T [_ [Tail _]]]]:=At.
 have [Hit _]:=controls v h t b At.
 rewrite Hit in Live. have Nonempty:=negbTE Live.
 have Eq:=Logic.eq_trans Contents (CSRPortPCFetchOrder.CSRPortPCFetchOrder.first _ _ _ _ _ H T Nonempty).
 rewrite (code _ T) in Tail.
 have Head:=joint (ActualEdgeSnapshot.snap v) _ Tail.
 have Read:(Store.acc 81781%num x,Store.acc 81779%num x)=row x t.
 { unfold row,key. exact (f_equal2 pair (Head Current) (Head Predicted)). }
 case Path:(pending past)=>[|old rest].
 - by rewrite Path in Eq.
 - exists old,rest. split;first reflexivity.
   rewrite Path in Eq. have Line:payload old=row x t:=f_equal (@head _ (row x t)) Eq. exact (Logic.eq_trans Read (Logic.eq_sym Line)).
Qed.
Context {p1 i1 s1} (w:edge_view choices p1 s0 i1 s1).
Local Notation y:=(lane_store w).
Theorem advance past:
 Store.acc 2%num x=[::cold x] ->represented past x ->represented (x::past) y.
Proof.
 move=> Bit [h [t [b [At Contents]]]].
 have [H [T [Head _]]]:=At.
 have [_ [P [Q _]]]:=controls v h t b At.
 have Next:=CSRPortPCFetchStep.CSRPortPCFetchStep.step v w h t b Bit At.
 exists (pointer_next (cold x) (clear x) h (enq x)),
    (pointer_next (cold x) (clear x) t (deq x)),
    (full_next (cold x) (clear x) b (enq x) (deq x)).
 split;first exact Next.
 have Shift:=transition _ h t b (valid x) (ready x) (cold x) (clear x) (row x) (row y) (payload x) H T.
 rewrite -P -Q in Shift.
 have Effect:cold x=false ->clear x=false ->forall i,i<4 ->row y i=update _ (row x) h (enq x) (payload x) i.
 { move=> Warm _ i I0.
   rewrite (code _ H) in Head.
   have C0:=effect v w Current (seat i) (seat h) Bit Warm Head.
   have C1:=effect v w Predicted (seat i) (seat h) Bit Warm Head.
   rewrite (same _ _ H I0) in C0 C1.
   rewrite /row /key /update C0 C1 !fitted_twice.
   by case:(enq x && (i==h)). }
 rewrite (Shift Effect) -Contents. cbn [pending].
 case:(cold x || clear x);first reflexivity.
 rewrite map_cat. case:(deq x);case:(enq x);case:(pending past);reflexivity.
Qed.
End Walk.
Print Assumptions read.
Print Assumptions advance.
End CSRPortPCFetchWalk.
