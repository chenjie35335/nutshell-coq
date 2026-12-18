From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot MemoryDataSizes
 MemoryDataAddressReference MemoryPayloadAddress MemoryDataQueueDataReference MemoryDataQueueDataMask.
Module MemoryPayloadDecode.
Import CheckerRows.CheckerRows MemoryDataSizes.MemoryDataSizes.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp S.table.
Local Notation addr_decode:=MemoryDataAddressReference.MemoryDataAddressReference.decode.
Local Notation data_decode:=MemoryDataQueueDataReference.MemoryDataQueueDataReference.decode.
Local Notation rs2:=MemoryDataQueueDataReference.MemoryDataQueueDataReference.rs2.
Local Notation data_selected:=MemoryDataQueueDataReference.MemoryDataQueueDataReference.selected.
Local Notation data_lanes:=MemoryDataQueueDataReference.MemoryDataQueueDataReference.lanes.
Local Notation first_hit:=MemoryPayloadAddress.first_hit.
Definition store_src (d:VarOrder.T):VarOrder.T:=
 if d==52573%num then 52626%num else if d==56287%num then 56340%num else 50550%num.
Definition bits_of k:=match k with Byte=>8|Half=>16|Word=>32|Double=>64 end.
Definition command x:=(decode x,bits_of (kind_of x),store_src (decode x)).
Definition columns d:=(data_decode d,MemoryDataQueueDataReference.MemoryDataQueueDataReference.count d,rs2 d).
Lemma ordered:map command st=map columns data_lanes.
Proof. reflexivity. Qed.
Definition opcodes (load:bool):=if load then ld else st.
Lemma addresses load:map decode (opcodes load)=map addr_decode (MemoryPayloadAddress.rows load).
Proof. by destruct load. Qed.
Lemma winner s k xs ys:map decode xs=map addr_decode ys ->
 selected xs s=Some k -> exists r,first_hit ys s=Some r /\
 List.In r ys /\ is_zero (Store.acc (addr_decode r) s)=false.
Proof.
 elim:xs ys=>[|a xs IH] ys;first by move=> _ [].
 case:ys=>[|b ys];first discriminate.
 cbn [map selected MemoryPayloadAddress.first_hit]. move=> [Gate L]. rewrite Gate.
 case D:(is_zero (Store.acc (addr_decode b) s)).
 - move=> Hit. have [r [E [In V]]]:=IH ys L Hit. exists r.
   exact (conj E (conj (or_intror In) V)).
 move=> _. exists b. exact (conj Logic.eq_refl (conj (or_introl Logic.eq_refl) D)).
Qed.
Lemma matched s k r xs ys ds:map decode xs=map addr_decode ys ->
 map command xs=map columns ds -> selected xs s=Some k -> first_hit ys s=Some r ->
 data_selected ds s (bits_of k) (Store.acc (store_src (addr_decode r)) s).
Proof.
 elim:xs ys ds=>[|a xs IH] ys ds;first by move=> _ _ [].
 case:ys=>[|b ys];first discriminate. case:ds=>[|d ds];first by move=> _ [].
 cbn [map selected MemoryPayloadAddress.first_hit]. move=> [A Tail] Eq. have H:=f_equal (head (command a)) Eq. have L:=f_equal (@behead _) Eq. change (command a=columns d) in H.
 have G:=f_equal (fun t:VarOrder.T * nat * VarOrder.T=>t.1.1) H.
 have N:=f_equal (fun t:VarOrder.T * nat * VarOrder.T=>t.1.2) H.
 have R:=f_equal (fun t:VarOrder.T * nat * VarOrder.T=>t.2) H.
 change (decode a=data_decode d) in G.
 change (bits_of (kind_of a)=MemoryDataQueueDataReference.MemoryDataQueueDataReference.count d) in N.
 change (store_src (decode a)=rs2 d) in R.
 cbn [MemoryDataQueueDataReference.MemoryDataQueueDataReference.selected].
 rewrite -A -G.
 case Dec:(is_zero (Store.acc (decode a) s)).
 - exact (IH ys ds Tail L).
 move=> [K] [E]. subst k r. by rewrite -A R N;split.
Qed.
Theorem store s a b r:
 selected st s=Some (tag a b) ->
 first_hit (MemoryPayloadAddress.rows false) s=Some r ->
 data_selected data_lanes s (MemoryDataQueueDataMask.MemoryDataQueueDataMask.width a b)
 (Store.acc (store_src (addr_decode r)) s).
Proof.
 move=> Width Pick.
 have E:=matched s _ _ _ _ _ (addresses false) ordered Width Pick.
 destruct a,b;exact E.
Qed.
Print Assumptions winner.
Print Assumptions store.
End MemoryPayloadDecode.
