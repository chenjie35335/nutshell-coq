From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTFunctionPriorityLane0 DUTFUPriorityLane0 DUTFunctionFUDomainLane0.
Module DUTMemoryFunctionSelection.
Inductive fu_kind := FU0 | LSU | FU2 | FU3 | FU4.
Definition fu_bits kind := from_nat 3 (match kind with FU0=>0 | LSU=>1 | FU2=>2 | FU3=>3 | FU4=>4 end).
Record row := Row { guard:VarOrder.T; function_tag:nat; kind:fu_kind }.
Fixpoint function_fold (rows:seq row) (store:Store.t) : bits :=
 match rows with [::]=>from_nat 7 0 | r::rest=>
 if is_zero(Store.acc (guard r) store) then function_fold rest store else from_nat 7 (function_tag r) end.
Fixpoint fu_fold (rows:seq row) (store:Store.t) : bits :=
 match rows with [::]=>fu_bits FU3 | r::rest=>
 if is_zero(Store.acc (guard r) store) then fu_fold rest store else fu_bits (kind r) end.
Definition table : seq row := [::Row 50663%num 64 FU0;Row 50665%num 1 FU0;Row 50667%num 2 FU0;Row 50669%num 3 FU0;Row 50671%num 4 FU0;Row 50673%num 5 FU0;Row 50675%num 6 FU0;Row 50677%num 7 FU0;Row 50679%num 13 FU0;Row 50681%num 64 FU0;Row 50683%num 1 FU0;Row 50685%num 2 FU0;Row 50687%num 3 FU0;Row 50689%num 4 FU0;Row 50691%num 5 FU0;Row 50693%num 6 FU0;Row 50695%num 7 FU0;Row 50697%num 8 FU0;Row 50699%num 13 FU0;Row 50701%num 64 FU0;Row 50703%num 64 FU0;Row 50705%num 88 FU0;Row 50707%num 90 FU0;Row 50709%num 16 FU0;Row 50711%num 17 FU0;Row 50713%num 20 FU0;Row 50715%num 21 FU0;Row 50717%num 22 FU0;Row 50719%num 23 FU0;Row 50721%num 0 LSU;Row 50723%num 1 LSU;Row 50725%num 2 LSU;Row 50727%num 4 LSU;Row 50729%num 5 LSU;Row 50731%num 8 LSU;Row 50733%num 9 LSU;Row 50735%num 10 LSU;Row 50737%num 96 FU0;Row 50739%num 33 FU0;Row 50741%num 37 FU0;Row 50743%num 45 FU0;Row 50745%num 33 FU0;Row 50747%num 37 FU0;Row 50749%num 45 FU0;Row 50751%num 96 FU0;Row 50753%num 40 FU0;Row 50755%num 6 LSU;Row 50757%num 3 LSU;Row 50759%num 11 LSU;Row 50761%num 2 FU3;Row 50763%num 0 FU2;Row 50765%num 1 FU2;Row 50767%num 2 FU2;Row 50769%num 3 FU2;Row 50771%num 4 FU2;Row 50773%num 5 FU2;Row 50775%num 6 FU2;Row 50777%num 7 FU2;Row 50779%num 8 FU2;Row 50781%num 12 FU2;Row 50783%num 13 FU2;Row 50785%num 14 FU2;Row 50787%num 15 FU2;Row 50789%num 0 FU3;Row 50791%num 64 FU0;Row 50793%num 2 LSU;Row 50795%num 3 LSU;Row 50797%num 10 LSU;Row 50799%num 11 LSU;Row 50801%num 64 FU0;Row 50803%num 64 FU0;Row 50805%num 96 FU0;Row 50807%num 64 FU0;Row 50809%num 64 FU0;Row 50811%num 64 FU0;Row 50813%num 5 FU0;Row 50815%num 13 FU0;Row 50817%num 7 FU0;Row 50819%num 8 FU0;Row 50821%num 4 FU0;Row 50823%num 6 FU0;Row 50825%num 7 FU0;Row 50827%num 40 FU0;Row 50829%num 96 FU0;Row 50831%num 88 FU0;Row 50833%num 16 FU0;Row 50835%num 17 FU0;Row 50837%num 1 FU0;Row 50839%num 2 LSU;Row 50841%num 3 LSU;Row 50843%num 90 FU0;Row 50845%num 64 FU0;Row 50847%num 0 FU3;Row 50849%num 90 FU0;Row 50851%num 64 FU0;Row 50853%num 10 LSU;Row 50855%num 11 LSU;Row 50857%num 0 FU3;Row 50859%num 0 FU3;Row 50861%num 0 FU3;Row 50863%num 0 FU4;Row 50865%num 64 FU0;Row 50867%num 0 FU3;Row 50869%num 2 FU4;Row 50871%num 32 LSU;Row 50873%num 32 LSU;Row 50875%num 33 LSU;Row 50877%num 33 LSU;Row 50879%num 34 LSU;Row 50881%num 99 LSU;Row 50883%num 36 LSU;Row 50885%num 37 LSU;Row 50887%num 38 LSU;Row 50889%num 55 LSU;Row 50891%num 48 LSU;Row 50893%num 49 LSU;Row 50895%num 50 LSU;Row 50897%num 1 FU3;Row 50899%num 2 FU3;Row 50901%num 3 FU3;Row 50903%num 5 FU3;Row 50905%num 6 FU3;Row 50907%num 7 FU3;Row 50908%num 1 FU4].
Definition memory_rows : seq (VarOrder.T*nat) := [::(50721%num,0);(50723%num,1);(50725%num,2);(50727%num,4);(50729%num,5);(50731%num,8);(50733%num,9);(50735%num,10);(50755%num,6);(50757%num,3);(50759%num,11);(50793%num,2);(50795%num,3);(50797%num,10);(50799%num,11);(50839%num,2);(50841%num,3);(50853%num,10);(50855%num,11)].
Lemma function_table_fold store :
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652 store=function_fold table store.
Proof. reflexivity. Qed.
Lemma fu_table_fold store :
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 store=fu_fold table store.
Proof. reflexivity. Qed.
Lemma selected_lsu_row rows store : fu_fold rows store=from_nat 3 1 ->
 exists selected,List.In selected rows /\ kind selected=LSU /\
 is_zero(Store.acc (guard selected) store)=false /\
 function_fold rows store=from_nat 7 (function_tag selected).
Proof.
 induction rows as [|r rows IH]; cbn [fu_fold function_fold]; first discriminate.
 case Selected:(is_zero(Store.acc (guard r) store)).
 - intros Match. have [selected [Member [Kind [Active Value]]]]:=IH Match.
   exists selected. split; first (right;exact Member).
   exact(conj Kind (conj Active Value)).
 - destruct (kind r) eqn:Kind; cbn [fu_bits]; try discriminate.
   intros Match. exists r. split; first (left;reflexivity).
   exact(conj Kind (conj Selected Logic.eq_refl)).
Qed.
Lemma table_classified : List.Forall (fun r=>kind r=LSU ->
 List.In(guard r,function_tag r) memory_rows \/
 List.In(guard r) DUTFunctionFUDomainLane0.DUTFunctionFUDomainLane0.atomic_guards) table.
Proof.
 unfold table.
 repeat (apply List.Forall_cons;
 [cbn [kind guard function_tag memory_rows DUTFunctionFUDomainLane0.DUTFunctionFUDomainLane0.atomic_guards List.In];intros Kind;try discriminate Kind;intuition congruence|]).
 constructor.
Qed.
Theorem normal_lsu_selection store :
 DUTFunctionFUDomainLane0.DUTFunctionFUDomainLane0.atomic_disabled store ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 store=from_nat 3 1 ->
 exists selected_guard selected_tag,
 List.In(selected_guard,selected_tag) memory_rows /\
 is_zero(Store.acc selected_guard store)=false /\
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652 store=from_nat 7 selected_tag.
Proof.
 intros Disabled Match. rewrite fu_table_fold in Match.
 have [r [Member [Kind [Active Value]]]]:=selected_lsu_row table store Match.
 have Class:List.In(guard r,function_tag r) memory_rows \/
 List.In(guard r) DUTFunctionFUDomainLane0.DUTFunctionFUDomainLane0.atomic_guards.
 { exact((proj1(List.Forall_forall _ _) table_classified) r Member Kind). }
 destruct Class as [Memory|Atomic].
 - exists(guard r),(function_tag r). split; first exact Memory.
   split; first exact Active. rewrite function_table_fold. exact Value.
 - have Zero:=Disabled (guard r) Atomic. rewrite Zero in Active. discriminate Active.
Qed.
Print Assumptions normal_lsu_selection.
End DUTMemoryFunctionSelection.
