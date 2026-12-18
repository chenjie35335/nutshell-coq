From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 MemoryDataQueueDataTypes MemoryDataQueueDataMask.
Module MemoryDataQueueDataReference.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=MemoryDataQueueDataMask.MemoryDataQueueDataMask.
Module T:=MemoryDataQueueDataTypes.MemoryDataQueueDataTypes.
Record lane := Lane { dest:VarOrder.T; decode:VarOrder.T; masked:VarOrder.T;
  alias:VarOrder.T; rs2:VarOrder.T; mask_id:VarOrder.T; count:nat }.
Definition ref v := @Eref VarOrder.T v.
Definition first xs := match xs with [::]=>19178%num | x::_=>dest x end.
Definition body x := @Eprim_binop VarOrder.T Band (ref (alias x)) (ref (mask_id x)).
Definition mux c l r := @Emux VarOrder.T (ref c) (ref l) (ref r).
Fixpoint tree xs := match xs with
 | [::] => [::]
 | x::tl => @Snode VarOrder.T (dest x) (mux (decode x) (masked x) (first tl))::
   @Snode VarOrder.T (masked x) (body x)::
   @Snode VarOrder.T (alias x) (ref (rs2 x))::tree tl
 end.
(* Register file operand, upstream of the reference data mask. *)
Fixpoint selected xs s n word : Prop := match xs with
 | [::] => False
 | x::tl => if is_zero (Store.acc (decode x) s) then selected tl s n word else
   count x = n /\ Store.acc (rs2 x) s = word
 end.
Definition lanes := [::
 Lane 19179%num 52573%num 52572%num 52625%num 52626%num 52624%num 64;
 Lane 52571%num 53286%num 53285%num 53334%num 50550%num 53333%num 64;
 Lane 53284%num 56287%num 56286%num 56339%num 56340%num 56338%num 32;
 Lane 56285%num 57044%num 57043%num 57091%num 50550%num 57090%num 32;
 Lane 57042%num 58815%num 58814%num 58861%num 50550%num 58860%num 64;
 Lane 58813%num 62106%num 62105%num 62152%num 50550%num 62151%num 32;
 Lane 62104%num 62369%num 62368%num 62415%num 50550%num 62414%num 16;
 Lane 62367%num 62631%num 62630%num 62674%num 50550%num 62673%num 8].
Definition positions := [::
 52110; 52081; 52080; 51224; 51196; 51195; 48121;
 48092; 48091; 47173; 47145; 47144; 45247; 45220;
 45219; 41754; 41727; 41726; 41401; 41374; 41373;
 41048; 41017; 41016; 85606; 85807].
Definition all_nodes := tree lanes ++ [::
 @Snode VarOrder.T 19040%num (mux 11610%num 19179%num 19178%num);
 @Snode VarOrder.T 13835%num (ref 19040%num)].
Definition inputs x :=
 (rs2 x \in T.targets) && ((masked x \in T.targets) && ((mask_id x,count x) \in M.targets)).
Lemma layout : all inputs lanes.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : select positions = all_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma output_chain : chain S.table S.base regs 64 10680%num 13835%num [::90178;88496].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma pair_in (p:VarOrder.T * nat) xs : p \in xs -> List.In p xs.
Proof.
 elim: xs => [|x xs IH]; first by [].
 rewrite in_cons. move/orP=> [/eqP E|E]; [left;by symmetry | right;by apply IH].
Qed.
Definition result n word := C.fit (Fuint 64) (andB (C.fit (Fuint 64) word) (M.mask n)).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma choose d c l r : List.In (@Snode VarOrder.T d (mux c l r)) all_nodes ->
 TE.vtyp l te = Fuint 64 -> TE.vtyp r te = Fuint 64 ->
 TE.vtyp d te = Fuint 64 /\ Store.acc d s =
 C.fit (Fuint 64) (if is_zero (Store.acc c s) then Store.acc r s else Store.acc l s).
Proof.
 move=> H A B. unfold mux,ref in H.
 have [T1 V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ H)) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T c) (@Eref VarOrder.T l) (@Eref VarOrder.T r) s te A B) !value_ref in V.
 cbn [L.type_of_fexpr] in T1,V. rewrite A B in T1,V. by split.
Qed.
Variables (a b:bool).
Hypothesis width_value : Store.acc 10684%num s = M.D.encoded a b.
Lemma branch x :
 List.In (@Snode VarOrder.T (masked x) (body x)) all_nodes ->
 List.In (@Snode VarOrder.T (alias x) (ref (rs2 x))) all_nodes ->
 inputs x -> TE.vtyp (masked x) te = Fuint 64 /\
 Store.acc (masked x) s = result (count x) (Store.acc (rs2 x) s).
Proof.
 move=> B A /andP[Src /andP [Out Mask]].
 split; first exact (T.typed snap _ (N.mem_to_list_in _ _ Out)).
 have R := T.typed snap _ (N.mem_to_list_in _ _ Src).
 have [K V] := M.value snap a b (mask_id x) (count x) width_value
    (or_intror (pair_in _ _ Mask)).
 unfold body,ref in B. unfold ref in A.
 have [Ta Va] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ A)) Logic.eq_refl.
 have [_ Vb] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ B)) Logic.eq_refl.
 rewrite value_ref in Va. rewrite LoExpressionFacts.value_binary !value_ref in Vb.
 cbn [L.type_of_fexpr] in Ta,Va,Vb. rewrite R in Ta,Va.
 rewrite Ta K Va V in Vb. rewrite Vb.
 cbn -[C.fit zext andB M.mask]. by rewrite ?zext0.
Qed.
Lemma decoded xs :
 (forall st, List.In st (tree xs) -> List.In st all_nodes) -> all inputs xs ->
 TE.vtyp (first xs) te = Fuint 64 /\
 forall n word, selected xs s n word -> Store.acc (first xs) s = result n word.
Proof.
 elim: xs => [|x tl IH] All.
 - move=> _. split; last by move=> n word [].
   exact (T.typed snap 19178%num ltac:(do 27 right;by left)).
 - move/andP=> [Here Rest].
   have [T1 Next] := IH ltac:(move=> st H;apply All;do 3 right;exact H) Rest.
   have [Tm Vm] := branch x (All _ ltac:(right;by left)) (All _ ltac:(do 2 right;by left)) Here.
   have [Td Vd] := choose (dest x) (decode x) (masked x) (first tl) (All _ ltac:(by left)) Tm T1.
   split; first exact Td.
   move=> n word. cbn [first selected]. rewrite Vd. case Dec:(is_zero (Store.acc (decode x) s)).
   + move=> D. by rewrite (Next n word D) /result fit_idempotent.
   + move=> [N1 W]. by rewrite Vm N1 W /result fit_idempotent.
Qed.
Lemma store word : selected lanes s (M.width a b) word ->
 is_zero (Store.acc 11610%num s) = false ->
 Store.acc 10680%num s = result (M.width a b) word.
Proof.
 move=> D Valid. have [T1 Next] := decoded lanes ltac:(move=> st H;apply List.in_or_app;by left) layout.
 have Z := T.typed snap 19178%num ltac:(do 27 right;by left).
 have [T2 V] := choose 19040%num 11610%num 19179%num 19178%num
    ltac:(apply List.in_or_app;right;by left) T1 Z.
 have [_ W] := node_legacy _ _ _ _ _ _ _ (S.nodes snap 13835%num (ref 19040%num)
    (member _ ltac:(apply List.in_or_app;right;right;by left))) Logic.eq_refl.
 unfold ref in W. rewrite value_ref in W. cbn [L.type_of_fexpr] in W.
 have E : Store.acc 19179%num s = result (M.width a b) word := Next _ _ D.
 by rewrite (path_value snap _ _ _ _ output_chain) W T2 V Valid E /result !fit_idempotent.
Qed.
End Runtime.
End MemoryDataQueueDataReference.
