From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone LoInputKeys LoEvalInputs LoSettledMemorySnapshot.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 CheckerWiring CheckerRoutes MemoryDataBypass MemoryDataQueueMemory MemoryDataQueuePorts.
Module MemoryDataQueueDequeue.
Import CheckerRows.CheckerRows MemoryDataBypass.MemoryDataBypass
 MemoryDataQueueMemory.MemoryDataQueueMemory MemoryDataQueuePorts.MemoryDataQueuePorts.
Definition pop f := if is_load f then 11054%num else 10984%num.
Definition gate f := if is_load f then 11055%num else 10985%num.
Definition both f := if is_load f then 11056%num else 10986%num.
Definition ready f := if is_load f then 10153%num else 10145%num.
Definition offered f := if is_load f then 11034%num else 10964%num.
Definition nodes f := [::
 @Snode VarOrder.T (pop f) (ref (gate f));
 @Snode VarOrder.T (gate f) (@Emux VarOrder.T (ref (empty_flag (link f))) (lit false) (ref (both f)));
 @Snode VarOrder.T (both f) (@Eprim_binop VarOrder.T Band (ref (ready f)) (ref (offered f)))].
Definition positions := [::91417;91416;91405;91333;91332;91321].
Lemma locations : select positions = nodes StoreWidth ++ nodes LoadWidth.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma types : all (fun f=>check_wire S.table S.base (ready f) 1 &&
  check_wire S.table S.base (offered f) 1) fields.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member f st : List.In st (nodes f) -> List.In st lo_module_0_stmts.
Proof.
 move=> M. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 - move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
 - change (List.In st (select positions)). rewrite locations. apply List.in_or_app.
   destruct f; [left|left|right|right];exact M.
Qed.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Empty flow-through transfers suppress do_deq. A real dequeue
   therefore selects the stored payload without a second hypothesis. *)
Theorem nonempty {choices phase states state te} (snap:S.snapshot choices phase states state te) f :
 Store.acc (pop f) (C.current_values state) = [::true] ->
 is_zero (Store.acc (empty_flag (link f)) (C.current_values state)) = true.
Proof.
 move=> Pop. have /andP [R O] := N.all_list_member _ _ _ _ types (inside f).
 have T : TE.vtyp (both f) te = Fuint 1.
 { have A := proj1 (S.nodes snap (both f) (@Eprim_binop VarOrder.T Band
    (ref (ready f)) (ref (offered f))) (member f _ ltac:(do 2 right;by left))).
   unfold ref in A. cbn [L.type_of_fexpr] in A. rewrite (wire snap _ _ R) (wire snap _ _ O) in A. exact A. }
 have [T1 V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap (gate f)
   (@Emux VarOrder.T (ref (empty_flag (link f))) (lit false) (ref (both f)))
   (member f _ ltac:(right;by left))) Logic.eq_refl.
 have [_ W] := node_legacy _ _ _ _ _ _ _ (S.nodes snap (pop f) (ref (gate f))
   (member f _ ltac:(by left))) Logic.eq_refl.
 unfold ref,lit in T1,V. unfold ref in W.
 rewrite value_mux !value_ref value_literal in V. rewrite value_ref in W.
 cbn [L.type_of_fexpr] in T1,V,W. rewrite T in T1,V.
 rewrite W T1 V in Pop.
 case E:(is_zero _) => //.
 rewrite E in Pop. discriminate Pop.
Qed.
End MemoryDataQueueDequeue.
