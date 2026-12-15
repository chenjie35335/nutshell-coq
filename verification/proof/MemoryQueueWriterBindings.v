From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoMemoryEdgeSnapshot.
Module MemoryQueueWriterBindings.

Inductive field := StoreWidth | StoreData | StoreAddress | LoadWidth | LoadAddress.
Definition position (f:field) : nat := match f with
 | StoreWidth => 55151
 | StoreData => 55150
 | StoreAddress => 55149
 | LoadWidth => 55040
 | LoadAddress => 55038
 end.
Definition memory (f:field) : fmem VarOrder.T := match f with
 | StoreWidth => (@mk_fmem VarOrder.T (9287%num) (Fuint 7) 2 [:: (@mk_freader_port VarOrder.T (9239%num) (9260%num) (9238%num) (9237%num))] [:: (@mk_fwriter_port VarOrder.T (9236%num) (9230%num) (9234%num) (9232%num) (9228%num))] 0 1 undefined)
 | StoreData => (@mk_fmem VarOrder.T (9288%num) (Fuint 64) 2 [:: (@mk_freader_port VarOrder.T (9248%num) (9261%num) (9247%num) (9246%num))] [:: (@mk_fwriter_port VarOrder.T (9245%num) (9242%num) (9244%num) (9243%num) (9240%num))] 0 1 undefined)
 | StoreAddress => (@mk_fmem VarOrder.T (9289%num) (Fuint 64) 2 [:: (@mk_freader_port VarOrder.T (9257%num) (9262%num) (9256%num) (9255%num))] [:: (@mk_fwriter_port VarOrder.T (9254%num) (9251%num) (9253%num) (9252%num) (9249%num))] 0 1 undefined)
 | LoadWidth => (@mk_fmem VarOrder.T (9370%num) (Fuint 7) 2 [:: (@mk_freader_port VarOrder.T (9322%num) (9343%num) (9321%num) (9320%num))] [:: (@mk_fwriter_port VarOrder.T (9319%num) (9313%num) (9317%num) (9315%num) (9311%num))] 0 1 undefined)
 | LoadAddress => (@mk_fmem VarOrder.T (9372%num) (Fuint 64) 2 [:: (@mk_freader_port VarOrder.T (9340%num) (9345%num) (9339%num) (9338%num))] [:: (@mk_fwriter_port VarOrder.T (9337%num) (9334%num) (9336%num) (9335%num) (9332%num))] 0 1 undefined)
 end.
Definition write_port (f:field) : fwriter_port VarOrder.T := match f with
 | StoreWidth => (@mk_fwriter_port VarOrder.T (9236%num) (9230%num) (9234%num) (9232%num) (9228%num))
 | StoreData => (@mk_fwriter_port VarOrder.T (9245%num) (9242%num) (9244%num) (9243%num) (9240%num))
 | StoreAddress => (@mk_fwriter_port VarOrder.T (9254%num) (9251%num) (9253%num) (9252%num) (9249%num))
 | LoadWidth => (@mk_fwriter_port VarOrder.T (9319%num) (9313%num) (9317%num) (9315%num) (9311%num))
 | LoadAddress => (@mk_fwriter_port VarOrder.T (9337%num) (9334%num) (9336%num) (9335%num) (9332%num))
 end.
Lemma actual_nth f : nth (@Sskip VarOrder.T) lo_module_0_stmts (position f) = @Smem VarOrder.T (memory f).
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma actual_bound f : position f < size lo_module_0_stmts.
Proof. destruct f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma actual_member f : List.In (@Smem VarOrder.T (memory f)) lo_module_0_stmts.
Proof. rewrite <-actual_nth. exact (nth_list_member _ _ _ _ (actual_bound f)). Qed.
Lemma single_writer f : writer (memory f) = [::write_port f].
Proof. destruct f; reflexivity. Qed.
(* The keys below are the original bits keys used by LoFirrtl.memupd;
   no integer-address quotient or alternative equality is introduced. *)
Theorem actual_writer_contents f store before after :
 firrtl.LoCircuit.LoCircuit.writes (writer (memory f)) (memory f) store before [::] = Some after ->
 forall address, after address =
 if (Store.acc (en0 (write_port f)) store == [::false]) ||
    (Store.acc (mask (write_port f)) store == [::false]) then before address
 else if address == Store.acc (addr0 (write_port f)) store
      then firrtl.LoCircuit.LoCircuit.fit (data_type (memory f)) (Store.acc (data0 (write_port f)) store)
      else before address.
Proof.
 rewrite single_writer. exact (LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.single_writer_contents
 (write_port f) (memory f) store before after [::]).
Qed.
Print Assumptions actual_member.
Print Assumptions actual_writer_contents.
End MemoryQueueWriterBindings.
