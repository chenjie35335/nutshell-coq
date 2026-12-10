From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
Module CSRProofSupportMscratchDomain.
(* Independent semantic support predicates; none assumes a CSR state value or
   equality.  Address15513 belongs to the reference's actual normalized CSR
   decode, not an assumed raw/normalized-instruction correspondence. *)
Definition dut_no_target_access (store:Store.t) : Prop :=
 is_zero (Store.acc 41543%num store)=true \/
 Store.acc 43683%num store <> from_nat 12 832.
Definition reference_csr_cases : seq VarOrder.T := [::15276;16207;17133;18066;18992;19917]%num.
Definition reference_non_csr (store:Store.t) : Prop :=
 forall guard, List.In guard reference_csr_cases -> is_zero (Store.acc guard store)=true.
Definition reference_no_target_access (store:Store.t) : Prop :=
 is_zero (Store.acc 9772%num store)=true \/
 reference_non_csr store \/ Store.acc 15513%num store <> from_nat 12 832.
Definition supported (store:Store.t) : Prop :=
 dut_no_target_access store /\ reference_no_target_access store.
End CSRProofSupportMscratchDomain.
