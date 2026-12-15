From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module CSRMscratchAddressLookupBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt :=[::lo_module_0_stmt_19608;lo_module_0_stmt_19609;lo_module_0_stmt_19610;lo_module_0_stmt_19611;lo_module_0_stmt_19612;lo_module_0_stmt_19613;lo_module_0_stmt_19614;lo_module_0_stmt_19615;lo_module_0_stmt_19616;lo_module_0_stmt_19617;lo_module_0_stmt_19618;lo_module_0_stmt_19619;lo_module_0_stmt_19620;lo_module_0_stmt_19621;lo_module_0_stmt_19622;lo_module_0_stmt_19623;lo_module_0_stmt_19624;lo_module_0_stmt_19625;lo_module_0_stmt_19626;lo_module_0_stmt_19627;lo_module_0_stmt_19628;lo_module_0_stmt_19629;lo_module_0_stmt_19630;lo_module_0_stmt_19631;lo_module_0_stmt_19632;lo_module_0_stmt_19633;lo_module_0_stmt_19634;lo_module_0_stmt_19635;lo_module_0_stmt_19636;lo_module_0_stmt_19637;lo_module_0_stmt_19638;lo_module_0_stmt_19639;lo_module_0_stmt_19640;lo_module_0_stmt_19641;lo_module_0_stmt_19642;lo_module_0_stmt_19643;lo_module_0_stmt_19644;lo_module_0_stmt_19645;lo_module_0_stmt_19646;lo_module_0_stmt_19647;lo_module_0_stmt_19648;lo_module_0_stmt_19649;lo_module_0_stmt_19650;lo_module_0_stmt_19651;lo_module_0_stmt_19652;lo_module_0_stmt_19653;lo_module_0_stmt_19654;lo_module_0_stmt_19655;lo_module_0_stmt_19656;lo_module_0_stmt_19657;lo_module_0_stmt_19658;lo_module_0_stmt_19659;lo_module_0_stmt_19660;lo_module_0_stmt_19661;lo_module_0_stmt_19662;lo_module_0_stmt_19663;lo_module_0_stmt_19664;lo_module_0_stmt_19665;lo_module_0_stmt_19666;lo_module_0_stmt_19667;lo_module_0_stmt_19668;lo_module_0_stmt_19669;lo_module_0_stmt_19670;lo_module_0_stmt_19671;lo_module_0_stmt_19672;lo_module_0_stmt_19673;lo_module_0_stmt_19674;lo_module_0_stmt_19675;lo_module_0_stmt_19676;lo_module_0_stmt_19677;lo_module_0_stmt_19678;lo_module_0_stmt_19679;lo_module_0_stmt_19680;lo_module_0_stmt_19681].
Definition positions:seq nat :=[::19608;19609;19610;19611;19612;19613;19614;19615;19616;19617;19618;19619;19620;19621;19622;19623;19624;19625;19626;19627;19628;19629;19630;19631;19632;19633;19634;19635;19636;19637;19638;19639;19640;19641;19642;19643;19644;19645;19646;19647;19648;19649;19650;19651;19652;19653;19654;19655;19656;19657;19658;19659;19660;19661;19662;19663;19664;19665;19666;19667;19668;19669;19670;19671;19672;19673;19674;19675;19676;19677;19678;19679;19680;19681].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
End CSRMscratchAddressLookupBindings.
