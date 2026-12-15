From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances.
From NutProof Require NutCoreValidIfEdgeTypes UIntNodeEquality ReferenceImmediateMuxSemantics X0TypeEnvironment.
Module IMCExceptionEventComparison.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Import X0TypeEnvironment.X0TypeEnvironment.

(* Four event comparisons and four persistent CSR comparisons. The original enable terms
   and the generated predicate functions remain unchanged. *)
Inductive field := Instruction | ProgramCounter | Cause | Valid | STVal | MTVal | MCause | MEPC.
Definition event_rows := [::Instruction;ProgramCounter;Cause;Valid].
Definition dut k := match k with
 | Instruction=>8454%num | ProgramCounter=>8456%num | Cause=>8458%num | Valid=>8462%num
 | STVal=>8491%num
 | MTVal=>8503%num
 | MCause=>8505%num
 | MEPC=>8507%num end.
Definition reference k := match k with
 | Instruction=>8906%num | ProgramCounter=>8909%num | Cause=>8912%num | Valid=>8918%num
 | STVal=>8960%num
 | MTVal=>8981%num
 | MCause=>8984%num
 | MEPC=>8987%num end.
Definition width k := match k with Valid=>1 | _=>64 end.
Definition sink k := match k with
 | Instruction=>8627%num | ProgramCounter=>8630%num | Cause=>8632%num | Valid=>8636%num
 | STVal=>8664%num
 | MTVal=>8678%num
 | MCause=>8680%num
 | MEPC=>8682%num end.
Definition number k := match k with
 | Instruction=>6 | ProgramCounter=>7 | Cause=>8 | Valid=>10
 | STVal=>24
 | MTVal=>31
 | MCause=>32
 | MEPC=>33 end.
Definition enable k := match k with
 | Instruction=>lo_assert_6_enable | ProgramCounter=>lo_assert_7_enable
 | Cause=>lo_assert_8_enable | Valid=>lo_assert_10_enable
 | STVal=>lo_assert_24_enable
 | MTVal=>lo_assert_31_enable
 | MCause=>lo_assert_32_enable
 | MEPC=>lo_assert_33_enable end.
Definition original k choices phase states : Prop := match k with
 | Instruction=>lo_assert_backend_wbu_checker_assert_91_6 choices phase states
 | ProgramCounter=>lo_assert_backend_wbu_checker_assert_90_7 choices phase states
 | Cause=>lo_assert_backend_wbu_checker_assert_89_8 choices phase states
 | Valid=>lo_assert_backend_wbu_checker_assert_87_10 choices phase states
 | STVal=>lo_assert_backend_wbu_checker_assert_73_24 choices phase states
 | MTVal=>lo_assert_backend_wbu_checker_assert_66_31 choices phase states
 | MCause=>lo_assert_backend_wbu_checker_assert_65_32 choices phase states
 | MEPC=>lo_assert_backend_wbu_checker_assert_64_33 choices phase states end.
Definition position k := match k with
 | Instruction=>(434,119) | ProgramCounter=>(434,115) | Cause=>(434,111) | Valid=>(434,103)
 | STVal=>(434,46)
 | MTVal=>(434,18)
 | MCause=>(434,14)
 | MEPC=>(434,10) end.

Definition checked k := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | None=>false
 | Some t=>(TE.find (dut k) t == Some (Fuint (width k))) &&
           (TE.find (reference k) t == Some (Fuint (width k)))
 end.
Definition rows := [::Instruction;ProgramCounter;Cause;Valid;STVal;MTVal;MCause;MEPC].
Lemma checked_all : all checked rows=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma checked_operands k : checked k=true.
Proof.
 have Member:List.In k rows by destruct k;cbn [rows List.In];tauto.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member field checked rows k checked_all Member).
Qed.
Lemma predicate_bit k : abstract_node_types (sink k) lo_module_0_stmts None=Some (Fuint 1).
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.

Lemma predicate_type k : TE.vtyp (sink k) canonical_types=Fuint 1.
Proof.
 unfold canonical_types.
 have Positive:=x0_stmts_nonempty. destruct(size lo_module_0_stmts)as[|n]eqn:Count;first discriminate.
 rewrite complete_types_last.
 have Fact:=abstract_node_types_sound (sink k) lo_module_0_stmts None
   (LoVerification.LoVerification.complete_types n lo_module_0_stmts
    (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite (predicate_bit k) in Fact. exact Fact.
Qed.
Lemma shape k choices phase states : original k choices phase states=
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num
 (number k) choices phase (enable k) (@Eref VarOrder.T (sink k)) states.
Proof. destruct k;reflexivity. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).

Lemma compare_equal k :
 Store.acc (dut k) s=Store.acc (reference k) s -> Store.acc (sink k) s=[::true].
Proof.
 move=>Equal.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Checked:=checked_operands k. unfold checked in Checked. rewrite Run in Checked.
 move/andP:Checked=>[/eqP Left /eqP Right].
 have D:=NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement
   view table Run (dut k) (Fuint (width k)) Left.
 have R:=NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement
   view table Run (reference k) (Fuint (width k)) Right.
 apply (UIntNodeEquality.UIntNodeEquality.equal_node choices phase [::] _ _ (sink k)
   (dut k) (reference k) (width k) D R Equal).
 apply (equation view (position k));destruct k;reflexivity.
Qed.

Theorem original_from_enabled k :
 (LoFormalVerification.LoFormalVerification.expr_true choices phase [::]
  (LoFormalExpr.LoFormalExpr.PropertyEnable (number k)) lo_module_0_ports lo_module_0_stmts
  (enable k) (view_state view) -> Store.acc (dut k) s=Store.acc (reference k) s) ->
 original k choices phase states.
Proof.
 move=>Inputs. rewrite shape.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts (number k) choices phase (enable k)
   (@Eref VarOrder.T (sink k)) states x0_top_lookup x0_instance_free)).
 rewrite (view_root view). move=>Enabled. split;first exact(predicate_type k).
 change (Some (Store.acc (sink k) s)=Some [::true]).
 by rewrite (compare_equal k (Inputs Enabled)).
Qed.

Theorem all_comparisons :
 Store.acc 8454%num s=Store.acc 8906%num s ->
 Store.acc 8456%num s=Store.acc 8909%num s ->
 Store.acc 8458%num s=Store.acc 8912%num s ->
 Store.acc 8462%num s=Store.acc 8918%num s ->
 forall k, List.In k event_rows -> original k choices phase states.
Proof.
 move=>Word PC Code Event k Member. apply (original_from_enabled k). move=>_.
 destruct k;try exact Word;try exact PC;try exact Code;try exact Event;
   cbn [event_rows List.In] in Member;intuition discriminate.
Qed.
End Actual.
Print Assumptions original_from_enabled.
Print Assumptions all_comparisons.
End IMCExceptionEventComparison.
