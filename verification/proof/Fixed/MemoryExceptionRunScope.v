From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts LoRootInstances ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortObservation MemoryCertificate MemoryObservation MemoryEventActual.
Module MemoryExceptionRunScope.
Import ActualFlatEdgeView CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ProtocolRun ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition id (load:bool):=if load then 87 else 84.
Definition gate (load:bool):=if load then lo_assert_87_enable else lo_assert_84_enable.
Definition test (load:bool):=if load then 10115%num else 10108%num.
Definition checking load choices phase state :=
 P.expr_true choices phase [::] (F.PropertyEnable (id load))
   lo_module_0_ports lo_module_0_stmts (gate load) state.
Definition claim load choices phase states :=
 P.all_instances generated_lo_circuit 0%num (id load) choices phase (gate load)
  (@Eref VarOrder.T (test load)) states.
(* The reference request and the checker reset are precisely the original
   gate. A conflicting EX event can reach this observation only if it was
   accepted and neither of the two pipeline registers was reset. *)
Definition separate stores :=
 match stores with
 | _::w::v::_ =>
    is_zero (Store.acc 76042%num w)=true ->
    is_zero (Store.acc 76042%num v)=true ->
    lsb (Store.acc 75994%num v)=true ->
    foldr orb false (Store.acc 78466%num v)=false /\
    foldr orb false (Store.acc 78542%num v)=false
 | _ => True
 end.
Definition supported load choices inputs result :=
 forall init stores state, initial_run choices inputs init ->
 RFObservation.logged choices init (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 checking load choices (R.observation_phase inputs) state -> separate stores.
Lemma local_rule a b c d e :
 (~~(a && (b && ((d || e) && c)))=true <->
  (a=true -> b=true -> c=true -> d=false /\ e=false)).
Proof. by destruct a,b,c,d,e;intuition discriminate. Qed.
Lemma timing stores : ~~MemoryEventActual.delivered stores=true <-> separate stores.
Proof.
 destruct stores as [|u [|w [|v past]]];try exact (conj (fun _=>I) (fun _=>Logic.eq_refl)).
 - change (~~(MemoryEventActual.warm w && false)=true <-> True).
   rewrite andbF. exact (conj (fun _=>I) (fun _=>Logic.eq_refl)).
 exact (local_rule _ _ _ _ _).
Qed.
Lemma predicate_type load :
 TE.vtyp (test load) S.canonical=Fuint 1.
Proof.
 have In:List.In (test load) MemoryCertificate.MemoryCertificate.comparisons.
 { destruct load;[do 2 right;by left|by left]. }
 have /andP [_ K]:=MemoryCertificate.MemoryCertificate.checked.
 have Key:=eqP (N.all_list_member _ _ _ _ K In).
 exact (S.predicate_type (test load) Key).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma decoded load bit : Store.acc 9942%num s=[::bit] ->
 Store.acc (test load) s=[::~~bit].
Proof.
 move=> Bit.
 have NE:LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (test load)
    (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 9942%num) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply (S.nodes snap). apply MemoryObservation.MemoryObservation.member.
   apply MemoryObservation.MemoryObservation.subset.
   destruct load;[do 14 right;by left|do 13 right;by left]. }
 have [_ V]:=node_legacy _ _ _ _ _ _ _ NE Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (MemoryObservation.MemoryObservation.type1 snap _ ltac:(right;by left)) Bit in V.
 rewrite V. by destruct bit.
Qed.
Lemma edge sample initial xs stores load :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some initial ->
 RFObservation.logged choices initial xs states stores ->
 (claim load choices phase states <-> (checking load choices phase state -> separate stores)).
Proof.
 move=> Init Log.
 have V:=MemoryEventActual.signal _ _ _ Init _ _ _ _ _ _ Log snap.
 have Data:=decoded load _ V.
 unfold claim. refine (iff_trans (instance_free_all_instances_at_root 0%num [::lo_module_0]
  lo_module_0_ports lo_module_0_stmts (id load) choices phase (gate load)
  (@Eref VarOrder.T (test load)) states nutcore_top_lookup nutcore_instance_free) _). rewrite (S.root snap).
 split.
 - move=> Checked On. have [_ TrueBit]:=Checked On.
   change (Some (Store.acc (test load) s)=Some [::true]) in TrueBit.
   rewrite Data in TrueBit. injection TrueBit as H. exact (proj1 (timing stores) H).
 move=> Guard On. split.
 - have TypeBit := predicate_type load. unfold S.canonical,S.base in TypeBit. exact TypeBit.
 change (Some (Store.acc (test load) s)=Some [::true]).
 by rewrite Data (proj2 (timing stores) (Guard On)).
Qed.
End Runtime.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem run_iff load :
 claim load choices (R.observation_phase inputs) (C.final_state result) <->
 supported load choices inputs result.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check init stores state Init Log Root.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
   exact (proj1 (edge Snap _ _ _ _ load Init Log) Check).
 move=> Scope.
 have [r [stores [At [[init [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (edge Snap _ _ _ _ load Init Log) (Scope _ _ _ Init Log (S.root Snap))).
Qed.
Theorem assert84_iff :
 lo_assert_backend_wbu_checker_checker_assert_3_84 choices (R.observation_phase inputs) (C.final_state result) <->
 supported false choices inputs result.
Proof. exact (run_iff false). Qed.
Theorem assertion84 :
 supported false choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_3_84 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assert84_iff). Qed.
Theorem assert87_iff :
 lo_assert_backend_wbu_checker_checker_assert_87 choices (R.observation_phase inputs) (C.final_state result) <->
 supported true choices inputs result.
Proof. exact (run_iff true). Qed.
Theorem assertion87 :
 supported true choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_87 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assert87_iff). Qed.
End Run.
End MemoryExceptionRunScope.
Print Assumptions MemoryExceptionRunScope.assert84_iff.
Print Assumptions MemoryExceptionRunScope.assertion84.
Print Assumptions MemoryExceptionRunScope.assert87_iff.
Print Assumptions MemoryExceptionRunScope.assertion87.
