From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane.
From NutProof Require ParameterizedRFTransitionCone.
From NutProof Require ReferenceTValCSRBindings.
From NutProof Require IMCExceptionReferenceTValBindings.

Module IMCExceptionReferenceTVal.
Import IMCExceptionReferenceTValBindings.IMCExceptionReferenceTValBindings.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

Lemma seq_In {A:eqType} (x:A) (xs:seq A) : x \in xs -> List.In x xs.
Proof.
 elim: xs=>[|a tail IH]; first by [].
 rewrite in_cons. move/orP=>[/eqP E|H]; first by subst a; left.
 right. exact (IH H).
Qed.
Lemma member i : i < size statements ->
 List.In (nth (@Sskip VarOrder.T) statements i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Bound. apply pending. exact (nth_list_member _ _ _ _ Bound). Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
Local Notation typed := (node_type view).

Lemma mux i dst guard a b :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Snode VarOrder.T dst
    (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 a \in targets -> b \in targets ->
 Store.acc dst wires = low 64 (if is_zero (Store.acc guard wires) then Store.acc b wires else Store.acc a wires).
Proof.
 move=>Bound Entry /seq_In Left /seq_In Right.
 have In:=member i Bound. rewrite Entry in In.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (typed a Left) (typed b Right) !zext0 in Value.
 rewrite Value. case:(is_zero (Store.acc guard wires)); apply fit_uint_low.
Qed.
Lemma alias i dst src :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Snode VarOrder.T dst (@Eref VarOrder.T src) ->
 src \in targets -> Store.acc dst wires = low 64 (Store.acc src wires).
Proof.
 move=>Bound Entry /seq_In Typed.
 have In:=member i Bound. rewrite Entry in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
 rewrite value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 by rewrite (typed src Typed) fit_uint_low in V.
Qed.
Lemma wire i dst src :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Sfcnct VarOrder.T dst (@Eref VarOrder.T src) ->
 (dst,Fuint 64) \in fields -> Store.acc dst wires = low 64 (Store.acc src wires).
Proof.
 move=>Bound Entry /seq_In Typed.
 have In:=member i Bound. rewrite Entry in In.
 rewrite (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view dst src 64 In
   (field_type view _ _ Typed)). exact (fit_uint_low 64 _).
Qed.
Definition no_csr_instruction(store:Store.t):Prop:=
 is_zero(Store.acc 19917%num store)=true /\
 is_zero(Store.acc 18992%num store)=true /\
 is_zero(Store.acc 18066%num store)=true /\
 is_zero(Store.acc 17133%num store)=true /\
 is_zero(Store.acc 16207%num store)=true /\
 is_zero(Store.acc 15276%num store)=true.
Definition ordinary (store:Store.t) : Prop :=
 is_zero (Store.acc 9772%num store)=false ->
 is_zero (Store.acc 14810%num store)=true /\ no_csr_instruction store.

Lemma old_alias i dst src :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Snode VarOrder.T dst (@Eref VarOrder.T src) ->
 (src,Fuint 64) \in fields -> Store.acc dst wires = low 64 (Store.acc src wires).
Proof.
 move=>Bound Entry /seq_In Typed.
 have In:=member i Bound. rewrite Entry in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
 rewrite value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 by rewrite (field_type view _ _ Typed) fit_uint_low in V.
Qed.

Lemma old_values :
 Store.acc 14642%num wires = low 64 (Store.acc 9653%num wires) /\
 Store.acc 14716%num wires = low 64 (Store.acc 9665%num wires).
Proof.
 rewrite (old_alias 23 14642%num 9654%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 67 9654%num 9653%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (old_alias 0 14716%num 9666%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 66 9666%num 9665%num Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Lemma software :
 no_csr_instruction wires ->
 Store.acc 14815%num wires = low 64 (Store.acc 14642%num wires) /\
 Store.acc 14808%num wires = low 64 (Store.acc 19933%num wires).
Proof.
 move=>[A [B [C [D [E F]]]]].
 rewrite (mux 35 14815%num 15276%num 15296%num 15295%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 33 15295%num 16207%num 16227%num 16226%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 31 16226%num 17133%num 17153%num 17152%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 29 17152%num 18066%num 18086%num 18085%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 27 18085%num 18992%num 19012%num 19011%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 25 19011%num 19917%num 19927%num 14642%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 34 14808%num 15276%num 15308%num 15307%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 32 15307%num 16207%num 16239%num 16238%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 30 16238%num 17133%num 17165%num 17164%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 28 17164%num 18066%num 18098%num 18097%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 26 18097%num 18992%num 19024%num 19023%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 24 19023%num 19917%num 19934%num 19933%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         A B C D E F.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Lemma ports :
 Store.acc 8960%num wires=low 64 (Store.acc 14562%num wires) /\
 Store.acc 8981%num wires=low 64 (Store.acc 14566%num wires).
Proof.
 rewrite (wire 65 8960%num 9804%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 63 9804%num 10183%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (alias 41 10183%num 14562%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 64 8981%num 9816%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 62 9816%num 10189%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (alias 40 10189%num 14566%num Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Lemma ordinary_ports :
 ordinary wires ->
 (is_zero (Store.acc 9772%num wires)=false ->
  Store.acc 19933%num wires=low 64 (Store.acc 14716%num wires)) ->
 Store.acc 8960%num wires=low 64 (Store.acc 9653%num wires) /\
 Store.acc 8981%num wires=low 64 (Store.acc 9665%num wires).
Proof.
 move=>Ord Jumps.
 have [S M]:=ports. have [OS OM]:=old_values.
 rewrite S M
         (mux 39 14562%num 9772%num 14643%num 14642%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 38 14566%num 9772%num 14717%num 14716%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 case Valid:(is_zero (Store.acc 9772%num wires)).
 - by rewrite OS OM !(low_low _ (leqnn 64)).
 have [NoEvent NoCSR]:=Ord Valid.
 have [SoftS SoftM]:=software NoCSR.
 rewrite (mux 36 14643%num 14810%num 14816%num 14815%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 37 14717%num 14810%num 14809%num 14808%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         NoEvent SoftS SoftM (Jumps Valid) OS OM.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Lemma machine_ports :
 is_zero (Store.acc 9772%num wires)=false ->
 is_zero (Store.acc 14810%num wires)=false ->
 is_zero (Store.acc 14872%num wires)=true ->
 is_zero (Store.acc 14895%num wires)=true ->
 is_zero (Store.acc 14904%num wires)=false ->
 Store.acc 8960%num wires=low 64 (Store.acc 14815%num wires) /\
 Store.acc 8981%num wires=low 64 (Store.acc 14906%num wires).
Proof.
 move=>V E M X Y.
 have [S T]:=ports.
 rewrite S T
         (mux 39 14562%num 9772%num 14643%num 14642%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 38 14566%num 9772%num 14717%num 14716%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         V
         (mux 36 14643%num 14810%num 14816%num 14815%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 37 14717%num 14810%num 14809%num 14808%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         E
         (mux 46 14816%num 14872%num 14878%num 14815%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 47 14809%num 14872%num 14808%num 14871%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         M
         (mux 48 14871%num 14895%num 14899%num 14898%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         X
         (mux 49 14898%num 14904%num 14906%num 14808%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         Y.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
End Actual.
Print Assumptions ordinary_ports.
Print Assumptions machine_ports.
End IMCExceptionReferenceTVal.

Module IMCExceptionReferenceTValNext.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceTValCSRBindings.ReferenceTValCSRBindings.
Import IMCExceptionReferenceTVal.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation saved := (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Local Notation te := (ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
Lemma reset_source k : Store.acc (seed k) wires=zeros 64.
Proof.
 destruct k; cbn [seed].
 - have In:List.In lo_module_0_stmt_54290 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
      by exact (member 44 Logic.eq_refl).
   unfold lo_module_0_stmt_54290 in In.
   have [_ Zero]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
   change (Store.acc 10126%num wires=zeros 64) in Zero.
   by rewrite (IMCExceptionReferenceTVal.alias view 45 9805%num 10126%num Logic.eq_refl Logic.eq_refl Logic.eq_refl) Zero.
 - have In:List.In lo_module_0_stmt_54278 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
      by exact (member 42 Logic.eq_refl).
   unfold lo_module_0_stmt_54278 in In.
   have [_ Zero]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
   change (Store.acc 10132%num wires=zeros 64) in Zero.
   by rewrite (IMCExceptionReferenceTVal.alias view 43 9817%num 10132%num Logic.eq_refl Logic.eq_refl Logic.eq_refl) Zero.
Qed.
Theorem next_output k :
 Store.acc (reg k) saved = if is_zero (Store.acc 8902%num wires)
 then Store.acc (output k) wires else zeros 64.
Proof.
 have Seed:TE.vtyp (seed k) te=Fuint 64.
 { apply (IMCExceptionReferenceTValBindings.IMCExceptionReferenceTValBindings.node_type view).
   apply seq_In. destruct k; reflexivity. }
 have [word [Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   (reg k) 64 8903%num (decl_prefix k) (decl_suffix k) (drive_prefix k) (drive_suffix k)
   (driver k) (decl_split k) (drive_split k) (is_reg k) (decl_before k) (decl_after k) (drive_after k).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (driver k) choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody (reg k)) (ActualRegisterLane.ActualRegisterLane.lane_store view)
   te ltac:(destruct k; reflexivity)) in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Alias : TE.vtyp (ReferenceTValCSRBindings.ReferenceTValCSRBindings.alias k) te=Fuint 64.
 { apply (IMCExceptionReferenceTValBindings.IMCExceptionReferenceTValBindings.field_type view). apply seq_In. destruct k; reflexivity. }
 unfold driver in Saved.
 rewrite (value_mux64 (@Eref VarOrder.T 8902%num) (@Eref VarOrder.T (seed k))
          (@Eref VarOrder.T (ReferenceTValCSRBindings.ReferenceTValCSRBindings.alias k))
          (ActualRegisterLane.ActualRegisterLane.lane_store view) te Seed Alias) !value_ref fit_uint_low in Saved.
 rewrite Saved (reset_source k).
 case:(is_zero (Store.acc 8902%num wires)); last by reflexivity.
 destruct k; cbn [output ReferenceTValCSRBindings.ReferenceTValCSRBindings.alias].
 - symmetry. exact (wire view 65 8960%num 9804%num Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 - symmetry. exact (wire view 64 8981%num 9816%num Logic.eq_refl Logic.eq_refl Logic.eq_refl).
Qed.

Theorem reset :
 is_zero (Store.acc 8902%num wires)=false ->
 Store.acc 9653%num saved=zeros 64 /\ Store.acc 9665%num saved=zeros 64.
Proof.
 move=>R. have S:=next_output K.STVal. have M:=next_output K.MTVal.
 rewrite R in S. rewrite R in M. exact (conj S M).
Qed.
Theorem reset_clear :
 is_zero (Store.acc 8902%num wires)=true ->
 Store.acc 9653%num saved=Store.acc 8960%num wires /\
 Store.acc 9665%num saved=Store.acc 8981%num wires.
Proof.
 move=>R. have S:=next_output K.STVal. have M:=next_output K.MTVal.
 rewrite R in S. rewrite R in M. exact (conj S M).
Qed.
End Actual.
Print Assumptions next_output.
Print Assumptions reset.
Print Assumptions reset_clear.
End IMCExceptionReferenceTValNext.
