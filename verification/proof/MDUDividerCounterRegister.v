From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel.
From NutProof Require ParameterizedRFTransitionCone TLBRegisterProjection MDURegisterTransport ActualFlatEdgeView ActualRegisterLane LoRFRegisterFacts.
Module MDUDividerCounterRegister.
Definition dp:=take 18224 lo_module_0_stmts.
Definition ds:=drop 18225 lo_module_0_stmts.
Definition cp:=take 18595 lo_module_0_stmts.
Definition cs:=drop 18596 lo_module_0_stmts.
Definition driver_body:fexpr VarOrder.T:=@Eprim_unop VarOrder.T(Uextr 5 0)(@Emux VarOrder.T(@Eref VarOrder.T 44393%num)(@Econst VarOrder.T(Fuint 6)(zeros 6))(@Eref VarOrder.T 44496%num)).
Definition reg:=MDURegisterTransport.MDURegisterTransport.inactive_register 44497%num (Fuint 6) 44394%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18224=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18224<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18595=@Sfcnct VarOrder.T 44497%num driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18595<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 44497%num driver_body::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:44497%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 44497%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 44497%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 44497%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 44497%num)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 6)(LoCircuit.LoCircuit.value driver_body(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 44497%num 6 44394%num dp ds cp cs driver_body declaration connection member before after tail.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 44497%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 have Same:=Some_inj Value. by rewrite -Same in Next.
Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 6)(LoCircuit.LoCircuit.value driver_body(ActualRegisterLane.ActualRegisterLane.lane_store v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)).
Proof.
 rewrite(MDURegisterTransport.MDURegisterTransport.current_carry v1 44497%num(Fuint 6)44394%num dp ds(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
Theorem actual_current_width choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 size(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=6.
Proof.
 by rewrite(actual_current choices _ _ _ _ _ _ _ v0 v1)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Print Assumptions actual_current_width.
Print Assumptions actual_next.
Print Assumptions actual_current.
End MDUDividerCounterRegister.
