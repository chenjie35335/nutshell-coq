From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel.
From NutProof Require TLBRegisterProjection MDURegisterTransport ActualFlatEdgeView ActualRegisterLane LoRFRegisterFacts.
Module MDUDividerRegister44505.
Definition dp:=take 18212 lo_module_0_stmts.
Definition ds:=drop 18213 lo_module_0_stmts.
Definition cp:=take 18591 lo_module_0_stmts.
Definition cs:=drop 18592 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.MDURegisterTransport.inactive_register 44505%num (Fuint 1) 44394%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18212=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18212<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18591=@Sfcnct VarOrder.T 44505%num(@Eref VarOrder.T 44504%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18591<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 44505%num(@Eref VarOrder.T 44504%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:44505%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 44505%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 44505%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 44505%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 44505%num)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44505%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44504%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.MDURegisterTransport.reference_next view 44505%num (Fuint 1) 44394%num dp ds cp cs 44504%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 44505%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44504%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.MDURegisterTransport.current_carry v1 44505%num (Fuint 1) 44394%num dp ds (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
Print Assumptions actual_current.
End MDUDividerRegister44505.
