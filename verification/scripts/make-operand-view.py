from pathlib import Path
base=Path('verification/proof/ReferenceInstructionCommit.v').read_text()
header=base[:base.index('Module VC :=')].replace('ReferenceInstructionInputTypes','DUTOperandInputTypes').replace('reference_instruction_input','dut_operand')
header=header.replace('lo_module_0_stmt_54601;lo_module_0_stmt_55677;lo_module_0_stmt_55876','lo_module_0_stmt_21897;lo_module_0_stmt_21898;lo_module_0_stmt_56527;lo_module_0_stmt_56528;lo_module_0_stmt_21629;lo_module_0_stmt_21630').replace('54601;55677;55876','21897;21898;56527;56528;21629;21630')
helper=base[base.index(' have Types identifier'):base.index(' have T8602')].replace('reference_instruction_input','dut_operand_input').replace('32','64')
helper=helper.replace(' have Types identifier :','Lemma operand_type choices phase previous sample states (view:VC.edge_view choices phase previous sample states) identifier :').replace(' { move=> Member.','Proof. move=> Member.').replace('by rewrite Converted Initial. }','by rewrite Converted Initial. Qed.')
s=header+'Module VC := ActualFlatEdgeView.ActualFlatEdgeView.\n'+helper
for sink,mid,src,reg,node,conn,wire in [(41619,41415,7956,7574,21629,21897,56527),(41618,41413,7955,7572,21630,21898,56528)]:
 s+=f'''Theorem dut_operand_{sink}_from_register choices phase previous sample states
 (view:VC.edge_view choices phase previous sample states) :
 Store.acc ({sink}%num) (VC.C.current_values (VC.view_state view)) =
 DAC.fit (Fuint 64) (DAC.fit (Fuint 64) (extract 63 0
 (DAC.fit (Fuint 64) (Store.acc ({reg}%num) (VC.C.current_values (VC.view_state view)))))).
Proof.
 have Typ identifier : List.In (identifier,Fuint 64) dut_operand_input_runtime_wires -> TE.vtyp identifier (VC.view_types view)=Fuint 64 := operand_type choices phase previous sample states view identifier.
 have P st : List.In st dut_operand_connections -> List.In st (OX_C.pending lo_module_0_stmts) := dut_operand_connection_pending st.
 have Mwire : List.In lo_module_0_stmt_{wire} dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have Mnode : List.In lo_module_0_stmt_{node} dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have Mconn : List.In lo_module_0_stmt_{conn} dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have [word [Eval Wire]] := VC.view_connections view ({src}%num) (@Eref VarOrder.T ({reg}%num)) (P _ Mwire).
 change (Some (Store.acc ({reg}%num) (VC.C.current_values (VC.view_state view)))=Some word) in Eval.
 have Eq := Some_inj Eval. subst word.
 have Tsrc : TE.vtyp ({src}%num) (VC.view_types view)=Fuint 64 by apply Typ;cbn[dut_operand_input_runtime_wires List.In];tauto.
 rewrite Tsrc in Wire.
 have Node := VC.view_nodes view ({mid}%num) (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T ({src}%num))) (P _ Mnode).
 have [NT NV] := dut_add64_node_legacy_value _ _ _ _ _ _ _ Node (Logic.eq_refl true).
 change (Store.acc ({mid}%num) (VC.C.current_values (VC.view_state view))=DAC.fit (Fuint 64) (extract 63 0 (Store.acc ({src}%num) (VC.C.current_values (VC.view_state view))))) in NV.
 have [out [EvalOut Out]] := VC.view_connections view ({sink}%num) (@Eref VarOrder.T ({mid}%num)) (P _ Mconn).
 change (Some (Store.acc ({mid}%num) (VC.C.current_values (VC.view_state view)))=Some out) in EvalOut.
 have EqOut := Some_inj EvalOut. subst out.
 have Tsink : TE.vtyp ({sink}%num) (VC.view_types view)=Fuint 64 by apply Typ;cbn[dut_operand_input_runtime_wires List.In];tauto.
 by rewrite Out Tsink NV Wire.
Qed.
Print Assumptions dut_operand_{sink}_from_register.
'''
Path('verification/proof/DUTOperandRegisterView.v').write_text(s)
