from pathlib import Path
import re,json
root=Path(__file__).resolve().parents[1];model=(root/'proof/NutCoreModel.v').read_text()
ss={int(m[1]):m[2] for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$',model,re.M)}
nodes={int(m[1]):(pos,ast) for pos,ast in ss.items() if(m:=re.match(r'\(@Snode VarOrder.T \((\d+)%num\)',ast))}
seen=set()
def visit(i):
 if i in seen or i not in nodes:return
 seen.add(i)
 for ref in re.findall(r'\(@Eref VarOrder.T \((\d+)%num\)\)',nodes[i][1]):visit(int(ref))
visit(4280);visit(4282)
positions=sorted(nodes[i][0] for i in seen)
# Independent proof with exact local register-transition boundary.
s=(root/'proof/IBFLocalCountermodel.v').read_text()
s=s[:s.index('Local Transparent ibf101_counter_store')]
s=s.replace('IBF-local','TLB read-report').replace('IBF Snode','TLB read-report Snode').replace('ibf101','tlb_read').replace('IBFLocalCountermodel','TLBReadContract')
s=s.replace('LoFormalExpr LoFormalNodeEquations.','LoFormalExpr LoFormalNodeEquations LoFormalCircuit.')
s=re.sub(r'Definition tlb_read_cone : seq IC.stmt := .*?\.', 'Definition tlb_read_cone : seq IC.stmt := [::'+';'.join('lo_module_0_stmt_'+str(i) for i in positions)+'].',s,count=1)
s=re.sub(r'Definition tlb_read_positions : seq nat := .*?\.', 'Definition tlb_read_positions : seq nat := [::'+';'.join(map(str,positions))+'].',s,count=1)
front=[(4298,3,4),(3644,1,1),(3607,1,1),(3623,1,0),(3624,1,1),(4227,1,0),(4281,1,0)]
def bits(w,v):return '[::'+';'.join('true' if v>>i&1 else 'false'for i in range(w))+']'
s=re.sub(r'Definition tlb_read_frontier :[^\n]*\.', 'Definition tlb_read_frontier : seq (VarOrder.T * (fgtyp * bits)) := [::'+';'.join(f'(({i}%num), ({"Fclock" if i==3624 else "Fuint "+str(w)}, {bits(w,v)}))'for i,w,v in front)+'].',s,count=1,flags=re.S)
s+='''Local Transparent tlb_read_counter_store tlb_read_counter_types.
Module TR := LoFormalCircuit.LoFormalCircuit.
Definition tlb_read_register_drivers : seq IC.stmt :=
 [::lo_module_0_stmt_60766;lo_module_0_stmt_60767].
Definition tlb_read_register_declarations : seq IC.stmt :=
 [::lo_module_0_stmt_59911;lo_module_0_stmt_59912].
Definition tlb_read_register_ids : seq VarOrder.T := [::4227%num;4281%num].
Definition tlb_read_known := map fst (TE.elements tlb_read_counter_types).
Definition tlb_read_expected_next := Store.upd (4281%num) [::false] (Store.upd (4227%num) [::true] Store.empty).

(* At s_wait_resp with an accepted response, the exact generated RegNext
   drivers set the assertion's enable register to true and its valid register
   to false. This is a local transition contract, not a full-core trace. *)
Theorem tlb_read_wait_response_register_transition choices phase path :
 TR.register_drives choices phase path tlb_read_register_drivers tlb_read_register_ids
 tlb_read_known tlb_read_counter_store tlb_read_counter_types Store.empty = Some tlb_read_expected_next.
Proof. vm_compute. reflexivity. Qed.
Definition tlb_read_expected_fitted := Store.upd (4281%num) [::false] (Store.upd (4227%num) [::true] tlb_read_expected_next).
Theorem tlb_read_wait_response_register_fit choices phase path :
 TR.reset_and_fit choices phase path tlb_read_register_declarations tlb_read_known
 tlb_read_counter_store tlb_read_counter_types tlb_read_expected_next = Some tlb_read_expected_fitted.
Proof. vm_compute. reflexivity. Qed.
Theorem tlb_read_wait_response_next_values :
 Store.acc (4227%num) tlb_read_expected_fitted = [::true] /\\
 Store.acc (4281%num) tlb_read_expected_fitted = [::false].
Proof. split; vm_compute; reflexivity. Qed.
Example tlb_read_actual_ready_connection :
 lo_module_0_stmt_60736 = @Sfcnct VarOrder.T (3644%num) (@Econst VarOrder.T (Fuint 1) [::true]).
Proof. reflexivity. Qed.
Print Assumptions tlb_read_actual_ast.
Print Assumptions tlb_read_counter_satisfies_every_actual_node_equation.
Print Assumptions tlb_read_wait_response_register_transition.
Print Assumptions tlb_read_wait_response_register_fit.
Print Assumptions tlb_read_wait_response_next_values.
'''
s += 'Definition tlb_read_after_checker : Store.t * TE.env :=\n List.fold_left tlb_read_node_step\n [::lo_module_0_stmt_59913;lo_module_0_stmt_59914;lo_module_0_stmt_59915]\n (Store.upd (3623%num) [::false] tlb_read_expected_fitted, tlb_read_counter_types).\nTheorem tlb_read_after_wait_response_checker_fails choices phase path :\n IF.formal_value choices phase path (IF.PropertyEnable 2) lo_assert_2_enable\n tlb_read_after_checker.1 tlb_read_after_checker.2 = Some [::true] /\\\n IF.formal_value choices phase path (IF.PropertyPredicate 2) lo_assert_2_predicate\n tlb_read_after_checker.1 tlb_read_after_checker.2 = Some [::false].\nProof. split; vm_compute; reflexivity. Qed.\nPrint Assumptions tlb_read_after_wait_response_checker_fails.\n'
s += '\nDefinition tlb_read_correct_phase : Store.t * TE.env :=\n List.fold_left tlb_read_node_step tlb_read_cone\n (Store.upd (4298%num) [::false;true;false] tlb_read_initial_store, tlb_read_initial_types).\nTheorem tlb_read_accepting_read_phase_register_transition choices phase path :\n TR.register_drives choices phase path tlb_read_register_drivers tlb_read_register_ids\n tlb_read_known tlb_read_correct_phase.1 tlb_read_correct_phase.2 Store.empty =\n Some (Store.upd (4281%num) [::true] (Store.upd (4227%num) [::true] Store.empty)).\nProof. vm_compute. reflexivity. Qed.\nPrint Assumptions tlb_read_accepting_read_phase_register_transition.\n'
(root/'proof/TLBReadContract.v').write_text(s)
(root/'reports/tlb-read-contract.json').write_text(json.dumps(dict(model_sha256=__import__("hashlib").sha256(model.encode()).hexdigest(),positions=positions,frontier=front,register_drivers=[60766,60767],register_declarations=[59911,59912],boundary='Real generated local node and register-driving semantics; no complete successful core trace or reachability claim.'),indent=2))
