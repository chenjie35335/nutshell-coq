#!/usr/bin/env python3
"""Generate explicit actual-AST five-FU payload transport certificates.
Does not alter the generated NutCore model or shared proof modules.
"""
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'proof'
HEAD='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
'''
lanes=['AluLane','LsuLane','MduLane','CsrLane','MouLane']
regs=[7452,7450,7448,7446,7444]
ports=[8260,8259,8258,8257,8255]
observed=[7863,7862,7861,7860,7859]
muxes=[7451,7449,7447,7445,7443]
def write(name,text):
    # Avoid copying large proof-module aliases in the two downstream modules.
    if name in ('WBUFiveLaneSelection', 'WBUFiveLaneContract'):
        for alias, target in [('B','WBUFiveLaneBindings.WBUFiveLaneBindings'),
                              ('K','WBUFiveLaneCapture.WBUFiveLaneCapture'),
                              ('S','WBUFiveLaneSelection.WBUFiveLaneSelection'),
                              ('P','ALUWritebackPipelineContracts.ALUWritebackPipelineContracts')]:
            text=text.replace(f'Module {alias} := {target}.\n','')
            text=text.replace(alias+'.',target+'.')
    (OUT/(name+'.v')).write_text(text)
def finite(name,values,typ='VarOrder.T'):
 return 'Definition '+name+' (l:lane) : '+typ+' := match l with\n'+''.join(' | '+l+' => '+v+'\n' for l,v in zip(lanes,values))+' end.\n'
def ids(name,vals): return finite(name,['('+str(v)+'%num)' for v in vals])

s=HEAD+'''From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion
 LoRFRegisterFacts TLBRegisterProjection ALUWritebackPipelineContracts.
Module WBUFiveLaneBindings.
Module C := LoCircuit.LoCircuit.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module S := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module P := ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.
Strategy -100 [nut_pending nut_initial_known].
Inductive lane := AluLane | LsuLane | MduLane | CsrLane | MouLane.
'''
s+=finite('code',[str(i) for i in range(5)],'nat')+ids('reg',regs)+ids('commit_port',ports)+ids('observed_port',observed)+ids('capture_node',muxes)
s+='''Definition lane_of_nat (fu:nat) : lane :=
 match fu with 0=>AluLane | 1=>LsuLane | 2=>MduLane | 3=>CsrLane | _=>MouLane end.
Lemma lane_of_nat_code fu : fu < 5 -> code (lane_of_nat fu) = fu.
Proof. destruct fu as [|[|[|[|[|fu]]]]]; cbn; move=> Bound; try reflexivity; discriminate Bound. Qed.
'''
for side,start in [('decl',56170),('drive',56837)]:
 s+=finite(side+'_position',[str(start+i) for i in range(5)],'nat')
 s+=f'Definition {side}_prefix (l:lane) := take ({side}_position l) lo_module_0_stmts.\n'
 s+=f'Definition {side}_suffix (l:lane) := drop ({side}_position l).+1 lo_module_0_stmts.\n'
s+='''Lemma decl_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (decl_position l) =
 @Sreg VarOrder.T (E.inactive_self_register (reg l) 64 (1298%num)).
Proof. destruct l; first exact P.pipe_decl_nth. all: vm_compute; reflexivity. Qed.
Lemma drive_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position l) =
 @Sfcnct VarOrder.T (reg l) (@Eref VarOrder.T (capture_node l)).
Proof. destruct l; first exact P.pipe_drive_nth. all: vm_compute; reflexivity. Qed.
Lemma decl_bound l : decl_position l < size lo_module_0_stmts.
Proof. destruct l; first exact P.pipe_decl_bound. all: vm_compute; reflexivity. Qed.
Lemma drive_bound l : drive_position l < size lo_module_0_stmts.
Proof. destruct l; first exact P.pipe_drive_bound. all: vm_compute; reflexivity. Qed.
Lemma decl_split l : lo_module_0_stmts = decl_prefix l ++
 @Sreg VarOrder.T (E.inactive_self_register (reg l) 64 (1298%num)) :: decl_suffix l.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound l)) (decl_nth l). reflexivity. Qed.
Lemma drive_split l : lo_module_0_stmts = drive_prefix l ++
 @Sfcnct VarOrder.T (reg l) (@Eref VarOrder.T (capture_node l)) :: drive_suffix l.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound l)) (drive_nth l). reflexivity. Qed.
Lemma reg_member l : reg l \\in C.reg_ids lo_module_0_stmts.
Proof. destruct l; first exact P.pipe_is_register. all: vm_compute; reflexivity. Qed.
Lemma decl_before l : all (E.reg_outside (reg l)) (decl_prefix l) = true.
Proof. destruct l; first exact P.pipe_no_earlier_decl. all: vm_compute; reflexivity. Qed.
Lemma decl_after l : all (E.reg_outside (reg l)) (decl_suffix l) = true.
Proof. destruct l; first exact P.pipe_no_later_decl. all: vm_compute; reflexivity. Qed.
Lemma drive_after l : all (register_outside (reg l)) (drive_suffix l) = true.
Proof. destruct l; first exact P.pipe_no_later_drive. all: vm_compute; reflexivity. Qed.
Lemma initial_known l : reg l \\in nut_initial_known.
Proof. destruct l; first exact P.pipe_initial_known. all: vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (S.outside_targets (reg l)) (C.pending lo_module_0_stmts).
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (reg l) Member
   (N.mem_to_list_in _ _ (initial_known l))).
Qed.
'''
pos=list(range(56232,56237))+list(range(56613,56618))+[55734,55735,55736,55737,55738,55756,55866,56465]
s+='Definition positions := [::'+';'.join(map(str,pos))+'].\n'
s+='Definition statements : seq C.stmt := [::'+';'.join('lo_module_0_stmt_'+str(i) for i in pos)+'].\n'
s+='''Lemma actual_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ready_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~(v \\in C.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -actual_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pending st : List.In st statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (N.all_list_member _ _ _ _ ready_filter Member).
Qed.
Lemma capture_pending l : List.In (@Snode VarOrder.T (capture_node l)
 (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (commit_port l)) (@Eref VarOrder.T (reg l)))) (C.pending lo_module_0_stmts).
Proof. apply pending. destruct l; cbn [capture_node commit_port reg statements List.In]; tauto. Qed.
Lemma observed_pending l : List.In (@Sfcnct VarOrder.T (observed_port l)
 (@Eref VarOrder.T (reg l))) (C.pending lo_module_0_stmts).
Proof. apply pending. destruct l; cbn [observed_port reg statements List.In]; tauto. Qed.
'''
fields=[(i,64) for i in regs+ports+observed+[8024,8025]]+[(7879,3)]
s+='Definition fields : seq (VarOrder.T * fgtyp) := [::'+';'.join(f'({i}%num,Fuint {w})' for i,w in fields)+'].\n'
s+='''Lemma initial_types : all (fun kv => TE.vtyp kv.1 (C.type_env lo_module_0_ports lo_module_0_stmts) == kv.2) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv => all (X.type_node_outside kv.1) lo_module_0_stmts) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reg_field l : List.In (reg l,Fuint 64) fields.
Proof. destruct l; cbn [reg fields List.In]; tauto. Qed.
Lemma commit_field l : List.In (commit_port l,Fuint 64) fields.
Proof. destruct l; cbn [commit_port fields List.In]; tauto. Qed.
Lemma observed_field l : List.In (observed_port l,Fuint 64) fields.
Proof. destruct l; cbn [observed_port fields List.In]; tauto. Qed.
Print Assumptions decl_split.
Print Assumptions drive_split.
Print Assumptions pending_frame.
Print Assumptions capture_pending.
Print Assumptions observed_pending.
End WBUFiveLaneBindings.
'''
write('WBUFiveLaneBindings',s)

s=HEAD+'''From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUFiveLaneBindings ALUWritebackPipelineContracts.
Module WBUFiveLaneCapture.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := WBUFiveLaneBindings.WBUFiveLaneBindings.
Module C := LoCircuit.LoCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:A.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) B.fields -> TE.vtyp id (A.view_types view) = typ.
Proof.
 move=> Member. apply L.lane_type_from_frame.
 - apply/eqP. exact (N.all_list_member _ _ _ _ B.initial_types Member).
 - exact (N.all_list_member _ _ _ _ B.type_frames Member).
Qed.
Theorem capture_lane {choices phase previous inputs states}
 (view:A.edge_view choices phase previous inputs states) l :
 is_zero (Store.acc (8256%num) (L.lane_store view)) = false ->
 Store.acc (B.reg l) (C.next_registers (A.view_state view)) =
 C.fit (Fuint 64) (Store.acc (B.commit_port l) (L.lane_store view)).
Proof.
 move=> Capture.
 exact (L.lane_enabled_capture view (B.reg l) 64 (1298%num) (B.capture_node l)
 (8256%num) (B.commit_port l) (B.decl_prefix l) (B.decl_suffix l) (B.drive_prefix l) (B.drive_suffix l)
 (B.decl_split l) (B.drive_split l) (B.reg_member l) (B.decl_before l) (B.decl_after l) (B.drive_after l)
 (B.capture_pending l) (field_type view _ _ (B.reg_field l)) (field_type view _ _ (B.commit_field l)) Capture).
Qed.
Theorem lane_two_views choices p0 p1 older i0 s0 i1 s1
 (before:A.edge_view choices p0 older i0 s0)
 (after:A.edge_view choices p1 s0 i1 s1) l :
 is_zero (Store.acc (8256%num) (L.lane_store before)) = false ->
 Store.acc (B.reg l) (L.lane_store after) =
 C.fit (Fuint 64) (Store.acc (B.commit_port l) (L.lane_store before)).
Proof.
 move=> Capture.
 have Carry := L.lane_current_carry after (B.reg l) 64 (1298%num)
 (B.decl_prefix l) (B.decl_suffix l) (A.view_state before) (A.view_root before)
 (B.decl_split l) (B.decl_after l) (B.pending_frame l).
 rewrite Carry. exact (capture_lane before l Capture).
Qed.
Print Assumptions field_type.
Print Assumptions capture_lane.
Print Assumptions lane_two_views.
End WBUFiveLaneCapture.
'''
write('WBUFiveLaneCapture',s)

s=HEAD+'''From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUFiveLaneBindings WBUFiveLaneCapture DUTAdd64Cone WBUALUSelection WBUALUWireFacts.
Module WBUFiveLaneSelection.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := WBUFiveLaneBindings.WBUFiveLaneBindings.
Module K := WBUFiveLaneCapture.WBUFiveLaneCapture.
Module C := LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts.
(* The invalid base lane is never replaced by zero. For non-ALU selectors,
   the first matching mux excludes that arbitrary fallback from the result. *)
'''
for k,stmt,sink,left,right in [(1,55735,8625,7862,8626),(2,55736,8624,7861,8625),(3,55737,8623,7860,8624),(4,55738,8612,7859,8623)]:
 s+=f'''Lemma mux_{stmt} l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_{stmt} ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp ({left}%num) te = Fuint 64 ->
 TE.vtyp ({right}%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 (B.code l) ->
 Store.acc ({sink}%num) store = C.fit (Fuint 64)
 (Store.acc (if B.code l == {k} then ({left}%num) else ({right}%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
'''
 for i in range(5):
  chosen=left if i==k else right
  s+=f''' - cbn [B.code] in Selected |- *.
   cbn [DAF.formal_value DAF.formal_value_at DAL.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc ({chosen}%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [DAL.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
'''
 s+='Qed.\n'
s+='''Lemma selected_lane l choices phase path te store :
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7863%num) te = Fuint 64 ->
 TE.vtyp (7862%num) te = Fuint 64 ->
 TE.vtyp (7861%num) te = Fuint 64 ->
 TE.vtyp (7860%num) te = Fuint 64 ->
 TE.vtyp (7859%num) te = Fuint 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55734 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55735 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55736 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55737 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55738 ->
 Store.acc (7879%num) store = from_nat 3 (B.code l) ->
 TE.vtyp (8612%num) te = Fuint 64 /\\
 Store.acc (8612%num) store = C.fit (Fuint 64) (Store.acc (B.observed_port l) store).
Proof.
 move=> SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected.
 have T0 := proj1 E0. cbn [DAL.type_of_fexpr] in T0. rewrite L0 in T0.
 have T1 := proj1 E1. cbn [DAL.type_of_fexpr] in T1. rewrite L1 T0 in T1.
 have T2 := proj1 E2. cbn [DAL.type_of_fexpr] in T2. rewrite L2 T1 in T2.
 have T3 := proj1 E3. cbn [DAL.type_of_fexpr] in T3. rewrite L3 T2 in T3.
 have T4 := proj1 E4. cbn [DAL.type_of_fexpr] in T4. rewrite L4 T3 in T4.
 split; first exact T4.
 have V1 := mux_55735 l choices phase path te store E1 SelectorType L1 T0 Selected.
 have V2 := mux_55736 l choices phase path te store E2 SelectorType L2 T1 Selected.
 have V3 := mux_55737 l choices phase path te store E3 SelectorType L3 T2 Selected.
 have V4 := mux_55738 l choices phase path te store E4 SelectorType L4 T3 Selected.
 destruct l.
 - exact (wbu_alu_selected_lane choices phase path te store
     SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected).
 - cbn [B.code] in V1,V2,V3,V4. cbn [B.observed_port].
   rewrite V4 V3 V2 V1 !wbu_fit64_idempotent. reflexivity.
 - cbn [B.code] in V2,V3,V4. cbn [B.observed_port].
   rewrite V4 V3 V2 !wbu_fit64_idempotent. reflexivity.
 - cbn [B.code] in V3,V4. cbn [B.observed_port].
   rewrite V4 V3 !wbu_fit64_idempotent. reflexivity.
 - cbn [B.code] in V4. cbn [B.observed_port]. exact V4.
Qed.
Ltac field := apply K.field_type; cbn [B.fields List.In]; tauto.
Ltac pending := apply B.pending; cbn [B.statements List.In]; tauto.
Theorem selected_data {choices phase previous inputs states}
 (view:A.edge_view choices phase previous inputs states) l :
 Store.acc (7879%num) (L.lane_store view) = from_nat 3 (B.code l) ->
 Store.acc (8025%num) (L.lane_store view) =
 C.fit (Fuint 64) (Store.acc (B.reg l) (L.lane_store view)).
Proof.
 move=> Selected.
'''
for i,w in [(7879,3)]+[(i,64) for i in observed+[8024,8025]]:
 s+=f' have T{i} : TE.vtyp ({i}%num) (A.view_types view) = Fuint {w} by field.\n'
for n in [55734,55735,55736,55737,55738,55756]:
 s+=f''' have M{n} : List.In lo_module_0_stmt_{n} (C.pending lo_module_0_stmts) by pending.
 have E{n} := A.view_nodes view _ _ M{n}.
'''
s+=''' have [T8612 SelectedLane] := selected_lane l choices phase [::] (A.view_types view)
 (L.lane_store view) T7879 T7863 T7862 T7861 T7860 T7859
 E55734 E55735 E55736 E55737 E55738 Selected.
 have OutputNode := wbu_uint64_node_ref choices phase [::] (A.view_types view)
 (L.lane_store view) (8610%num) (8612%num) E55756 T8612.
 have M55866 : List.In lo_module_0_stmt_55866 (C.pending lo_module_0_stmts) by pending.
 have M56465 : List.In lo_module_0_stmt_56465 (C.pending lo_module_0_stmts) by pending.
 have V8024 := L.lane_reference_connection view (8024%num) (8610%num) 64 M55866 T8024.
 have V8025 := L.lane_reference_connection view (8025%num) (8024%num) 64 M56465 T8025.
 have LaneType := K.field_type view _ _ (B.observed_field l).
 have LaneAlias := L.lane_reference_connection view (B.observed_port l) (B.reg l) 64
 (B.observed_pending l) LaneType.
 rewrite V8025 V8024 OutputNode SelectedLane LaneAlias !wbu_fit64_idempotent. reflexivity.
Qed.
Print Assumptions selected_lane.
Print Assumptions selected_data.
End WBUFiveLaneSelection.
'''
write('WBUFiveLaneSelection',s)

s=HEAD+'''From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUFiveLaneBindings WBUFiveLaneCapture WBUFiveLaneSelection WBUControlFields
 ALUWritebackPipelineContracts.
Module WBUFiveLaneContract.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := WBUFiveLaneBindings.WBUFiveLaneBindings.
Module K := WBUFiveLaneCapture.WBUFiveLaneCapture.
Module S := WBUFiveLaneSelection.WBUFiveLaneSelection.
Module C := LoCircuit.LoCircuit.
Module P := ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
(* Captured data only. This theorem neither identifies a legal instruction nor
   asserts a valid architectural writer or an ALU/LSU/MDU/CSR ISA effect. *)
Theorem captured_lane_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 (before:A.edge_view choices p0 older i0 s0)
 (after:A.edge_view choices p1 s0 i1 s1) l :
 is_zero (Store.acc (8256%num) (L.lane_store before)) = false ->
 Store.acc (7967%num) (L.lane_store before) = from_nat 3 (B.code l) ->
 Store.acc (8025%num) (L.lane_store after) =
 C.fit (Fuint 64) (Store.acc (B.commit_port l) (L.lane_store before)).
Proof.
 move=> Capture FU.
 have [FuCaptured _] := WBUControlFields.WBUControlFields.control_fields_two_views
 choices p0 p1 older i0 s0 i1 s1 before after Capture.
 have Selected : Store.acc (7879%num) (L.lane_store after) = from_nat 3 (B.code l).
 { rewrite FuCaptured FU. destruct l; reflexivity. }
 have Data := S.selected_data after l Selected.
 have Carry := K.lane_two_views choices p0 p1 older i0 s0 i1 s1 before after l Capture.
 by rewrite Data Carry P.uint_fit_idempotent.
Qed.
Definition commit_port (fu:nat) := B.commit_port (B.lane_of_nat fu).
Theorem captured_fu_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 (before:A.edge_view choices p0 older i0 s0)
 (after:A.edge_view choices p1 s0 i1 s1) fu :
 fu < 5 ->
 is_zero (Store.acc (8256%num) (L.lane_store before)) = false ->
 Store.acc (7967%num) (L.lane_store before) = from_nat 3 fu ->
 Store.acc (8025%num) (L.lane_store after) =
 C.fit (Fuint 64) (Store.acc (commit_port fu) (L.lane_store before)).
Proof.
 move=> Bound Capture FU.
 apply (captured_lane_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 before after (B.lane_of_nat fu) Capture).
 by rewrite (B.lane_of_nat_code fu Bound).
Qed.
Print Assumptions captured_lane_to_next_wb_data.
Print Assumptions captured_fu_to_next_wb_data.
End WBUFiveLaneContract.
'''
write('WBUFiveLaneContract',s)
