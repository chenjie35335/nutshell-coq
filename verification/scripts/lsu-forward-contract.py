#!/usr/bin/env python3
"""Generate LSU-only forward data transport from existing checked ALU proof shape."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
source=(root/'proof/DUTALUForwardValue.v').read_text()
head=source[:source.index('Module AFV.')]
head+='From NutProof Require Import DUTALUForwardValue NonForwardableFUSemantics.\n'
body=source[source.index('Theorem alu_forward_value_in_view'):source.index('Print Assumptions alu_forward_value_in_view.')]
body=body.replace('alu_forward_value_in_view','lsu_forward_value_in_view')
body=body.replace(' is_zero(Store.acc (8009%num)(C.current_values(V.view_state view)))=false ->\n','').replace(' is_zero(Store.acc (7951%num)(C.current_values(V.view_state view)))=true ->\n','')
body=body.replace('from_nat 3 0','from_nat 3 1').replace('move=> Live FU NoFlush.','move=> FU.')
start=body.index(' have [b B]:');end=body.index(' have Eq41823:=',start);body=body[:start]+body[end:]
body=body.replace('E41823 B8009','E41823 NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word')
body=body.replace(' rewrite T7951 !Q.value_ref B7951 in E41821.\n change (Store.acc (41821%num)(C.current_values(V.view_state view))=[::true]) in E41821.\n','')
body=body.replace('E41822 E41821','E41822 NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word')
# Every derived ALU-enable value is false; ALU ready41616 itself remains true.
for node in [41823,41822,41706,41620,41621,41744,41747]:
 body=body.replace(f'(Store.acc ({node}%num)(C.current_values(V.view_state view))=[::true])',f'(Store.acc ({node}%num)(C.current_values(V.view_state view))=[::false])')
# Only the selected result is changed, not ALU/LSU mux operands or their types.
body=body.replace('C.fit (Fuint 64)(Store.acc (41695%num)','C.fit (Fuint 64)(Store.acc (41694%num)').replace('C.fit (Fuint 64)(zext 0 (Store.acc (41695%num)','C.fit (Fuint 64)(zext 0 (Store.acc (41694%num)')
body=body.replace('wire_type choices','AFV.wire_type choices').replace('[wires List.In]','[AFV.wires List.In]').replace('ltac:(member)','ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto)').replace('fit_idempotent','AFV.fit_idempotent')
text=head+'''Module DUTLSUForwardValue.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module C := LoCircuit.LoCircuit.
Module Q := RFWriteCone.RFWriteCone.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
(* No EX valid/flush premise: a non-ALU FU makes ALU fire false. This is
   a datapath identity, not LSU completion, memory, or ISA correctness. *)
'''+body+'Print Assumptions lsu_forward_value_in_view.\nEnd DUTLSUForwardValue.\n'
(root/'proof/DUTLSUForwardValue.v').write_text(text)
