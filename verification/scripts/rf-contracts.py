#!/usr/bin/env python3
"""Bind RF register and writeback signals to the actual corrected model."""
import re,json,hashlib,argparse
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-bindings',action='store_true');parser.add_argument('--check',action='store_true');args=parser.parse_args()
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text();flat=(v/'NutCore.lo.fir').read_text()
ids={n.split(':',1)[1]:int(i) for i,n in (x.split('\t',1) for x in (v/'reports/identifiers.tsv').read_text().splitlines()) if n.startswith('NutCore:')}
statements=[(int(m[1]),m[2]) for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$',model,re.M)]
rows=[]
for i in range(32):
 n=f'backend_isu_rf_{i}';ident=ids[n]
 decl=[(p,a) for p,a in statements if a.startswith(f'(@Sreg VarOrder.T (@mk_freg VarOrder.T ({ident}%num)')]
 drive=[(p,a) for p,a in statements if a.startswith(f'(@Sfcnct VarOrder.T ({ident}%num)')]
 assert len(decl)==len(drive)==1
 rows.append(dict(index=i,name=n,id=ident,declaration=decl[0][0],driver=drive[0][0],declaration_ast=decl[0][1],driver_ast=drive[0][1]))
names=['backend_isu_io_wb_rfWen','backend_isu_io_wb_rfDest','backend_isu_io_wb_rfData','backend_isu_clock','backend_isu_reset','backend_isu__GEN_65','backend_isu__GEN_97','backend_isu__rf_io_wb_rfDest','backend_isu__rf_WIRE_1','backend_wbu_checker_io_result_reg_1','backend_wbu_checker_specCore_io_next_reg_1']
signals={n:ids[n] for n in names}
signal_bindings={name:[dict(position=p,ast=a) for p,a in statements if re.match(r'\(@(?:Snode|Swire|Sfcnct) VarOrder.T \('+str(ident)+r'%num\)',a)] for name,ident in signals.items()}
(v/'reports/rf-contracts.json').write_text(json.dumps(dict(signal_bindings=signal_bindings,model_sha256=hashlib.sha256(model.encode()).hexdigest(),source_sha256=hashlib.sha256(flat.encode()).hexdigest(),bank=rows,signals=signals),indent=2)+'\n')
x=rows[1];d=x['declaration'];p=x['driver'];rid=x['id'];clk=signals['backend_isu_clock'];body=x['driver_ast'].removeprefix(f'(@Sfcnct VarOrder.T ({rid}%num) ')[:-1]
header='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoRFRegisterFacts TLBRegisterProjection.
Module RFBindings.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
'''
header+='Definition dut_rf_bank_ids : seq VarOrder.T := [::'+ ';'.join(f'({r["id"]}%num)' for r in rows)+'].\n'
header+=f'Definition rf1_id : VarOrder.T := ({rid}%num).\nDefinition rf1_driver_body : fexpr VarOrder.T := {body}.\n'
for name,pos,st in [('driver',p,f'@Sfcnct VarOrder.T rf1_id rf1_driver_body'),('declaration',d,f'@Sreg VarOrder.T (E.inactive_self_register rf1_id 64 ({clk}%num))')]:
 header+=f'''Definition rf1_{name}_prefix := take {pos} lo_module_0_stmts.
Definition rf1_{name}_suffix := drop {pos+1} lo_module_0_stmts.
Lemma rf1_{name}_position : nth (@Sskip VarOrder.T) lo_module_0_stmts {pos} = {st}.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_{name}_bound : {pos} < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_{name}_split : lo_module_0_stmts = rf1_{name}_prefix ++ ({st}) :: rf1_{name}_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ rf1_{name}_bound) rf1_{name}_position. reflexivity. Qed.
'''
header+='''Lemma rf1_register_member : rf1_id \\in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_driver_no_later_write : all (register_outside rf1_id) rf1_driver_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_declaration_before_frame : all (E.reg_outside rf1_id) rf1_declaration_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_declaration_after_frame : all (E.reg_outside rf1_id) rf1_declaration_suffix = true.
Proof. vm_compute. reflexivity. Qed.
'''
binding=header+'End RFBindings.\n'
if args.write_bindings: (v/'proof/RFBindings.v').write_text(binding)
if args.check: assert (v/'proof/RFBindings.v').read_text()==binding
print(json.dumps(dict(rf1=x,signals=signals),indent=2))
