#!/usr/bin/env python3
from pathlib import Path
import re,json
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text();ss={int(p):b for p,b in re.findall(r'^Definition lo_module_0_stmt_(\d+).*? := (.*)\.$',model,re.M)}
lanes=[]
for n,i,w,g,z in [('func',848,7,846,847),('fu',851,3,849,850),('dest',836,5,834,835),('wen',839,1,837,838),('instr',974,64,972,973)]:
 d=next(p for p,b in ss.items() if re.match(r'\(@Sreg VarOrder.T \(@mk_freg VarOrder.T \('+str(i)+r'%num\)',b))
 drive=next(p for p,b in ss.items() if re.match(r'\(@Sfcnct VarOrder.T \('+str(i)+r'%num\)',b))
 lanes.append(dict(name=n,id=i,width=w,decl=d,drive=drive,node=g,zero=z))
# Reuse the checked standard register split/frame certificate generator.
base=(v/'scripts/dut-issue-control-bindings.py').read_text();a=base.index('lanes=');b=base.index("text='''",a)
base=base[:a]+'lanes='+repr(lanes)+'\npos=[]\nfront={}\n'+base[b:]
base=base.replace('DUTIssueControlBindings','DUTQueueSlot0Bindings').replace('(1298%num)','(60%num)')
base=base.replace("v/'reports/dut-issue-control-bindings.json'","v/'reports/dut-queue-slot0-bindings.json'")
# Dummy metadata pos/front are unused: only declarations/drivers/frames exported.
a=base.index("text+='Definition control_equation_positions");b=base.index('for lane in lanes:',a)
base=base[:a]+base[b:]
base=base.replace("conditions=dict(capture='8324 nonzero; source is ISU output, not contemporaneous decoder')","conditions=dict(capture='slot0 branch of original register drive, reset2 false')")
exec(compile(base,str(v/'scripts/dut-queue-slot0-bindings.py'),'exec'),{'__file__':str((v/'scripts/dut-queue-slot0-bindings.py').resolve())})
