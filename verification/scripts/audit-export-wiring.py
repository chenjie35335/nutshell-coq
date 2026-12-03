#!/usr/bin/env python3
"""Audit alias paths from checker ports to annotated DUT sources."""
import hashlib,json,re
from pathlib import Path
p=Path('verification/NutCore.lo.fir'); text=p.read_text(); drivers={}; declarations=[]
for n,line in enumerate(text.splitlines(),1):
    line=line.split(' @[',1)[0].strip()
    m=re.match(r'node (\w+) = (.*)$',line) or re.match(r'(\w+) <= (.*)$',line)
    if m: drivers[m[1]]=(m[2],n)
    m=re.match(r'(?:input|output|wire) (\w+)\s*:',line)
    if m: declarations.append(m[1])
def audit(sink,source):
    chain=[]; cur=sink; seen=set()
    while cur not in seen:
        seen.add(cur)
        if cur not in drivers: break
        expr,line=drivers[cur]; chain.append(dict(name=cur,line=line,expression=expr))
        if cur==source: return dict(sink=sink,source=source,connected=True,source_expression=expr,chain=chain)
        if not re.fullmatch(r'\w+',expr): break
        cur=expr
    return dict(sink=sink,source=source,connected=False,chain=chain,stopped=cur)
rows=[]
for i in range(32): rows.append(audit(f'backend_wbu_checker_io_result_reg_{i}',f'backend_isu_resultRegWire_{i}'))
for sink in declarations:
    if sink.startswith('backend_wbu_checker_io_result_csr_'):
        rows.append(audit(sink,'backend_exu_csr_resultCSRWire_'+sink.removeprefix('backend_wbu_checker_io_result_csr_')))
    elif sink.startswith('backend_wbu_checker_io_event_'):
        rows.append(audit(sink,'backend_exu_csr_resultEventWire_'+sink.removeprefix('backend_wbu_checker_io_event_')))
    for interface, source in [('mem', 'mem'), ('itlbmem', 'itlb_tlbExec_resultTLBWire'), ('dtlbmem', 'dtlb_tlbExec_resultTLBWire')]:
        prefix = 'backend_wbu_checker_io_' + interface + '_'
        if sink.startswith(prefix):
            rows.append(audit(sink, source + '_' + sink.removeprefix(prefix)))
out=dict(input=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),checks=len(rows),connected=sum(x['connected'] for x in rows),source_invalid=[x['source'] for x in rows if x.get('source_expression','').startswith('validif(')],rows=rows)
idmap=Path('verification/reports/identifiers.tsv')
if idmap.exists():
    ids={name:int(i) for i,name in (line.split('\t',1) for line in idmap.read_text().splitlines())}
    names=['backend_isu_resultRegWire_0','backend_wbu_regVec_0','backend_wbu_checker_io_result_reg_0','backend_wbu_checker__T_83','backend_wbu_checker_specCore_io_next_reg_0','backend_wbu_checker_io_instCommit_valid','backend_wbu_checker__T_85']
    out['x0_identifiers']={name:ids['NutCore:'+name] for name in names}
Path('verification/reports/current-wiring-audit.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='rows'},indent=2))
for row in rows:
    if not row['connected']: print('FAILED',row)
assert len(rows) == 105, 'Checker interface coverage changed; review the audit inventory'
assert len({row['sink'] for row in rows}) == len(rows), 'Duplicate audited sink'
assert all(x['connected'] for x in rows)
