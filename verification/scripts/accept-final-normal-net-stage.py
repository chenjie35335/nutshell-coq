#!/usr/bin/env python3
"""Gate final35 conditional acceptance. Default dry-run never changes counts."""
import argparse
import csv
import hashlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
V = ROOT/'verification'
REPORTS = V/'reports'
TARGETS = ['NutProof.OriginalPCAndGPRNormalNetConditional','NutProof.IMMemoryNormalNetRunEndpoints']
NEW = {45,*range(46,77),79,80,82}
OLD = set(range(6,40)) | {44,78,81,101}
CRITICAL = {'IMPCNormalRetirementFrontier','IMPCNormalSuccessorFrontier','IMPCObservedNormalNetSuccessorBoundary','OriginalPCAndGPRNormalNetConditional','IMMemoryNormalNetRunEndpoints'}


def sha(path):
    before=path.stat();value=hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda:stream.read(1024*1024),b''):value.update(chunk)
    after=path.stat()
    if any(getattr(before,key)!=getattr(after,key) for key in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns')):raise RuntimeError('File changed while hashing: '+str(path))
    return value.hexdigest()


def require(condition,message):
    if not condition:raise RuntimeError(message)


def load(path):return json.loads(path.read_text())


def resolve_kernel_root(kernel_data, transformation_root=None):
    command=kernel_data['command']
    proof_roots=[Path(command[index+1]).resolve() for index in range(len(command)-2)
                 if command[index]=='-Q' and command[index+2]=='NutProof']
    require(len(proof_roots)==1,'Kernel command must have one unambiguous NutProof -Q mapping')
    inferred=proof_roots[0].parent
    root=Path(kernel_data.get('verification_root',str(inferred))).resolve()
    require(root==inferred and (root/'proof').resolve()==proof_roots[0],'Kernel verification_root and NutProof mapping disagree')
    if transformation_root is not None:
        require(Path(transformation_root).resolve()==root,'Transformation output_root and kernel verification_root disagree')
    return root


def verify_mapping(path,kernel_data=None):
    mapping=load(path);require(mapping.get('status')=='passed','Canonical mapping not passed')
    rows=mapping.get('bindings',[]);names=[r['module'] for r in rows]
    require(set(names)==CRITICAL and len(names)==len(CRITICAL),'Canonical mapping must include exact3 boundaries and2 endpoints')
    transform_path=Path(mapping['transformation_report'])
    require(sha(transform_path)==mapping['transformation_report_sha256'],'Transformation report hash changed')
    transformation=load(transform_path)
    base=resolve_kernel_root(kernel_data,transformation['output_root']) if kernel_data else Path(transformation['output_root']).resolve()
    transformed={Path(r['source']).stem:r for r in transformation['files']}
    static=REPORTS/'final-normal-net-endpoint-static-audit.json'
    require(sha(static)==mapping['static_review_report_sha256'],'Static source review report hash changed')
    for row in rows:
        name=row['module'];canonical=Path(row['canonical_source']);unified=Path(row['unified_source']);record=transformed[name]
        require(unified.resolve()==(base/'proof'/(name+'.v')).resolve(),'Mapping unified source is outside the selected kernel root')
        require(canonical.resolve()==(V/'proof'/(name+'.v')).resolve(),'Unexpected canonical source path')
        require(sha(canonical)==row['canonical_reviewed_sha256']==row['before_sha256']==record['before_sha256'],'Canonical reviewed source changed: '+name)
        require(sha(unified)==row['unified_source_sha256']==row['after_sha256']==record['after_sha256'],'Expanded source changed: '+name)
    return mapping


def validate_gates(kernel,audit,mapping):
    failures=[];kernel_data=None;mapping_data=None
    try:
        kernel_data=load(kernel)
        require(kernel_data.get('status')=='passed' and type(kernel_data.get('exit_code')) is int and kernel_data['exit_code']==0,'Kernel has not passed exit0')
        require(kernel_data.get('targets')==TARGETS,'Kernel targets must be exact two final generated modules')
        for key,value in [('recursive',True),('kernel_started',True),('admit',False),('norec',False)]:require(type(kernel_data.get(key)) is bool and kernel_data[key] is value,'Invalid kernel flag: '+key)
        require(kernel_data.get('changed_during_check')==[],'Kernel observed artifact changes')
        command=kernel_data['command'];require(Path(command[0]).name=='coqchk' and '-admit' not in command and '-norec' not in command,'Unsafe kernel command')
        require(command[-2:]==TARGETS,'Kernel command targets differ')
        require(bool(kernel_data.get('artifacts')) and isinstance(kernel_data.get('coqdep_reported_external_artifacts'),list),'Missing complete artifact inventory')
    except (OSError,ValueError,KeyError,RuntimeError) as e:failures.append('kernel: '+str(e))
    try:
        data=load(audit);require(data.get('status')=='passed' and data.get('kernel_recursive') is True,'Artifact audit not passed')
        require(data.get('targets')==TARGETS,'Artifact audit target mismatch')
        require(data.get('kernel_report_sha256')==sha(kernel),'Audited kernel report hash changed')
        # Re-run the existing full artifact checker into a temporary file, never
        # trusting an old passed label or copying evidence before current rehash.
        if not failures:
            with tempfile.TemporaryDirectory() as temporary:
                checked=subprocess.run([sys.executable,str(V/'scripts/audit-kernel-artifacts.py'),str(kernel),str(Path(temporary)/'audit.json')],text=True,capture_output=True)
                require(checked.returncode==0,'Current artifact rehash failed: '+checked.stderr[-2000:])
    except (OSError,ValueError,KeyError,RuntimeError) as e:failures.append('artifact_audit: '+str(e))
    try:
        mapping_data=verify_mapping(mapping,kernel_data)
        if kernel_data:
            base=resolve_kernel_root(kernel_data)
            artifacts={str(Path(r['source']).resolve() if Path(r['source']).is_absolute() else (base/r['source']).resolve()):r for r in kernel_data.get('artifacts',[])}
            for row in mapping_data['bindings']:
                matched=artifacts.get(str(Path(row['unified_source']).resolve()))
                require(matched is not None and matched['source_sha256']==row['after_sha256'],'Mapping is not bound to kernel artifact: '+row['module'])
    except (OSError,ValueError,KeyError,RuntimeError) as e:failures.append('canonical_mapping: '+str(e))
    try:
        import importlib.util
        spec=importlib.util.spec_from_file_location('generated_exact',V/'scripts/check-generated-proof-lines-exact.py')
        module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        generated=module.audit(V/'baseline/NutCore.v.gz',V/'NutCore.v',V/'proof/NutCoreModel.v')
        require(generated['remaining_original_admissions']==93 and len(generated['allowed_proof_replacements'])==8,'Generated original proof count changed')
        if kernel_data:
            models=[row for row in kernel_data.get('artifacts',[]) if Path(row['source']).name=='NutCoreModel.v']
            require(len(models)==1 and models[0]['source_sha256']==sha(V/'proof/NutCoreModel.v'),'Kernel model is not the exact original generated prefix')
    except (OSError,ValueError,KeyError,RuntimeError) as e:failures.append('original_generated_source: '+str(e))
    return failures


def condition(number):
    common='原generated assumptions；full65 IM、实际有效无异常/外部IRQ0、Cycle0复位随后清零、观察到的signed DIV兼容边界、启用PC比较时reference CURRENT signed39格式、新normal历史NoRedirect下真实已观察首后继净边界。'
    if number==79:return common+'仅最终原79启用时SB/SH/SW低8/16/32 payload为零；SD任意、源高位任意。'
    if number in (80,82):return common+'仅最终原'+str(number)+'启用时对应实际reference计算虚地址canonical39。'
    return common


def prepare_updates(retained):
    catalogue=load(REPORTS/'stage-conditional-endpoints.json');accepted={r['original_assertion'] for r in catalogue['rows'] if r.get('counts_as_stage_accepted')}
    require(accepted in (OLD,OLD|NEW),'Unexpected current acceptance inventory; refuse partial/unknown promotion')
    require(catalogue['unconditional_original_count']==8,'Unconditional count changed')
    existing={r['original_assertion']:r for r in catalogue['rows']}
    for number in sorted(NEW):
        module='IMMemoryNormalNetRunEndpoints' if number in (79,80,82) else 'OriginalPCAndGPRNormalNetConditional'
        theorem='generated_assertions' if number in (79,80,82) else 'generated_original_assertions'
        existing[number]={'original_assertion':number,'endpoint':'NutProof.'+module+'.'+module+'.'+theorem,
            'scope':'Entire successful real generated run, including Initial and zero input cycles; complete original predicate',
            'extra_conditions':[condition(number)],'instruction_boundary':'Full65 IM stage; C and deferred TLB outside current target',
            'compiler_status':'passed','kernel_status':'passed','kernel_report':retained['kernel'].name,'root_audit':retained['audit'].name,
            'canonical_mapping_report':retained['mapping'].name,'counts_as_unconditional_original':False,
            'counts_as_stage_accepted':True,'final_conditional_acceptance':'certified_under_explicit_recorded_conditions',
            'acceptance_scope_kind':'IM_noexception_startup_DIV_PCformat_guarded_net'+('_final_memory_observation' if number in (79,80,82) else ''),
            'excluded_cases_note':'No user Infrastructure/RF/ledger/headGood invariant; original generated Admitted remains; no absolute weakest-domain or full reachable counterexample claim.'}
    catalogue['rows']=[existing[n] for n in sorted(existing)]
    catalogue.update(conditional_assertions_certified=73,strict_stage_accepted_conditional_count=73,
        assertions_with_certified_unconditional_or_recorded_conditional_endpoints=81,
        all_IM_complete=False,all_IMC_complete=False,current_non_TLB_IM_stage_complete=True,
        accepted_count_semantics='81 stage accepted=8 unconditional+73 explicitly conditional;20 TLB deferred. Not all101 originals or81 unconditional proofs.')
    progress=load(REPORTS/'assertion-progress-report-current.json');require(progress['original_proved']==8 and progress['original_open']==93,'Unexpected unconditional original counts')
    progress['stage_acceptance'].update(accepted=81,unconditional_originals=8,conditional_endpoints=73,remaining=20,remaining_groups={'TLB_deferred':20},
        conditional_breakdown={'IM_domain_only':25,'IM_no_valid_exception_IRQ0':12,'additional_exact_local_IBF_protocol':1,'IM_noexception_startup_DIV_PCformat_guarded_net':32,'same_plus_final_enabled_memory_conditions':3})
    progress['current_integration']['final_generated_PC_GPR_memory']={'status':'conditional_stage_accepted','kernel_report':retained['kernel'].name,'artifact_audit':retained['audit'].name,'canonical_mapping':retained['mapping'].name}
    progress['current_integration']['whole_run_gaps']=['20 TLB original assertions remain deferred.','All101 original unconditional objective remains open;73 accepted endpoints have explicit conditions.']
    progress['unix']=time.time()
    remaining=load(REPORTS/'assertion-remaining-work-current.json')
    for row in remaining['rows']:
        number=row['编号']
        if number not in NEW:continue
        row.update({'当前阶段':'本阶段条件验收；原无条件仍未完成','原始已完成':False,'第一阶段验收':'条件已完成',
            '当前验收分类':'条件验收：最终generated原predicate已递归kernel验证','当前验收条件':condition(number),'条件边界':condition(number),
            '尚需证明':'所列条件下本阶段已验收；原无条件Admitted保留，20 TLB暂缓仍属全部assert目标。',
            '已验证中间进展':'真实generated最终原predicate、完整递归coqchk及当前hash审计通过。',
            '依据报告':'; '.join(p.name for p in retained.values())})
    remaining['generated_unix']=time.time();remaining['stage_acceptance_count']=81
    csv_path=REPORTS/'assertion-progress-current.csv';reader=csv.DictReader(io.StringIO(csv_path.read_text(encoding='utf-8-sig')));fields=reader.fieldnames;csv_rows=list(reader)
    for row in csv_rows:
        number=int(row['编号'])
        if number in NEW:row.update({'当前验收分类':'条件验收：最终generated原predicate已递归kernel验证','当前验收条件':condition(number),'已验证中间进展':'最终generated端点完整递归kernel与当前hash审计通过；原无条件Admitted保留。','尚需证明':'所列条件下本阶段已验收；全部assert目标仍含暂缓20 TLB。'})
    buffer=io.StringIO();writer=csv.DictWriter(buffer,fieldnames=fields);writer.writeheader();writer.writerows(csv_rows)
    updates={'stage-conditional-endpoints.json':json.dumps(catalogue,ensure_ascii=False,indent=2)+'\n',
        'assertion-progress-report-current.json':json.dumps(progress,ensure_ascii=False,indent=2)+'\n',
        'assertion-remaining-work-current.json':json.dumps(remaining,ensure_ascii=False,indent=2)+'\n',
        'assertion-progress-current.csv':'\ufeff'+buffer.getvalue()}
    return updates,accepted


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    default=V/'build/pc-gpr-normal-net-final-kernel'
    parser.add_argument('--kernel-report',type=Path,default=default/'kernel-validation.json')
    parser.add_argument('--artifact-audit',type=Path,default=default/'kernel-artifact-audit.json')
    parser.add_argument('--canonical-mapping',type=Path,default=default/'reviewed-source-bindings.json')
    parser.add_argument('--readiness-report',type=Path,default=REPORTS/'final35-acceptance-readiness.json')
    parser.add_argument('--apply',action='store_true',help='Only after every gate passes: preserve evidence and atomically replace prepared counter reports.')
    args=parser.parse_args()
    snapshots={str(path):sha(path) for path in (args.kernel_report,args.artifact_audit,args.canonical_mapping) if path.is_file()}
    failures=validate_gates(args.kernel_report,args.artifact_audit,args.canonical_mapping)
    current_catalogue=load(REPORTS/'stage-conditional-endpoints.json')
    current_conditional=sum(row.get('counts_as_stage_accepted') is True for row in current_catalogue['rows'])
    preview={'status':'not_ready' if failures else 'ready_not_applied','dry_run':not args.apply,'failures':failures,
        'current_stage_counts':{'unconditional':8,'conditional':current_conditional,'accepted':8+current_conditional},
        'required_targets':TARGETS,'proposed_conditional_ids':sorted(NEW),'proposed_stage_counts':{'unconditional':8,'conditional':73,'accepted':81,'TLB_deferred':20},
        'counts_modified':False,'evidence_copied':False,'input_evidence_sha256':snapshots,'script_sha256':sha(Path(__file__))}
    if failures or not args.apply:
        args.readiness_report.parent.mkdir(parents=True,exist_ok=True);args.readiness_report.write_text(json.dumps(preview,ensure_ascii=False,indent=2)+'\n');print(json.dumps(preview,ensure_ascii=False));return 1 if args.apply and failures else 0
    retained={'kernel':REPORTS/'final-pc-gpr-memory-kernel-validation.json','audit':REPORTS/'final-pc-gpr-memory-kernel-artifact-audit.json','mapping':REPORTS/'final-pc-gpr-memory-canonical-bindings.json'}
    counter_names=['stage-conditional-endpoints.json','assertion-progress-report-current.json','assertion-remaining-work-current.json','assertion-progress-current.csv','final-stage-assertion-acceptance-matrix.json']
    counter_snapshot={name:sha(REPORTS/name) for name in counter_names}
    updates,accepted=prepare_updates(retained)
    # Validate the81-row staged catalogue/matrix before touching current counts.
    with tempfile.TemporaryDirectory() as temporary:
        temp=Path(temporary);catalog=temp/'catalogue.json';catalog.write_text(updates['stage-conditional-endpoints.json']);matrix=temp/'matrix.json'
        subprocess.run([sys.executable,str(V/'scripts/prepare-stage-assertion-matrix.py'),'--conditional-catalog',str(catalog),'--output',str(matrix)],check=True,capture_output=True,text=True)
        data=load(matrix);require(data['current_counts']['stage_accepted_total']==81 and data['current_counts']['conditional_stage_accepted']==73,'Prepared matrix count mismatch')
        require(data['pending_stage_targets']=={'PC45_and_GPR46_76':0,'memory79_80_82':0},'Prepared matrix still has pending final IDs')
        updates['final-stage-assertion-acceptance-matrix.json']=matrix.read_text()
    require(len(snapshots)==3 and all(sha(Path(path))==digest for path,digest in snapshots.items()),'Evidence changed since initial gate validation')
    copied=[]
    for key,source in [('kernel',args.kernel_report),('audit',args.artifact_audit),('mapping',args.canonical_mapping)]:
        destination=retained[key];shutil.copyfile(source,destination);require(sha(destination)==snapshots[str(source)],'Evidence copy hash differs');copied.append({'source':str(source),'retained':str(destination.relative_to(ROOT)),'sha256':sha(destination)})
    require(all(sha(Path(path))==digest for path,digest in snapshots.items()),'Input evidence changed before acceptance')
    require(all(sha(REPORTS/name)==digest for name,digest in counter_snapshot.items()),'Current counter reports changed concurrently; refuse to overwrite')
    for name,text in updates.items():
        target=REPORTS/name;temp=target.with_name(target.name+'.acceptance-tmp');temp.write_text(text);temp.replace(target)
    preview.update(current_stage_counts={'unconditional':8,'conditional':73,'accepted':81},status='already_accepted_revalidated' if accepted==OLD|NEW else 'accepted',counts_modified=accepted==OLD,evidence_copied=True,retained_evidence=copied,stage_acceptance_delta=35 if accepted==OLD else 0,unconditional_original_delta=0)
    args.readiness_report.write_text(json.dumps(preview,ensure_ascii=False,indent=2)+'\n');print(json.dumps(preview,ensure_ascii=False));return 0


if __name__=='__main__':raise SystemExit(main())
