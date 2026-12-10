#!/usr/bin/env python3
"""Read-only commit candidate inventory; never stages, commits or pushes."""
import hashlib
import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
V = ROOT/'verification'
P = V/'proof'
OUTPUT = V/'reports/final-commit-review-manifest-pending.json'


def git(*args, cwd=ROOT):
    return subprocess.check_output(['git', *args], cwd=cwd).decode()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def clean_comments(text):
    chunks = []; depth = 0; start = 0
    for token in re.finditer(r'\(\*|\*\)', text):
        if token[0] == '(*':
            if not depth:
                chunks.append(text[start:token.start()])
            depth += 1
        elif depth:
            depth -= 1
            if not depth:
                start = token.end()
    if depth:
        raise RuntimeError('Unterminated Coq comment')
    chunks.append(text[start:])
    return ''.join(chunks)


def closure(targets):
    pending = list(targets); visited = set(); edges = {}; external = defaultdict(set)
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        path = P/(name.replace('.', '/')+'.v')
        if not path.is_file():
            raise RuntimeError('Missing canonical dependency: '+name)
        text = clean_comments(path.read_text())
        imports = set()
        for prefix, names in re.findall(r'\bFrom\s+([A-Za-z_][\w.]*)\s+Require\s+(?:(?:Import|Export)\s+)?([^.]+)\.', text):
            for dependency in names.split():
                if prefix == 'NutProof':
                    imports.add(dependency)
                else:
                    external[prefix].add(dependency)
        # Current canonical proof sources all use From NutProof for local imports.
        # Reject an unaccounted unqualified Require rather than silently omit it.
        if re.search(r'(?m)^\s*Require\s', text):
            raise RuntimeError('Unqualified Require needs explicit parser support: '+name)
        edges[name] = sorted(imports)
        pending.extend(imports-visited)
    return visited, edges, {k:sorted(v) for k,v in external.items()}


def core_evidence_names(catalogue):
    seeds = ['im-normal-net-stage-report-zh.md','final35-acceptance-readiness.json','final35-acceptance-gate-dryrun-validation.json','final35-acceptance-gate-review-zh.md','kernel-manifest-reuse-small-validation.json','firrtl2coq-semantics-patch-idempotence-audit.json','stage-conditional-endpoints.json','stage-mismatch-register.json','assertion-progress-report-current.json',
        'assertion-progress-current.csv','assertion-remaining-work-current.json',
        'stage-accepted-46-unified-v81-retry2-kernel-validation.json',
        'stage-accepted-46-unified-v81-retry2-kernel-artifact-audit.json',
        'firrtl2coq-ucvt-uint-zero-extension.md','tool-disabled-memory-clock.md',
        'firrtl2coq-ucvt-uint-zero-extension.patch','memory-address-width-candidate.md',
        'im-pc-observed-net-successor-boundary-audit-zh.md','im-pc-normal-net-successor-overlay-source-ready.json',
        'im-pc-net-bank-observation-consumers-source-ready.json','im-pc-observed-net-successor-boundary-source-ready.json']
    seeds += [Path(row[key]).name for row in catalogue['rows'] if row.get('counts_as_stage_accepted') for key in ('kernel_report','root_audit') if row.get(key)]
    seeds += [p.name for p in (V/'reports').glob('final-*') if p != OUTPUT and not p.name.startswith('final-commit-review-manifest')]
    seeds += [p.name for p in (V/'reports').glob('pc-gpr-normal-net-final-*')]
    seeds += [p.name for p in (V/'reports').glob('stage81-*')]
    seeds += [p.name for p in (V/'reports').glob('ucvt-fixed-im-final-endpoints-v123-*.json')]
    seeds += ['ucvt-fixed-im-normal-net-startup-v118-full-passed-build.json', 'ucvt-fixed-im-normal-net-startup-v118-full-passed-transformation.json']
    direct_records = ['stage-mismatch-register.json', 'firrtl2coq-ucvt-uint-zero-extension.md',
                      'tool-disabled-memory-clock.md', 'im-pc-observed-net-successor-boundary-audit-zh.md']
    pattern = re.compile(r'(?<![A-Za-z0-9_./-])[A-Za-z0-9_./-]+\.(?:json|md|patch|csv)')
    for name in direct_records:
        path = V/'reports'/name
        if path.is_file():
            seeds += [Path(token).name for token in pattern.findall(path.read_text())
                      if '/build/' not in token and (V/'reports'/Path(token).name).is_file()]
    return seeds


def partition_core_evidence(output, seeds):
    core = {'verification/reports/'+name for name in seeds}
    if output.get('stage_scope',{}).get('accepted')==81:
        core.difference_update({'verification/reports/final-accounting-token-snapshot-pending.json',
            'verification/reports/final-proof-time-accounting-pending.json',
            'verification/reports/final-proof-time-accounting-pending-zh.md'})
    optional_reports = []; optional_tools = []; candidates = []
    for row in output['dirty_commit_candidates']:
        name = row['path']
        if name.startswith('verification/reports/') and name not in core:
            optional_reports.append(row)
        elif name.startswith('verification/scripts/') and 'generated_model_toolchain_reproduction_or_review_accounting' not in row['reasons']:
            optional_tools.append(row)
        else:
            candidates.append(row)
    output['dirty_commit_candidates'] = candidates
    output['optional_historical_referenced_evidence'] = optional_reports
    output['optional_historical_reproduction_tooling'] = optional_tools
    output['explicit_core_evidence_paths'] = sorted(core)
    output['counts'].update(dirty_candidates=len(candidates),
        selected_evidence_files=sum(row['path'].startswith('verification/reports/') for row in candidates),
        optional_historical_evidence=len(optional_reports), optional_historical_tooling=len(optional_tools))
    return output


def main():
    entries = git('status', '--porcelain=v1', '-z', '--untracked-files=all').split('\0')
    dirty = {}; i = 0
    while i < len(entries):
        entry = entries[i]; i += 1
        if not entry:
            continue
        status, name = entry[:2], entry[3:]
        if 'R' in status or 'C' in status:
            i += 1
        dirty[name] = status
    final_targets = ['OriginalPCAndGPRNormalNetConditional', 'IMMemoryNormalNetRunEndpoints']
    final, edges, external = closure(final_targets)
    catalogue = json.loads((V/'reports/stage-conditional-endpoints.json').read_text())
    old_ids=set(range(6,40)) | {44,78,81,101}
    accepted_targets = {row['endpoint'].split('.')[1] for row in catalogue['rows'] if row.get('counts_as_stage_accepted') and row['original_assertion'] in old_ids}
    accepted_targets.update(['OriginalALUAssertion','OriginalLSUAssertion','OriginalCSRIdAssertions','OriginalTLBLevelZeroAssertion','OriginalX0Assertion'])
    accepted, old_edges, old_external = closure(accepted_targets)
    print(json.dumps({'phase':'canonical_import_closures','final35_modules':len(final),'existing46_modules':len(accepted)}), flush=True)
    reasons = defaultdict(set)
    for name in final:
        reasons['verification/proof/'+name.replace('.', '/')+'.v'].add('final35_actual_generated_endpoint_recursive_dependency')
    for name in accepted:
        reasons['verification/proof/'+name.replace('.', '/')+'.v'].add('preserve_existing46_accepted_endpoint_recursive_dependency')
    infrastructure = ['verification/NutCore.v','verification/Makefile','verification/README.md',
        'verification/regressions/UcvtUIntRegression.v',
        'verification/patches/firrtl2coq-proof-semantics.patch',
        'verification/patches/firrtl2coq-proof-semantics.json','verification/patches/README.md',
        'verification/scripts/apply-firrtl2coq-proof-semantics.py',
        'verification/FINAL-NORMAL-NET-REBUILD.md','verification/patches/final-net-include-alias-repairs.json',
        'verification/scripts/accept-final-normal-net-stage.py',
        'verification/scripts/build-final-normal-net-endpoints.sh','verification/scripts/build-final-normal-net-endpoints.py',
        'verification/scripts/prepare-alias-free-memory.py','verification/scripts/prepare-alias-free-extension-cached.py',
        'verification/scripts/prepare-final-commit-review.py','verification/scripts/check-generated.py',
        'verification/scripts/check-generated-proof-lines-exact.py','verification/scripts/prepare-pc-gpr-normal-net-kernel.py',
        'verification/scripts/check-kernel-closure.py','verification/scripts/audit-kernel-artifacts.py',
        'verification/scripts/proof-memory-budget.py','verification/scripts/with-proof-env.sh',
        'verification/scripts/prepare-semantic-rebuild.py','verification/scripts/build-alias-free-extension.py',
        'verification/scripts/freeze-passed-build-subset.py','verification/scripts/collect-stage-accounting.py',
        'verification/scripts/collect-proof-time-accounting.py','verification/scripts/prepare-stage-assertion-matrix.py',
        'verification/scripts/supervise-proof-memory.py']
    for path in infrastructure:
        if (ROOT/path).is_file():
            reasons[path].add('generated_model_toolchain_reproduction_or_review_accounting')
    seeds = core_evidence_names(catalogue)
    # Existing doc/report links are evidence dependencies, never build/native artifacts.
    files_by_name = {p.name:p for p in (V/'reports').iterdir() if p.is_file()}
    todo = [files_by_name[name] for name in seeds if name in files_by_name]
    todo.append(V/'README.md'); seen_reports = set(); missing_links = set()
    path_pattern = re.compile(r'(?<![A-Za-z0-9_./-])[A-Za-z0-9_./-]+\.(?:json|md|patch|csv|py|sh)')
    while todo:
        path = todo.pop()
        if path in seen_reports:
            continue
        seen_reports.add(path)
        rel = str(path.relative_to(ROOT))
        if path.parent == V/'reports':
            reasons[rel].add('stage_acceptance_mismatch_generator_fix_or_accounting_evidence')
        if path.stat().st_size > 32*1024*1024 or path.suffix not in ('.json','.md','.patch','.csv'):
            continue
        try:
            text = path.read_text()
        except UnicodeError:
            continue
        if path.name.startswith(('final-proof-time-accounting', 'final-accounting-token-snapshot', 'stage81-proof-time-accounting', 'stage81-token-accounting')):
            continue  # Self-contained accounting snapshots do not require committing all historical build reports.
        if path.suffix == '.json':
            try:
                payload = json.loads(text)
            except ValueError:
                payload = None
            if payload is not None:
                def strings(value):
                    if isinstance(value, str):
                        yield value
                    elif isinstance(value, list):
                        for child in value:
                            yield from strings(child)
                    elif isinstance(value, dict):
                        for key, child in value.items():
                            if key not in ('artifacts','modules','files','threads','job_metric_records','kernel_report_runs','rows'):
                                yield from strings(child)
                text = '\n'.join(strings(payload))
        link_lines = (line for line in text.splitlines() if any(ext in line for ext in ('.json', '.md', '.patch', '.csv', '.py', '.sh')))
        for token in path_pattern.findall('\n'.join(link_lines)):
            if '/build/' in token or token.startswith('build/') or '__pycache__' in token:
                continue
            name = Path(token).name
            linked = files_by_name.get(name)
            if linked and linked != OUTPUT and not name.startswith('final-commit-review-manifest'):
                todo.append(linked)
            elif '/scripts/' in token or token.startswith('scripts/'):
                script = V/'scripts'/name
                if script.is_file():
                    reasons[str(script.relative_to(ROOT))].add('reproduction_script_referenced_by_selected_evidence')
    print(json.dumps({'phase':'evidence_links','visited_reports':len(seen_reports)}), flush=True)
    for volatile in ('proof-memory-budget-state.json', 'proof-memory-host-supervisor.json'):
        reasons.pop('verification/reports/'+volatile, None)
    candidates = []; unchanged_required = []; missing = []
    for name in sorted(reasons):
        path = ROOT/name
        if not path.is_file():
            missing.append(name); continue
        row = {'path':name,'sha256':sha(path),'git_status':dirty.get(name,'clean'), 'reasons':sorted(reasons[name])}
        (candidates if name in dirty else unchanged_required).append(row)
    excluded = []
    for name,status in sorted(dirty.items()):
        if name in reasons or name in ('verification/firrtl2coq', str(OUTPUT.relative_to(ROOT)), str(OUTPUT.relative_to(ROOT))+'.sha256'):
            continue
        artifact = name.startswith('verification/build/') or any(x in name for x in ('__pycache__','.lia.cache','.nia.cache','.coq-native','proof-memory-budget-state.json','proof-memory-host-supervisor.json')) or Path(name).suffix in ('.vo','.vos','.vok','.glob','.aux','.pyc')
        excluded.append({'path':name,'git_status':status,'reason':'artifact_or_temporary_cache_never_stage' if artifact else 'outside_selected_recursive_dependencies_or_evidence_review_separately'})
    sub = V/'firrtl2coq'
    changes = []
    for line in git('status','--porcelain=v1','--untracked-files=all',cwd=sub).splitlines():
        status,name=line[:2],line[3:];path=sub/name
        changes.append({'path':name,'git_status':status,'worktree_sha256':sha(path) if path.is_file() else None,
                        'bug_record': 'verification/reports/firrtl2coq-ucvt-uint-zero-extension.md' if name.endswith('Firrtl_with_implicit_widths.v') else 'verification/reports/tool-disabled-memory-clock.md' if name.endswith('LoCircuit.v') else None})
    submodule={'path':'verification/firrtl2coq','head':git('rev-parse','HEAD',cwd=sub).strip(),
               'branch':git('branch','--show-current',cwd=sub).strip() or '(detached HEAD)',
               'remotes':git('remote','-v',cwd=sub).splitlines(),'status':git('status','--short',cwd=sub).splitlines(),
               'worktree_diff_stat':git('diff','--stat',cwd=sub),'staged_diff_stat':git('diff','--cached','--stat',cwd=sub),
               'full_diff_from_HEAD':git('diff','HEAD','--','src/LoCircuit.v','src/Firrtl_with_implicit_widths.v',cwd=sub),
               'changes':changes,'commit_or_push_performed':False,
               'integration_note':'Parent gitlink remains pinned; verification/patches/firrtl2coq-proof-semantics.patch plus its hash manifest and idempotent apply script preserve both dirty evaluator fixes without publishing to third-party origin. This inventory neither commits nor stages the submodule.'}
    accepted_count=catalogue['assertions_with_certified_unconditional_or_recorded_conditional_endpoints']
    output={'status':'review_candidates_only_stage81_kernel_passed_extra_checks_pending' if accepted_count==81 else 'review_candidates_only_final_kernel_pending_no_staging',
            'stage_scope':{'accepted':accepted_count,'unconditional':8,'conditional':catalogue['strict_stage_accepted_conditional_count'],'TLB_deferred':20,'whole_goal_complete':False},
            'formal_unified_root': 'verification/build/ucvt-fixed-im-final-endpoints-v123/verification',
            'formal_unified_root_note': 'Final kernel may use the fresh -passed frozen copy; rerun this inventory after final reports are copied to verification/reports.',
            'root_head':git('rev-parse','HEAD').strip(),'root_branch':git('branch','--show-current').strip(),
            'method':'Recursive canonical From NutProof Require import traversal with nested comments removed; includes Require-only dependencies; not a coqdep or kernel certification.',
            'final35_targets':final_targets,'final35_closure_module_count':len(final),
            'existing46_targets':sorted(accepted_targets),'existing46_closure_module_count':len(accepted),
            'final35_import_edges':edges,'existing46_import_edges':old_edges,
            'external_import_namespaces':external,'existing46_external_import_namespaces':old_external,
            'evidence_link_policy': 'Top-level/narrative report references recursively followed; huge artifact/module/file inventories skipped. Existing38 accepted row kernel/root reports are explicitly seeded. Self-contained accounting snapshots do not drag every historical run report into the commit.',
            'dirty_commit_candidates':candidates,'already_tracked_clean_required_files':unchanged_required,
            'excluded_dirty_paths':excluded,'missing_selected_files':missing,'submodule_read_only_audit':submodule,
            'counts':{'dirty_candidates':len(candidates),'dirty_final35_proof_dependencies':sum('final35_actual_generated_endpoint_recursive_dependency' in r['reasons'] for r in candidates),
                      'excluded_dirty_paths':len(excluded),'selected_evidence_files':sum(r['path'].startswith('verification/reports/') for r in candidates)},
            'limitations':['Snapshot after the selected stage acceptance; extra checks and later delivery reports may change live hashes, so refresh before staging.',
                           'Source import closure is intentionally separate from full coqdep/kernel closure; compare final closure manifest before staging.',
                           'Excluded source/report development is not deleted and not automatically approved for commit.',
                           'No build/native artifacts, temporary caches or submodule gitlink update are selected.',
                           'Manifest and SHA sidecar are generated review metadata; add those explicitly after review if desired.'],
            'generated_review_metadata':[str(OUTPUT.relative_to(ROOT)),str(OUTPUT.relative_to(ROOT))+'.sha256'],
            'acceptance_delta':0,'git_index_modified':False,'push_performed':False}
    partition_core_evidence(output, seeds)
    OUTPUT.write_text(json.dumps(output,ensure_ascii=False,indent=2)+'\n')
    checksum=sha(OUTPUT);Path(str(OUTPUT)+'.sha256').write_text(checksum+'  '+str(OUTPUT.relative_to(ROOT))+'\n')
    print(json.dumps({'manifest':str(OUTPUT.relative_to(ROOT)),'sha256':checksum,'counts':output['counts'],'final35_closure':len(final),'existing46_closure':len(accepted)}))


if __name__ == '__main__':
    main()
