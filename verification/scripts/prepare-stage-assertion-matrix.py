#!/usr/bin/env python3
"""Derive an ID-exact acceptance inventory without promoting pending endpoints."""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
V = ROOT/'verification'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def definition(definitions, name):
    if name not in definitions:
        raise RuntimeError('Missing exact original definition: '+name)
    return definitions[name]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--conditional-catalog', type=Path, default=V/'reports/stage-conditional-endpoints.json')
    parser.add_argument('--output', type=Path, default=V/'reports/final-stage-assertion-acceptance-matrix.json')
    args = parser.parse_args()
    generated_bytes = (V/'NutCore.v').read_bytes()
    source = generated_bytes.decode()
    definitions = {line.split()[1]: line for line in source.splitlines() if line.startswith('Definition ')}
    inventory = json.loads(args.conditional_catalog.read_text())
    accepted_conditional = {row['original_assertion']: row for row in inventory['rows']
                            if row.get('counts_as_stage_accepted') is True}
    old_conditional = set(range(6,40)) | {44,78,81,101}
    final35 = {45,*range(46,77),79,80,82}
    assert set(accepted_conditional) in (old_conditional, old_conditional | final35)
    matches = list(re.finditer(r'^Lemma (lo_assert_[\w]+_(\d+)_valid) : ([^\n]+)\n([^\n]+)', source, re.M))
    ids = [int(m[2]) for m in matches]
    assert len(ids) == len(set(ids)) == 101
    assert set(ids) == set(range(100)) | {101}
    unconditional = {int(m[2]) for m in matches if m[4] != 'Admitted.'}
    assert unconditional == {40, 41, 42, 43, 77, 94, 98, 99}
    assert not unconditional & accepted_conditional.keys()
    pending_pc_gpr = {45, *range(46, 77)} - accepted_conditional.keys()
    pending_memory = {79, 80, 82} - accepted_conditional.keys()
    deferred = (set(range(6)) | set(range(83, 98))) - unconditional
    current = unconditional | accepted_conditional.keys()
    assert len(current) in (46,81) and len(deferred) == 20
    assert current | pending_pc_gpr | pending_memory | deferred == set(ids)
    assert sum(map(len, [current, pending_pc_gpr, pending_memory, deferred])) == 101
    gpr_source = (V/'proof/GPRPhaseOriginalBindings.v').read_text()
    gpr_ids = [int(x) for x in re.findall(r'^ Row (\d+) ', gpr_source, re.M)]
    assert gpr_ids == list(range(46, 77))
    profiles = {
        'original_unconditional': {'conditions': ['generated_lo_run successful', 'original lo_assumptions_along'], 'additional_supported_run': False},
        'pending_normal_net_pc_gpr': {
            'status': 'pending_final_unified_kernel_and_acceptance',
            'endpoint': 'NutProof.OriginalPCAndGPRNormalNetConditional.OriginalPCAndGPRNormalNetConditional.generated_original_assertions',
            'supported_run_source': 'verification/proof/OriginalPCAndGPRNormalNetConditional.v',
            'base_supported_run_source': 'verification/proof/OriginalGPRHeadInfrastructureAssembly.v',
            'conditions': ['original lo_assumptions_along', 'actual full65 IM no-effective-exception/IRQ domain',
                           'actual startup/reset domain', 'actual observed signed DIV exceptional-pair boundary',
                           'reference CURRENT signed39 format only at enabled PC45 observation',
                           'guarded actual observed first-successor net boundary: historical retirement has NoRedirect'],
            'no_user_joint_or_rf_invariant': True,
            'gpr_binding': 'Forall over GPRPhaseOriginalBindings.rows contains exactly IDs46..76, mapped by original_assert'},
        'pending_normal_net_memory': {
            'status': 'pending_final_unified_kernel_and_acceptance',
            'endpoint': 'NutProof.IMMemoryNormalNetRunEndpoints.IMMemoryNormalNetRunEndpoints.generated_assertions',
            'supported_run_source': 'verification/proof/IMMemoryNormalNetRunEndpoints.v',
            'conditions': ['original lo_assumptions_along', 'same actual IM/noexception, startup, DIV, PC-format and guarded net boundaries',
                           'only at final actual enabled original79: SB/SH/SW low8/16/32 payload zero; SD arbitrary',
                           'only at final actual enabled original80: actual reference computed store virtual address canonical39',
                           'only at final actual enabled original82: actual reference computed load virtual address canonical39'],
            'memory_condition_source': 'verification/proof/IMMemoryGeneratedExecutionEndpoints.v',
            'no_user_joint_or_rf_invariant': True},
        'TLB_deferred': {'conditions': None, 'status': 'not_in_current_stage_acceptance_target',
                         'counts_as_original_all_assertion_completion': False},
    }
    rows = []
    for m in matches:
        number = int(m[2]); predicate_name = m[1][:-len('_valid')]
        if number in unconditional:
            status = 'accepted_unconditional'; profile = 'original_unconditional'
            endpoint = m[4].removeprefix('Proof. exact ').removesuffix('. Qed.')
            evidence = {'generated_proof_invocation': m[4]}
        elif number in accepted_conditional:
            status = 'accepted_conditional'; profile = 'existing_conditional_'+str(number)
            original = accepted_conditional[number]
            profiles[profile] = {k: original[k] for k in ('extra_conditions', 'instruction_boundary', 'acceptance_scope_kind', 'excluded_cases_note') if k in original}
            endpoint = original['endpoint']
            endpoint_source = V/'proof'/(endpoint.split('.')[1]+'.v')
            endpoint_text = endpoint_source.read_text()
            if predicate_name not in endpoint_text:
                assert number in range(46,77) and 'B.original_assert' in endpoint_text and 'B.rows' in endpoint_text
                assert f'|{number}=>{predicate_name} choices phase states' in gpr_source
            evidence = {k: original[k] for k in ('kernel_report', 'root_audit', 'kernel_status', 'compiler_status') if k in original}
        elif number in pending_pc_gpr:
            status = 'pending_conditional_pc_gpr'; profile = 'pending_normal_net_pc_gpr'; endpoint = profiles[profile]['endpoint']; evidence = {'final_recursive_kernel_required': True}
        elif number in pending_memory:
            status = 'pending_conditional_memory'; profile = 'pending_normal_net_memory'; endpoint = profiles[profile]['endpoint']; evidence = {'final_recursive_kernel_required': True}
        else:
            status = 'TLB_deferred'; profile = 'TLB_deferred'; endpoint = None; evidence = {}
        group = ('TLB' if number in set(range(6)) | set(range(83, 98)) else 'Events' if number <= 10 else 'CSR' if number <= 44 else 'PC' if number == 45 else 'GPR' if number <= 77 else 'Memory' if number <= 82 else 'Structural' if number <= 99 else 'IBF')
        rows.append({'original_id': number, 'group': group, 'status_current': status,
                     'counts_as_current_stage_accepted': number in current,
                     'counts_as_unconditional_original': number in unconditional,
                     'within_current_stage_target': number not in deferred,
                     'original_valid_lemma': m[1], 'original_valid_statement': m[3],
                     'original_predicate_name': predicate_name,
                     'original_predicate_definition': definition(definitions, predicate_name),
                     'original_enable_definition': definition(definitions, f'lo_assert_{number}_enable'),
                     'original_comparison_definition': definition(definitions, f'lo_assert_{number}_predicate'),
                     'original_proof_body_current': m[4], 'conditional_endpoint': endpoint,
                     'condition_profile': profile, 'evidence': evidence})
    for name in ('pending_normal_net_pc_gpr', 'pending_normal_net_memory'):
        profile = profiles[name]
        raw = (ROOT/profile['supported_run_source']).read_text()
        profile['supported_run_source_sha256'] = digest(raw.encode())
        profile['supported_run_exact_declaration'] = raw[raw.index('Definition supported_run'):raw.index('Theorem ', raw.index('Definition supported_run'))].strip()
        profile['acceptance_guard'] = 'Do not promote until the final actual generated endpoint passes unified recursive kernel and artifact audit.'
    totals = {group: {'total': len([r for r in rows if r['group'] == group]),
                       'unconditional': len([r for r in rows if r['group'] == group and r['counts_as_unconditional_original']]),
                       'stage_accepted_current': len([r for r in rows if r['group'] == group and r['counts_as_current_stage_accepted']])}
              for group in sorted({r['group'] for r in rows})}
    result = {'status': 'audit_inventory_only_no_acceptance_promotion', 'generated_source_sha256': digest(generated_bytes),
              'original_id_inventory': sorted(ids), 'missing_id_within_0_through_101': [100],
              'assert100_exists': False, 'original_total': 101,
              'current_counts': {'unconditional_original_proved': 8, 'conditional_stage_accepted': len(accepted_conditional),
                                 'stage_accepted_total': len(current), 'original_admitted': 93},
              'pending_stage_targets': {'PC45_and_GPR46_76': len(pending_pc_gpr), 'memory79_80_82': len(pending_memory)},
              'potential_after_pending_35_accepted': {'stage_accepted_total': 81, 'conditional_total': 73,
                                                    'unconditional_original_proved': 8, 'TLB_remaining': 20},
              'scope_warning': 'User all-assertion objective includes all101 originals. Current IM stage defers20 TLB assertions. Conditional stage81/101 would not mean all assertions proved, nor81 unconditional originals.',
              'group_counts_from_actual_ids': totals, 'condition_profiles': profiles, 'rows': rows,
              'evidence_root': 'verification/reports/stage-accepted-46-unified-v81-retry2-kernel-validation.json',
              'evidence_roots': ['verification/reports/stage-accepted-46-unified-v81-retry2-kernel-validation.json'] + (['verification/reports/final-pc-gpr-memory-kernel-validation.json'] if len(current)==81 else []),
              'stale_report_note': 'assertion-progress-report-current.json groups.proved uses unconditional counts; stage_acceptance.accepted uses8+38. They are distinct metrics; never sum groups.proved as stage acceptance.'}
    path = args.output
    path.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('original_total', 'current_counts', 'pending_stage_targets', 'potential_after_pending_35_accepted', 'group_counts_from_actual_ids')}))


if __name__ == '__main__':
    main()
