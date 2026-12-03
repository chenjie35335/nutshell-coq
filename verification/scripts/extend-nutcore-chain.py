#!/usr/bin/env python3
from pathlib import Path
import argparse,re
root=Path(__file__).resolve().parents[2];p=argparse.ArgumentParser();p.add_argument('--last',type=int,required=True);a=p.parse_args()
out=['''From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import FastLoEvaluation FastLoSegments IndexedCheckpoints NutCoreSegmentChain NutCoreSegmentStart NutCoreSegmentSetup NutCoreSegmentCertificates.
From NutProof.checkpoints Require Import NutCoreSegment001Frozen.
Local Opaque nut_seg_start nut_segment_code nut_seg_memories nut_segment_frozen_001.
'''];previous='nut_segment_prefix_4224';total=4224
for index in range(2,a.last+1):
 n=f'{index:03d}';source=root/f'verification/proof/checkpoints/NutCoreSegment{n}.v'
 m=re.search(r'Definition nut_segment_step_'+n+r' := nut_seg_advance nut_segment_code (\d+) (\w+)\.',source.read_text());assert m,(source,'step absent')
 count=int(m.group(1));prev=m.group(2);before=total;total+=count;name=f'nut_checked_prefix_{total}'
 out += [f'From NutProof.checkpoints Require Import NutCoreSegment{n} NutCoreSegment{n}Compact.\n',f'Local Opaque {prev} nut_segment_original_{n} nut_segment_view_{n}.\n',f'Theorem {name} : forall fuel, nut_segment_finish({total}+fuel) nut_seg_start=nut_segment_finish fuel nut_segment_compact_{n}.\nProof.\n intros fuel.\n',f' change(nut_segment_finish({before}+({count}+fuel)) nut_seg_start=nut_segment_finish fuel nut_segment_compact_{n}).\n',f' rewrite {previous} nut_segment_compact_{n}_correct.\n',f' exact(nut_segment_checkpoint_compose {count} {prev} nut_segment_original_{n} nut_segment_view_{n}\n  (proj2 nut_segment_original_{n}_correct) {prev}_cache (proj1 nut_segment_original_{n}_correct) fuel).\nQed.\n']
 previous=name
out += [f'Print Assumptions {previous}.\n'];dest=root/'verification/proof/NutCoreCheckedExecutionPrefix.v';dest.write_text(''.join(out));print(dest,total)
