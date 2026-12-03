# firrtl2coq fix: combinational memory with undefined RUW

## Problem and narrow change

The flattened NutCore checker has 15 memories with read latency 0, write
latency 1, depth 2 and undefined read-under-write mode. LoCircuit previously
rejected all non-old RUW memories in its `supported` predicate, so it rejected
the entire target before initialization.

The only memory semantic change is the Smem support branch in
`verification/firrtl2coq/src/LoCircuit.v`:

```coq
match read_write m with
| old => true
| undefined => read_latency m == 0
| new => false
end
```

Existing explicit type, positive depth, read latency <=1 and write latency=1
conditions remain. In particular read-latency-1 undefined remains rejected;
new remains rejected at both latencies. No memory flag in the generated model
was rewritten. The evaluator's pre-edge current-memory observation and
post-edge next-memory update are unchanged. The separate inactive-self-reset
fix in LoCircuit is not part of this memory patch.

## Primary semantic evidence

The official [FIRRTL specification, Read Under Write Behavior](https://raw.githubusercontent.com/chipsalliance/firrtl-spec/main/spec.md)
defines clocked-operation collision activity and excludes combinational reads
from that activity: these reads select the currently stored values. At the
inspected snapshot this is lines 2313-2316. Thus an undefined RUW flag does not
introduce a synchronous collision choice for these zero-read-latency memories.

The official [FIRRTL 1.6.x UndefinedMemoryBehaviorPass](https://raw.githubusercontent.com/chipsalliance/firrtl/1.6.x/src/main/scala/firrtl/backends/experimental/smt/random/UndefinedMemoryBehaviorPass.scala)
uses readLatency==writeLatency together with Undefined to enable read/write
collision randomization (line 113 in the inspected file); 0-read/1-write does
not satisfy that condition. The installed local 1.6-SNAPSHOT source jar has
the same check at line 125. This independently matches the target compiler
family rather than relying only on a later specification.

LoCircuit.load_reads reads current memory during settling. edge_memories then
calculates writes into next_memories using that settled snapshot. The next
sample sees the committed memory, so a same-address write cannot forward
future memory into the pre-edge combinational read.

## Target-specific undefined-behavior checks

At NutCore.lo.fir SHA-256
`ac23d0318dfe18b745615b77f404d088c42a2b43548bb1c864ea1620a4db6b79`:

- 15/15 memories are read latency 0, write latency 1, depth 2;
- 10 have UInt64 data and 5 have UInt7 data;
- every memory has one writer;
- 15/15 read-enable fields are hardwired to UInt1 true at low-FIRRTL lines
  55773-55775, 55908-55910, 56043-56045, 56178-56180 and 56313-56315.

Disabled-read nondeterminism is therefore not being silently fixed to zero in
these actual memories once the constant-enable wiring is established. General
formal semantics for disabled reads, out-of-range accesses, multiwriter
collisions or synchronous undefined RUW are outside this patch. The target's
constant-enable and width invariants still require generated-model proofs;
these source checks are not those proofs.

## Regression and validation

New standalone regression:
`verification/firrtl2coq/src/TestLoCombinationalUndefined.v`.
Both reader and writer are always enabled and address the same location:

1. read0/undefined is supported;
2. one cycle returns output/current-memory/next-memory/cycle-count
   `(0,0,7,1)`, proving a real successful run before the write commits;
3. two cycles return `(7,7,9,2)`, proving the prior write is visible at the
   following pre-edge observation while the new write remains pending;
4. old RUW still produces `(7,7,9,2)`;
5. read1/undefined is rejected;
6. read0/new is rejected;
7. read1/new is rejected.

All seven examples end in Qed, with vm_compute/reflexivity only. There are no
admissions or axioms in the regression. Print Assumptions for the two successful
undefined observations, the old-mode observation and synchronous-undefined
rejection reported `Closed under the global context`.

Commands (working directory verification/firrtl2coq, Coq 8.20.1):

```sh
coqc -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/LoCircuit.v
coqc -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/TestLoCombinationalUndefined.v
coqchk -silent -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl firrtl.TestLoCombinationalUndefined
```

All three commands completed successfully (exit status 0). The coqchk command
was an ordinary recursive kernel check, without `-norec`, and checked the new
regression together with its imported dependency closure. Its silent output was
empty and its terminal result was explicitly observed; this result is not
inferred from process activity.

## Artifact identities

Base tool commit: `13b46e17d2d9cc3fde4541f7d4ed10d74a161927` on the selected
lyc-fix-prop source snapshot, with other independently tracked local fixes.

| Artifact | SHA-256 |
| --- | --- |
| src/LoCircuit.v, after memory + preexisting inactive-reset fixes | df31087013365b26c7b0a8500952d394dfc50fd34b97b651af3e66728fba2f73 |
| src/TestLoCombinationalUndefined.v | 044d959f196b94d5b793299ddeff2020d5729e75d1389beca6c0bf28159e6f94 |
| src/LoCircuit.vo | 2f197efe0ecb49cadd09805bfe8a4c26e09d4faf3477f29769cc96daf86dbfa1 |
| src/TestLoCombinationalUndefined.vo | 9ef72cccef603d235dae8db1f0fb92dc20bbaaef77572167ebd0a4375e9674ba |

Rebuild dependent LoVerification, LoFormalExpr and target proof modules against
the new LoCircuit.vo. Stale compiled modules are not verification evidence.
