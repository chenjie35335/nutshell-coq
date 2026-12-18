From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointIRQVisible CSRPortArithmetic CSRPortALU
 CSRPortData CSRPortWindow CSRPortReserved CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent CSRPortDecode.

Module RFJointIRQRules.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQIntent.CSRPortIRQInstructions RFJointIRQLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition supervisor_write (i:nat):= i \in [::1;5;9].
Definition machine_write (i:nat):=i \in [::1;3;5;7;9;11].
Definition pending_write i:=(i<11) && (i!=7).
Definition cert i :=
 (nth false irq_mask i == supervisor_write i) &&
 ((nth false irq_keep i == ((i<10) && ~~ supervisor_write i)) &&
 ((nth false (invert irq_mask) i == ~~supervisor_write i) &&
 ((nth false machine_mask i == machine_write i) &&
 ((nth false (invert machine_mask) i == ~~machine_write i) &&
 ((nth false pending_mask i == pending_write i) &&
 (nth false pending_keep i == (i==7))))))).
Lemma certified:all cert (iota 0 64).
Proof. vm_compute. reflexivity. Qed.
Lemma masks i:i<64 ->
 nth false irq_mask i=supervisor_write i /\
 nth false irq_keep i=((i<10) && ~~ supervisor_write i) /\
 nth false (invert irq_mask) i= ~~supervisor_write i /\
 nth false machine_mask i=machine_write i /\
 nth false (invert machine_mask) i= ~~machine_write i /\
 nth false pending_mask i=pending_write i /\
 nth false pending_keep i=(i==7).
Proof.
 move=> Len. have In:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 have B:=allP certified i In. unfold cert in B.
 move/andP:B=>[/eqP A /andP[/eqP B /andP[/eqP D /andP[/eqP E /andP[/eqP F0 /andP[/eqP G /eqP H]]]]]].
 exact (conj A (conj B (conj D (conj E (conj F0 (conj G H)))))).
Qed.
Definition level (b:bool):=if b then MachinePending else MachineEnable.
Definition supervisor_rule i word :=
 if supervisor_write i then Some (nth false word i) else None.
Definition machine_rule i word :=
 if machine_write i then Some (nth false word i) else None.
Definition local_supervisor i word:=
 if i<10 then supervisor_rule i word else Some false.
Definition local_machine (b:bool) i word:=
 if b then if pending_write i then Some (nth false word i)
           else if i==7 then None else Some false
 else Some (nth false word i).
Lemma table i req : i<64 ->
 local_bit i (Access Supervisor req)=local_supervisor i (data req) /\
 checked_bit i (Access Supervisor req)=supervisor_rule i (data req) /\
 forall b,local_bit i (Access (level b) req)=local_machine b i (data req) /\
 checked_bit i (Access (level b) req)=machine_rule i (data req).
Proof.
 move=> Size. have [A [B [D [E [F0 [G H]]]]]]:=masks _ Size.
 have Small:supervisor_write i -> i<10.
 { rewrite /supervisor_write !in_cons in_nil orbF.
   by move=>/orP[/eqP->|/orP[/eqP->|/eqP->]]. }
 split.
 - rewrite /local_bit /select_bit A B /local_supervisor /supervisor_rule.
   case Si:(supervisor_write i);first by rewrite (Small Si);case:(nth _ _ _).
   by case:(i<10); case:(nth _ _ _).
 split.
 - rewrite /checked_bit /select_bit A D /supervisor_rule.
   by case:(supervisor_write i);case:(nth _ _ _).
 case;rewrite /level /local_machine /machine_rule /checked_bit /local_bit /select_bit E F0.
 - rewrite G H /pending_write. by case:(i<11);case:(i==7);case:(machine_write i);case:(nth _ _ _);split.
 by case:(machine_write i);case:(nth _ _ _).
Qed.
Definition member b q:Prop :=
 q=None \/ exists op,q=Some (Access Supervisor op) \/ q=Some (Access (level b) op).
Lemma transfer b gate x y : member b x -> member b y -> member b (branch gate x y).
Proof. by case:gate. Qed.
Lemma empty b:member b None.
Proof. by left. Qed.
Lemma user b req:member b (Some (Access Supervisor req)).
Proof. right. exists req. by left. Qed.
Lemma owner b req:member b (Some (Access (level b) req)).
Proof. right. exists req. by right. Qed.
Lemma issuer b s:member b (issued b s).
Proof.
 case:b;rewrite /issued.
 - rewrite /sip_issue. case:(reset s);first exact (empty _).
   case:(~~ is_zero _);first exact (user _ _).
   case:(~~ is_zero _);[exact (owner true _)|exact (empty _)].
 rewrite /sie_issue. case:(reset s);first exact (empty _).
 case:(~~ is_zero _);first exact (owner false _).
 case:(~~ is_zero _);[exact (user _ _)|exact (empty _)].
Qed.
Lemma sie_member s : member false (sie_reference s).
Proof.
 pose e41594:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op0 s))) None.
 have He41594:member false e41594:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op0 s))) None (owner false (op0 s)) (empty false).
 pose e41593:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op0 s))) e41594.
 have He41593:member false e41593:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op0 s))) e41594 (user false (op0 s)) He41594.
 pose e41592:=branch (active s (30706%num)) e41593 None.
 have He41592:member false e41592:=transfer false (active s (30706%num)) e41593 None He41593 (empty false).
 pose e41591:=branch (active s (30666%num)) e41592 None.
 have He41591:member false e41591:=transfer false (active s (30666%num)) e41592 None He41592 (empty false).
 pose e41583:=branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41591 None.
 have He41583:member false e41583:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41591 None He41591 (empty false).
 pose e41588:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op1 s))) e41583.
 have He41588:member false e41588:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op1 s))) e41583 (owner false (op1 s)) He41583.
 pose e41587:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op1 s))) e41588.
 have He41587:member false e41587:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op1 s))) e41588 (user false (op1 s)) He41588.
 pose e41586:=branch (active s (28545%num)) e41587 e41583.
 have He41586:member false e41586:=transfer false (active s (28545%num)) e41587 e41583 He41587 He41583.
 pose e41585:=branch (active s (28538%num)) e41586 e41583.
 have He41585:member false e41585:=transfer false (active s (28538%num)) e41586 e41583 He41586 He41583.
 pose e41584:=branch (active s (28500%num)) e41585 e41583.
 have He41584:member false e41584:=transfer false (active s (28500%num)) e41585 e41583 He41585 He41583.
 pose e41575:=branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41584 e41583.
 have He41575:member false e41575:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41584 e41583 He41584 He41583.
 pose e41580:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op2 s))) e41575.
 have He41580:member false e41580:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op2 s))) e41575 (owner false (op2 s)) He41575.
 pose e41579:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op2 s))) e41580.
 have He41579:member false e41579:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op2 s))) e41580 (user false (op2 s)) He41580.
 pose e41578:=branch (active s (26375%num)) e41579 e41575.
 have He41578:member false e41578:=transfer false (active s (26375%num)) e41579 e41575 He41579 He41575.
 pose e41577:=branch (active s (26368%num)) e41578 e41575.
 have He41577:member false e41577:=transfer false (active s (26368%num)) e41578 e41575 He41578 He41575.
 pose e41576:=branch (active s (26329%num)) e41577 e41575.
 have He41576:member false e41576:=transfer false (active s (26329%num)) e41577 e41575 He41577 He41575.
 pose e41568:=branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41576 e41575.
 have He41568:member false e41568:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41576 e41575 He41576 He41575.
 pose e41572:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op3 s))) e41568.
 have He41572:member false e41572:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op3 s))) e41568 (owner false (op3 s)) He41568.
 pose e41571:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op3 s))) e41572.
 have He41571:member false e41571:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op3 s))) e41572 (user false (op3 s)) He41572.
 pose e41570:=branch (active s (24168%num)) e41571 e41568.
 have He41570:member false e41570:=transfer false (active s (24168%num)) e41571 e41568 He41571 He41568.
 pose e41569:=branch (active s (24129%num)) e41570 e41568.
 have He41569:member false e41569:=transfer false (active s (24129%num)) e41570 e41568 He41570 He41568.
 pose e41560:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41569 e41568.
 have He41560:member false e41560:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41569 e41568 He41569 He41568.
 pose e41565:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op4 s))) e41560.
 have He41565:member false e41565:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op4 s))) e41560 (owner false (op4 s)) He41560.
 pose e41564:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op4 s))) e41565.
 have He41564:member false e41564:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op4 s))) e41565 (user false (op4 s)) He41565.
 pose e41563:=branch (active s (22008%num)) e41564 e41560.
 have He41563:member false e41563:=transfer false (active s (22008%num)) e41564 e41560 He41564 He41560.
 pose e41562:=branch (active s (22003%num)) e41563 e41560.
 have He41562:member false e41562:=transfer false (active s (22003%num)) e41563 e41560 He41563 He41560.
 pose e41561:=branch (active s (21965%num)) e41562 e41560.
 have He41561:member false e41561:=transfer false (active s (21965%num)) e41562 e41560 He41562 He41560.
 pose e41552:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41561 e41560.
 have He41552:member false e41552:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41561 e41560 He41561 He41560.
 pose e41557:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op5 s))) e41552.
 have He41557:member false e41557:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op5 s))) e41552 (owner false (op5 s)) He41552.
 pose e41556:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op5 s))) e41557.
 have He41556:member false e41556:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op5 s))) e41557 (user false (op5 s)) He41557.
 pose e41555:=branch (active s (19676%num)) e41556 e41552.
 have He41555:member false e41555:=transfer false (active s (19676%num)) e41556 e41552 He41556 He41552.
 pose e41554:=branch (active s (19670%num)) e41555 e41552.
 have He41554:member false e41554:=transfer false (active s (19670%num)) e41555 e41552 He41555 He41552.
 pose e41553:=branch (active s (19631%num)) e41554 e41552.
 have He41553:member false e41553:=transfer false (active s (19631%num)) e41554 e41552 He41554 He41552.
 pose e41551:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41553 e41552.
 have He41551:member false e41551:=transfer false (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41553 e41552 He41553 He41552.
 pose e41550:=branch (active s (11610%num)) e41551 None.
 have He41550:member false e41550:=transfer false (active s (11610%num)) e41551 None He41551 (empty false).
 exact He41550.
Qed.
Lemma sip_member s : member true (sip_reference s).
Proof.
 pose e41279:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op0 s))) None.
 have He41279:member true e41279:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op0 s))) None (owner true (op0 s)) (empty true).
 pose e41278:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op0 s))) e41279.
 have He41278:member true e41278:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op0 s))) e41279 (user true (op0 s)) He41279.
 pose e41277:=branch (active s (30706%num)) e41278 None.
 have He41277:member true e41277:=transfer true (active s (30706%num)) e41278 None He41278 (empty true).
 pose e41276:=branch (active s (30666%num)) e41277 None.
 have He41276:member true e41276:=transfer true (active s (30666%num)) e41277 None He41277 (empty true).
 pose e41268:=branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41276 None.
 have He41268:member true e41268:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41276 None He41276 (empty true).
 pose e41273:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op1 s))) e41268.
 have He41273:member true e41273:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op1 s))) e41268 (owner true (op1 s)) He41268.
 pose e41272:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op1 s))) e41273.
 have He41272:member true e41272:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op1 s))) e41273 (user true (op1 s)) He41273.
 pose e41271:=branch (active s (28545%num)) e41272 e41268.
 have He41271:member true e41271:=transfer true (active s (28545%num)) e41272 e41268 He41272 He41268.
 pose e41270:=branch (active s (28538%num)) e41271 e41268.
 have He41270:member true e41270:=transfer true (active s (28538%num)) e41271 e41268 He41271 He41268.
 pose e41269:=branch (active s (28500%num)) e41270 e41268.
 have He41269:member true e41269:=transfer true (active s (28500%num)) e41270 e41268 He41270 He41268.
 pose e41260:=branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41269 e41268.
 have He41260:member true e41260:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41269 e41268 He41269 He41268.
 pose e41265:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op2 s))) e41260.
 have He41265:member true e41265:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op2 s))) e41260 (owner true (op2 s)) He41260.
 pose e41264:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op2 s))) e41265.
 have He41264:member true e41264:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op2 s))) e41265 (user true (op2 s)) He41265.
 pose e41263:=branch (active s (26375%num)) e41264 e41260.
 have He41263:member true e41263:=transfer true (active s (26375%num)) e41264 e41260 He41264 He41260.
 pose e41262:=branch (active s (26368%num)) e41263 e41260.
 have He41262:member true e41262:=transfer true (active s (26368%num)) e41263 e41260 He41263 He41260.
 pose e41261:=branch (active s (26329%num)) e41262 e41260.
 have He41261:member true e41261:=transfer true (active s (26329%num)) e41262 e41260 He41262 He41260.
 pose e41253:=branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41261 e41260.
 have He41253:member true e41253:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41261 e41260 He41261 He41260.
 pose e41257:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op3 s))) e41253.
 have He41257:member true e41257:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op3 s))) e41253 (owner true (op3 s)) He41253.
 pose e41256:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op3 s))) e41257.
 have He41256:member true e41256:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op3 s))) e41257 (user true (op3 s)) He41257.
 pose e41255:=branch (active s (24168%num)) e41256 e41253.
 have He41255:member true e41255:=transfer true (active s (24168%num)) e41256 e41253 He41256 He41253.
 pose e41254:=branch (active s (24129%num)) e41255 e41253.
 have He41254:member true e41254:=transfer true (active s (24129%num)) e41255 e41253 He41255 He41253.
 pose e41245:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41254 e41253.
 have He41245:member true e41245:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41254 e41253 He41254 He41253.
 pose e41250:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op4 s))) e41245.
 have He41250:member true e41250:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op4 s))) e41245 (owner true (op4 s)) He41245.
 pose e41249:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op4 s))) e41250.
 have He41249:member true e41249:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op4 s))) e41250 (user true (op4 s)) He41250.
 pose e41248:=branch (active s (22008%num)) e41249 e41245.
 have He41248:member true e41248:=transfer true (active s (22008%num)) e41249 e41245 He41249 He41245.
 pose e41247:=branch (active s (22003%num)) e41248 e41245.
 have He41247:member true e41247:=transfer true (active s (22003%num)) e41248 e41245 He41248 He41245.
 pose e41246:=branch (active s (21965%num)) e41247 e41245.
 have He41246:member true e41246:=transfer true (active s (21965%num)) e41247 e41245 He41247 He41245.
 pose e41237:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41246 e41245.
 have He41237:member true e41237:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41246 e41245 He41246 He41245.
 pose e41242:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op5 s))) e41237.
 have He41242:member true e41242:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op5 s))) e41237 (owner true (op5 s)) He41237.
 pose e41241:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op5 s))) e41242.
 have He41241:member true e41241:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op5 s))) e41242 (user true (op5 s)) He41242.
 pose e41240:=branch (active s (19676%num)) e41241 e41237.
 have He41240:member true e41240:=transfer true (active s (19676%num)) e41241 e41237 He41241 He41237.
 pose e41239:=branch (active s (19670%num)) e41240 e41237.
 have He41239:member true e41239:=transfer true (active s (19670%num)) e41240 e41237 He41240 He41237.
 pose e41238:=branch (active s (19631%num)) e41239 e41237.
 have He41238:member true e41238:=transfer true (active s (19631%num)) e41239 e41237 He41239 He41237.
 pose e41236:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41238 e41237.
 have He41236:member true e41236:=transfer true (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41238 e41237 He41238 He41237.
 pose e41235:=branch (active s (11610%num)) e41236 None.
 have He41235:member true e41235:=transfer true (active s (11610%num)) e41236 None He41236 (empty true).
 exact He41235.
Qed.

Lemma reporter b s:member b (reported b s).
Proof. case:b;[exact (sip_member s)|exact (sie_member s)]. Qed.
Definition dut_zero (b:bool) i:=b && ~~pending_write i.
Definition ref_zero i:= ~~machine_write i.
Definition common (b:bool) i:=if b then i \in [::1;3;5;9] else i \in [::1;3;5;7;9].
Lemma partitions i: i<64 ->
 (supervisor_write i -> machine_write i) /\
 (supervisor_write i -> pending_write i) /\
 (forall b, common b i -> i<10 /\ (if b then pending_write i else true)=machine_write i).
Proof.
 have All:all (fun j=> (supervisor_write j ==> machine_write j) &&
     ((supervisor_write j ==> pending_write j) &&
       ((common true j ==> ((j<10) && (pending_write j==machine_write j))) &&
        (common false j ==> ((j<10) && (true==machine_write j)))))) (iota 0 64).
 { vm_compute;reflexivity. }
 move=> Size. have In:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 have /andP[/implyP A /andP[/implyP B /andP[/implyP D /implyP E]]]:=allP All i In.
 split;first exact A. split;first exact B.
 case=>On;[move: (D On)|move: (E On)];by move=> /andP[P /eqP Q].
Qed.
Lemma dclear b i t: i<64 -> dut_zero b i -> dport b i t<>Some true.
Proof.
 move=> Size. case:b;last by [].
 rewrite /dut_zero andTb=>/negbTE Off.
 have S:supervisor_write i=false.
 { case Eq:(supervisor_write i);last reflexivity.
   by move:(proj1 (proj2 (partitions i Size)) Eq);rewrite Off. }
 rewrite /dport. case:(reset t);first discriminate.
 case:(issuer true t)=>[->|[req [->|->]]];first discriminate.
 - rewrite /pulse (proj1 (table i req Size)) /local_supervisor /supervisor_rule S.
   by case:(i<10);discriminate.
 rewrite /pulse (proj1 (proj2 (proj2 (table i req Size)) true)) /local_machine Off.
 by case:(i==7);discriminate.
Qed.
Lemma rclear b i t: i<64 -> ref_zero i -> rport b i t<>Some true.
Proof.
 move=> Size /negbTE Off.
 have S:supervisor_write i=false.
 { case Eq:(supervisor_write i);last reflexivity.
   by move:(proj1 (partitions i Size) Eq);rewrite Off. }
 rewrite /rport. case:(t.1 && _);first discriminate.
 case:(reporter b t.2)=>[->|[req [->|->]]];first discriminate.
 - by rewrite /pulse (proj1 (proj2 (table i req Size))) /supervisor_rule S;discriminate.
 by rewrite /pulse (proj2 (proj2 (proj2 (table i req Size)) b)) /machine_rule Off;discriminate.
Qed.

Definition first {X:Type} (port:X->option bool) xs :=
 LatestVisibleWrite.latest port (fun bit=>bit) false xs.
Lemma never {X:Type} (port:X->option bool):
 (forall t,port t<>Some true) -> forall xs,first port xs=false.
Proof.
 move=> Off. elim=> [|t xs IH];first reflexivity.
 rewrite /first. cbn [LatestVisibleWrite.latest].
 case E:(port t)=>[[|]|];[exact (False_rect _ (Off t E))|reflexivity|exact IH].
Qed.
Theorem dut_constant b i xs: i<64 -> dut_zero b i -> first (dport b i) xs=false.
Proof. move=> N Z. exact (never _ (fun t=>dclear b i t N Z) xs). Qed.
Theorem ref_constant b i xs: i<64 -> ref_zero i -> first (rport b i) xs=false.
Proof. move=> N Z. exact (never _ (fun t=>rclear b i t N Z) xs). Qed.
(* Equal action data suffice only on the common subset. Keep reset
   distinct from an absent write. Compare tags and operands, never
   assume equality of the physical register values. *)
Lemma both b i req: i<64 -> common b i ->
 local_bit i (Access Supervisor req)=checked_bit i (Access Supervisor req) /\
 local_bit i (Access (level b) req)=checked_bit i (Access (level b) req).
Proof.
 move=> N Good.
 have [Lo Eq]:=proj2 (proj2 (partitions i N)) b Good.
 have [D [R W]]:=table i req N. have [L K]:=W b.
 split;first by rewrite D R /local_supervisor Lo.
 rewrite L K /local_machine /machine_rule -Eq.
 clear L K. case:b Good Eq=> G0 E0.
 - have W0:pending_write i.
   { move:G0. rewrite /common !in_cons in_nil orbF.
     by move=> /orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/eqP->]]]. }
   by rewrite W0.
 by [].
Qed.
Lemma common_command b i op:i<64 -> common b i -> member b (Some op) ->
 local_bit i op=checked_bit i op.
Proof.
 move=> N Same [Bad|[req [E|E]]];first discriminate.
 - injection E as Eq. subst op. exact (proj1 (both b i req N Same)).
 injection E as Eq. subst op. exact (proj2 (both b i req N Same)).
Qed.
Definition left_action b x:option (option command):=
 if reset x then Some None else option_map (@Some command) (issued b x).
Definition right_action b (x:bool*Store.t):option (option command):=
 if x.1 && active x.2 10444%num then Some None
 else option_map (@Some command) (reported b x.2).
Inductive paired b:seq Store.t->seq (bool*Store.t)->Prop:=
| nil_pair:paired b [::] [::]
| skip_left x xs ys:left_action b x=None -> paired b xs ys -> paired b (x::xs) ys
| skip_right y xs ys:right_action b y=None -> paired b xs ys -> paired b xs (y::ys)
| both_write x y xs ys a:left_action b x=Some a -> right_action b y=Some a ->
  paired b xs ys -> paired b (x::xs) (y::ys).
Definition option_bind (a:option (option command)) (f:option command -> option bool):=
 if a is Some t then f t else None.
Lemma decode_d b i x:
 dport b i x=option_bind (left_action b x)
   (fun a=>if a is Some c then local_bit i c else Some false).
Proof. rewrite /dport /left_action. by case:(reset x);case:(issued b x). Qed.
Lemma decode_r b i x:
 rport b i x=option_bind (right_action b x)
   (fun a=>if a is Some c then checked_bit i c else Some false).
Proof. rewrite /rport /right_action. by case:(x.1 && _);case:(reported b x.2). Qed.
Lemma apply_first {X:Type} (f:X->option bool) x xs:
 first f (x::xs)=update_bit (f x) (first f xs).
Proof. rewrite /first. cbn [LatestVisibleWrite.latest]. by case:(f x). Qed.
Theorem paired_common b i xs ys :
 i<64 -> common b i -> paired b xs ys ->
 first (dport b i) xs=first (rport b i) ys.
Proof.
 move=> N Good Match. induction Match as [|x xs ys A P IH|y xs ys B P IH|x y xs ys a A B P IH].
 - reflexivity.
 - by rewrite apply_first decode_d A IH.
 - by rewrite apply_first decode_r B IH.
 rewrite !apply_first decode_d decode_r A B IH.
 case:a A B=> [cmd|] A B;last reflexivity.
 have Class:member b (Some cmd).
 { have H:=issuer b x. rewrite /left_action in A.
   case:(reset x) in A;first discriminate.
   case E:(issued b x) in A H;last discriminate.
   injection A as W. by rewrite -W. }
 change (update_bit (local_bit i cmd) (first (rport b i) ys)=
  update_bit (checked_bit i cmd) (first (rport b i) ys)).
 by rewrite (common_command _ _ _ N Good Class).
Qed.

Definition required b i xs ys:=
 if dut_zero b i then
   if ref_zero i then True else first (rport b i) ys=false
 else if ref_zero i then first (dport b i) xs=false
 else first (dport b i) xs=first (rport b i) ys.
Theorem simplify b i xs ys: i<64 ->
 (LatestBoolSources.LatestBoolSources.source_agreement
   (dport b i) (rport b i) false false xs ys <-> required b i xs ys).
Proof.
 move=> N. refine (iff_trans (iff_sym
  (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)) _).
 change (first (dport b i) xs=first (rport b i) ys <-> required b i xs ys).
 rewrite /required.
 case D:(dut_zero b i).
 - rewrite (dut_constant _ _ _ N D). case R0:(ref_zero i).
   + by rewrite (ref_constant _ _ _ N R0);split.
   by split;move=> E;symmetry.
 case R0:(ref_zero i);last reflexivity.
 by rewrite (ref_constant _ _ _ N R0).
Qed.
Definition reduced b stores:=
 forall i,i<64 -> required b i (behead (behead stores)) (samples_at_output stores).
Theorem reduced_iff b stores:preserved b stores <-> reduced b stores.
Proof.
 split;move=> H i Bound.
 - exact (proj1 (simplify _ _ _ _ Bound) (H i Bound)).
 exact (proj2 (simplify _ _ _ _ Bound) (H i Bound)).
Qed.
Theorem aligned_iff b stores:
 paired b (behead (behead stores)) (samples_at_output stores) ->
 (preserved b stores <->
  forall i,i<64 -> common b i=false ->
   required b i (behead (behead stores)) (samples_at_output stores)).
Proof.
 move=> Sync. split.
 - move=> H i N _. exact (proj1 (reduced_iff _ _) H i N).
 move=> Tail i N. case E:(common b i).
 - exact (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)
    (paired_common b i _ _ N E Sync)).
 exact (proj2 (simplify _ _ _ _ N) (Tail i N E)).
Qed.
Definition policy b sup choices inputs result:=
 forall initial stores state,ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b sup) choices (R.observation_phase inputs) state ->
 reduced b stores.
Theorem exact_scope b sup choices inputs result :
 generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b sup) choices (R.observation_phase inputs) (C.final_state result)
  <-> policy b sup choices inputs result).
Proof.
 move=> Run. refine (iff_trans (run_iff b sup _ _ _ Run) _).
 split;move=> H init stores st Init Log Root Gate.
 - exact (proj1 (reduced_iff b stores) (H init stores st Init Log Root Gate)).
 exact (proj2 (reduced_iff b stores) (H init stores st Init Log Root Gate)).
Qed.
End RFJointIRQRules.

Definition irq_rules_audit :=
 (@RFJointIRQRules.certified,
  @RFJointIRQRules.masks,
  @RFJointIRQRules.table,
  @RFJointIRQRules.issuer,
  @RFJointIRQRules.sie_member,
  @RFJointIRQRules.sip_member,
  @RFJointIRQRules.reporter,
  @RFJointIRQRules.partitions,
  @RFJointIRQRules.dclear,
  @RFJointIRQRules.rclear,
  @RFJointIRQRules.dut_constant,
  @RFJointIRQRules.ref_constant,
  @RFJointIRQRules.both,
  @RFJointIRQRules.common_command,
  @RFJointIRQRules.paired_common,
  @RFJointIRQRules.simplify,
  @RFJointIRQRules.reduced_iff,
  @RFJointIRQRules.aligned_iff,
  @RFJointIRQRules.exact_scope).
Print Assumptions irq_rules_audit.
