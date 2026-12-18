From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.

From NutFixed Require Import CSRPortArithmetic CSRPortALU CSRPortDecode CSRPortActivity CSRPortData CSRPortWrites CSRPortTrapLogic CSRPortWindow CSRPortRequestsState.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode CSRPortActivity.CSRPortActivity CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
From NutFixed Require Import CSRPortIRQ CSRPortIRQIntent CSRPortIRQPolicy CSRPortIRQCones.
Module ActiveIRQ.
Import CSRPortIRQInstructions CSRPortIRQPolicy CSRPortIRQHistory CSRPortIRQRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition satp_enabled (s:Store.t) (b:bool) : option command :=
 let e30939 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op0 s))) None in
 let e30938 := branch (active s (30706%num)) e30939 None in
 let e30937 := branch (active s (30666%num)) e30938 None in
 let e30931 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30937 None in
 let e30935 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op1 s))) e30931 in
 let e30934 := branch (active s (28545%num)) e30935 e30931 in
 let e30933 := branch (active s (28538%num)) e30934 e30931 in
 let e30932 := branch (active s (28500%num)) e30933 e30931 in
 let e30925 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30932 e30931 in
 let e30929 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op2 s))) e30925 in
 let e30928 := branch (active s (26375%num)) e30929 e30925 in
 let e30927 := branch (active s (26368%num)) e30928 e30925 in
 let e30926 := branch (active s (26329%num)) e30927 e30925 in
 let e30920 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30926 e30925 in
 let e30923 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op3 s))) e30920 in
 let e30922 := branch (active s (24168%num)) e30923 e30920 in
 let e30921 := branch (active s (24129%num)) e30922 e30920 in
 let e30914 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30921 e30920 in
 let e30918 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op4 s))) e30914 in
 let e30917 := branch (active s (22008%num)) e30918 e30914 in
 let e30916 := branch (active s (22003%num)) e30917 e30914 in
 let e30915 := branch (active s (21965%num)) e30916 e30914 in
 let e30908 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30915 e30914 in
 let e30912 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op5 s))) e30908 in
 let e30911 := branch (active s (19676%num)) e30912 e30908 in
 let e30910 := branch (active s (19670%num)) e30911 e30908 in
 let e30909 := branch (active s (19631%num)) e30910 e30908 in
 let e30907 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30909 e30908 in
 let e30906 := branch b e30907 None in
 e30906.

Definition misa_enabled (s:Store.t) (b:bool) : option command :=
 let e41685 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op0 s))) None in
 let e41684 := branch (active s (30706%num)) e41685 None in
 let e41683 := branch (active s (30666%num)) e41684 None in
 let e41677 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41683 None in
 let e41681 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op1 s))) e41677 in
 let e41680 := branch (active s (28545%num)) e41681 e41677 in
 let e41679 := branch (active s (28538%num)) e41680 e41677 in
 let e41678 := branch (active s (28500%num)) e41679 e41677 in
 let e41671 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41678 e41677 in
 let e41675 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op2 s))) e41671 in
 let e41674 := branch (active s (26375%num)) e41675 e41671 in
 let e41673 := branch (active s (26368%num)) e41674 e41671 in
 let e41672 := branch (active s (26329%num)) e41673 e41671 in
 let e41666 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41672 e41671 in
 let e41669 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op3 s))) e41666 in
 let e41668 := branch (active s (24168%num)) e41669 e41666 in
 let e41667 := branch (active s (24129%num)) e41668 e41666 in
 let e41660 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41667 e41666 in
 let e41664 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op4 s))) e41660 in
 let e41663 := branch (active s (22008%num)) e41664 e41660 in
 let e41662 := branch (active s (22003%num)) e41663 e41660 in
 let e41661 := branch (active s (21965%num)) e41662 e41660 in
 let e41654 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41661 e41660 in
 let e41658 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op5 s))) e41654 in
 let e41657 := branch (active s (19676%num)) e41658 e41654 in
 let e41656 := branch (active s (19670%num)) e41657 e41654 in
 let e41655 := branch (active s (19631%num)) e41656 e41654 in
 let e41653 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41655 e41654 in
 let e41652 := branch b e41653 None in
 e41652.

Definition sie_enabled (s:Store.t) (b:bool) : option command :=
 let e41594 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op0 s))) None in
 let e41593 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op0 s))) e41594 in
 let e41592 := branch (active s (30706%num)) e41593 None in
 let e41591 := branch (active s (30666%num)) e41592 None in
 let e41583 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41591 None in
 let e41588 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op1 s))) e41583 in
 let e41587 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op1 s))) e41588 in
 let e41586 := branch (active s (28545%num)) e41587 e41583 in
 let e41585 := branch (active s (28538%num)) e41586 e41583 in
 let e41584 := branch (active s (28500%num)) e41585 e41583 in
 let e41575 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41584 e41583 in
 let e41580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op2 s))) e41575 in
 let e41579 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op2 s))) e41580 in
 let e41578 := branch (active s (26375%num)) e41579 e41575 in
 let e41577 := branch (active s (26368%num)) e41578 e41575 in
 let e41576 := branch (active s (26329%num)) e41577 e41575 in
 let e41568 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41576 e41575 in
 let e41572 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op3 s))) e41568 in
 let e41571 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op3 s))) e41572 in
 let e41570 := branch (active s (24168%num)) e41571 e41568 in
 let e41569 := branch (active s (24129%num)) e41570 e41568 in
 let e41560 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41569 e41568 in
 let e41565 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op4 s))) e41560 in
 let e41564 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op4 s))) e41565 in
 let e41563 := branch (active s (22008%num)) e41564 e41560 in
 let e41562 := branch (active s (22003%num)) e41563 e41560 in
 let e41561 := branch (active s (21965%num)) e41562 e41560 in
 let e41552 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41561 e41560 in
 let e41557 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op5 s))) e41552 in
 let e41556 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op5 s))) e41557 in
 let e41555 := branch (active s (19676%num)) e41556 e41552 in
 let e41554 := branch (active s (19670%num)) e41555 e41552 in
 let e41553 := branch (active s (19631%num)) e41554 e41552 in
 let e41551 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41553 e41552 in
 let e41550 := branch b e41551 None in
 e41550.

Definition sip_enabled (s:Store.t) (b:bool) : option command :=
 let e41279 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op0 s))) None in
 let e41278 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op0 s))) e41279 in
 let e41277 := branch (active s (30706%num)) e41278 None in
 let e41276 := branch (active s (30666%num)) e41277 None in
 let e41268 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41276 None in
 let e41273 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op1 s))) e41268 in
 let e41272 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op1 s))) e41273 in
 let e41271 := branch (active s (28545%num)) e41272 e41268 in
 let e41270 := branch (active s (28538%num)) e41271 e41268 in
 let e41269 := branch (active s (28500%num)) e41270 e41268 in
 let e41260 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41269 e41268 in
 let e41265 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op2 s))) e41260 in
 let e41264 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op2 s))) e41265 in
 let e41263 := branch (active s (26375%num)) e41264 e41260 in
 let e41262 := branch (active s (26368%num)) e41263 e41260 in
 let e41261 := branch (active s (26329%num)) e41262 e41260 in
 let e41253 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41261 e41260 in
 let e41257 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op3 s))) e41253 in
 let e41256 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op3 s))) e41257 in
 let e41255 := branch (active s (24168%num)) e41256 e41253 in
 let e41254 := branch (active s (24129%num)) e41255 e41253 in
 let e41245 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41254 e41253 in
 let e41250 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op4 s))) e41245 in
 let e41249 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op4 s))) e41250 in
 let e41248 := branch (active s (22008%num)) e41249 e41245 in
 let e41247 := branch (active s (22003%num)) e41248 e41245 in
 let e41246 := branch (active s (21965%num)) e41247 e41245 in
 let e41237 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41246 e41245 in
 let e41242 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op5 s))) e41237 in
 let e41241 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op5 s))) e41242 in
 let e41240 := branch (active s (19676%num)) e41241 e41237 in
 let e41239 := branch (active s (19670%num)) e41240 e41237 in
 let e41238 := branch (active s (19631%num)) e41239 e41237 in
 let e41236 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41238 e41237 in
 let e41235 := branch b e41236 None in
 e41235.

Lemma silence q s : inactive q s -> RequestsIRQ.issue q s.
Proof.
 move=> [Ref Idle].
 have Rsatp : satp_reference s = None.
 { change (satp_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsatp : previous q satp_issue = None.
 { destruct q as [x|]; last reflexivity. change (satp_issue x = None).
   unfold satp_issue, CSRPortWindow.CSRPortWindow.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmisa : misa_reference s = None.
 { change (misa_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmisa : previous q misa_issue = None.
 { destruct q as [x|]; last reflexivity. change (misa_issue x = None).
   unfold misa_issue, CSRPortWindow.CSRPortWindow.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rsie : sie_reference s = None.
 { change (sie_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsie : previous q sie_issue = None.
 { destruct q as [x|]; last reflexivity. change (sie_issue x = None).
   unfold sie_issue, CSRPortWindow.CSRPortWindow.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rsip : sip_reference s = None.
 { change (sip_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsip : previous q sip_issue = None.
 { destruct q as [x|]; last reflexivity. change (sip_issue x = None).
   unfold sip_issue, CSRPortWindow.CSRPortWindow.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ IP). reflexivity. }
 unfold RequestsIRQ.issue.
 split; first (rewrite Rsatp; left; split; [exact Dsatp|destruct q; exact I]).
 split; first (rewrite Rmisa; left; split; [exact Dmisa|destruct q; exact I]).
 split; first (rewrite Rsie; left; split; [exact Dsie|destruct q; exact I]).
 (rewrite Rsip; left; split; [exact Dsip|destruct q; exact I]).
Qed.
Definition active_protocol := protocol RequestsIRQ.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_68_19_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_68_19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_68_19_requests choices inputs result Run Assumptions
   (restore_issue RequestsIRQ.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_68_19_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_43_44_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_43_44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_43_44_requests choices inputs result Run Assumptions
   (restore_issue RequestsIRQ.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_43_44_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_65_22_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_65_22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_65_22_requests choices inputs result Run Assumptions
   (restore_issue RequestsIRQ.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_65_22_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_66_21_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_66_21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_66_21_requests choices inputs result Run Assumptions
   (restore_issue RequestsIRQ.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_66_21_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_53_34_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_53_34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_53_34_requests choices inputs result Run Assumptions
   (restore_issue RequestsIRQ.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_53_34_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_52_35_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_52_35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_52_35_requests choices inputs result Run Assumptions
   (restore_issue RequestsIRQ.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_52_35_active.
End ActiveIRQ.
From NutFixed Require Import CSRPortValue CSRPortValueIntent CSRPortValuePolicy CSRPortValueCones.
Module ActiveValue.
Import CSRPortValueInstructions CSRPortValuePolicy CSRPortValueHistory CSRPortValueRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition stval_enabled (s:Store.t) (b:bool) : option command := branch b (source_30982 s) None.

Definition mtval_enabled (s:Store.t) (b:bool) : option command := branch b (source_41124 s) None.

Lemma silence q s : inactive q s -> RequestsValue.issue q s.
Proof.
 move=> [Ref Idle].
 have Rstval : stval_reference s = None.
 { change (stval_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dstval : previous q stval_issue = None.
 { destruct q as [x|]; last reflexivity. change (stval_issue x = None).
   unfold stval_issue, CSRPortWindow.CSRPortWindow.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap. rewrite Data.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmtval : mtval_reference s = None.
 { change (mtval_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmtval : previous q mtval_issue = None.
 { destruct q as [x|]; last reflexivity. change (mtval_issue x = None).
   unfold mtval_issue, CSRPortWindow.CSRPortWindow.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap. rewrite Addr Data.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsValue.issue.
 split; first (rewrite Rstval; left; exact Dstval).
 (rewrite Rmtval; left; exact Dmtval).
Qed.
Definition active_protocol := protocol RequestsValue.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_63_24_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_63_24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_63_24_requests choices inputs result Run Assumptions
   (restore_issue RequestsValue.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_63_24_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_56_31_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_56_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_56_31_requests choices inputs result Run Assumptions
   (restore_issue RequestsValue.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_56_31_active.
End ActiveValue.
From NutFixed Require Import CSRPortStatus CSRPortStatusIntent CSRPortStatusPolicy CSRPortStatusCones.
Module ActiveStatus.
Import CSRPortStatusInstructions CSRPortStatusPolicy CSRPortStatusHistory CSRPortStatusRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition status_enabled (s:Store.t) (b:bool) : option command :=
 let e45348 := branch (active s (45354%num)) None (Some (ReturnS (active s (45354%num)))) in
 let e45120 := branch (active s (45344%num)) e45348 None in
 let e45121 := branch (active s (45128%num)) (Some ReturnM) e45120 in
 let e41752 := branch (active s (45115%num)) e45121 e45120 in
 let e41756 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op0 s))) e41752 in
 let e41755 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op0 s))) e41756 in
 let e41754 := branch (active s (30706%num)) e41755 e41752 in
 let e41753 := branch (active s (30666%num)) e41754 e41752 in
 let e41744 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41753 e41752 in
 let e41749 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op1 s))) e41744 in
 let e41748 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op1 s))) e41749 in
 let e41747 := branch (active s (28545%num)) e41748 e41744 in
 let e41746 := branch (active s (28538%num)) e41747 e41744 in
 let e41745 := branch (active s (28500%num)) e41746 e41744 in
 let e41736 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41745 e41744 in
 let e41741 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op2 s))) e41736 in
 let e41740 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op2 s))) e41741 in
 let e41739 := branch (active s (26375%num)) e41740 e41736 in
 let e41738 := branch (active s (26368%num)) e41739 e41736 in
 let e41737 := branch (active s (26329%num)) e41738 e41736 in
 let e41729 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41737 e41736 in
 let e41733 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op3 s))) e41729 in
 let e41732 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op3 s))) e41733 in
 let e41731 := branch (active s (24168%num)) e41732 e41729 in
 let e41730 := branch (active s (24129%num)) e41731 e41729 in
 let e41721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41730 e41729 in
 let e41726 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op4 s))) e41721 in
 let e41725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op4 s))) e41726 in
 let e41724 := branch (active s (22008%num)) e41725 e41721 in
 let e41723 := branch (active s (22003%num)) e41724 e41721 in
 let e41722 := branch (active s (21965%num)) e41723 e41721 in
 let e41713 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41722 e41721 in
 let e41718 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op5 s))) e41713 in
 let e41717 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op5 s))) e41718 in
 let e41716 := branch (active s (19676%num)) e41717 e41713 in
 let e41715 := branch (active s (19670%num)) e41716 e41713 in
 let e41714 := branch (active s (19631%num)) e41715 e41713 in
 let e19335 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41714 e41713 in
 let e41711 := branch (active s (19315%num)) (Some (Exception (active s (19320%num)) (Store.acc (19164%num) s))) e19335 in
 let e41710 := branch b e41711 None in
 e41710.

Lemma silence q s : inactive q s -> RequestsStatus.issue q s.
Proof.
 move=> [Ref Idle].
 have Rstatus : status_reference s = None.
 { change (status_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dstatus : previous q status_issue = None.
 { destruct q as [x|]; last reflexivity. change (status_issue x = None).
   unfold status_issue, CSRPortWindow.CSRPortWindow.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap. rewrite U S M.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsStatus.issue.
 (rewrite Rstatus; left; split; [exact Dstatus|destruct q; exact I]).
Qed.
Definition active_protocol := protocol RequestsStatus.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_64_23_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_64_23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_64_23_requests choices inputs result Run Assumptions
   (restore_issue RequestsStatus.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_64_23_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_48_39_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_48_39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_48_39_requests choices inputs result Run Assumptions
   (restore_issue RequestsStatus.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_48_39_active.
End ActiveStatus.
