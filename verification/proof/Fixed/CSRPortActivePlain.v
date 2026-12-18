From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.

From NutFixed Require Import CSRPortArithmetic CSRPortALU CSRPortDecode CSRPortActivity CSRPortData CSRPortWrites CSRPortTrapLogic CSRPortWindow CSRPortRequestsPlain.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode CSRPortActivity.CSRPortActivity CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
From NutFixed Require Import CSRPortRelaxed CSRPortIntent.
Module ActiveRelaxed.
Import CSRPortIntent.CSRPortIntent CSRPortRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition mscratch_enabled (s:Store.t) (b:bool) : option request :=
 let e41454 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op0 s)) None in
 let e41453 := branch (active s (30706%num)) e41454 None in
 let e41452 := branch (active s (30666%num)) e41453 None in
 let e41446 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41452 None in
 let e41450 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op1 s)) e41446 in
 let e41449 := branch (active s (28545%num)) e41450 e41446 in
 let e41448 := branch (active s (28538%num)) e41449 e41446 in
 let e41447 := branch (active s (28500%num)) e41448 e41446 in
 let e41440 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41447 e41446 in
 let e41444 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op2 s)) e41440 in
 let e41443 := branch (active s (26375%num)) e41444 e41440 in
 let e41442 := branch (active s (26368%num)) e41443 e41440 in
 let e41441 := branch (active s (26329%num)) e41442 e41440 in
 let e41435 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41441 e41440 in
 let e41438 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op3 s)) e41435 in
 let e41437 := branch (active s (24168%num)) e41438 e41435 in
 let e41436 := branch (active s (24129%num)) e41437 e41435 in
 let e41429 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41436 e41435 in
 let e41433 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op4 s)) e41429 in
 let e41432 := branch (active s (22008%num)) e41433 e41429 in
 let e41431 := branch (active s (22003%num)) e41432 e41429 in
 let e41430 := branch (active s (21965%num)) e41431 e41429 in
 let e41423 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41430 e41429 in
 let e41427 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op5 s)) e41423 in
 let e41426 := branch (active s (19676%num)) e41427 e41423 in
 let e41425 := branch (active s (19670%num)) e41426 e41423 in
 let e41424 := branch (active s (19631%num)) e41425 e41423 in
 let e41422 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41424 e41423 in
 let e41421 := branch b e41422 None in
 e41421.

Definition sscratch_enabled (s:Store.t) (b:bool) : option request :=
 let e31227 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op0 s)) None in
 let e31226 := branch (active s (30706%num)) e31227 None in
 let e31225 := branch (active s (30666%num)) e31226 None in
 let e31219 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31225 None in
 let e31223 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op1 s)) e31219 in
 let e31222 := branch (active s (28545%num)) e31223 e31219 in
 let e31221 := branch (active s (28538%num)) e31222 e31219 in
 let e31220 := branch (active s (28500%num)) e31221 e31219 in
 let e31213 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31220 e31219 in
 let e31217 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op2 s)) e31213 in
 let e31216 := branch (active s (26375%num)) e31217 e31213 in
 let e31215 := branch (active s (26368%num)) e31216 e31213 in
 let e31214 := branch (active s (26329%num)) e31215 e31213 in
 let e31208 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31214 e31213 in
 let e31211 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op3 s)) e31208 in
 let e31210 := branch (active s (24168%num)) e31211 e31208 in
 let e31209 := branch (active s (24129%num)) e31210 e31208 in
 let e31202 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31209 e31208 in
 let e31206 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op4 s)) e31202 in
 let e31205 := branch (active s (22008%num)) e31206 e31202 in
 let e31204 := branch (active s (22003%num)) e31205 e31202 in
 let e31203 := branch (active s (21965%num)) e31204 e31202 in
 let e31196 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31203 e31202 in
 let e31200 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op5 s)) e31196 in
 let e31199 := branch (active s (19676%num)) e31200 e31196 in
 let e31198 := branch (active s (19670%num)) e31199 e31196 in
 let e31197 := branch (active s (19631%num)) e31198 e31196 in
 let e31195 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31197 e31196 in
 let e31194 := branch b e31195 None in
 e31194.

Definition pmpcfg0_enabled (s:Store.t) (b:bool) : option request :=
 let e37351 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op0 s)) None in
 let e37350 := branch (active s (30706%num)) e37351 None in
 let e37349 := branch (active s (30666%num)) e37350 None in
 let e37343 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37349 None in
 let e37347 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op1 s)) e37343 in
 let e37346 := branch (active s (28545%num)) e37347 e37343 in
 let e37345 := branch (active s (28538%num)) e37346 e37343 in
 let e37344 := branch (active s (28500%num)) e37345 e37343 in
 let e37337 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37344 e37343 in
 let e37341 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op2 s)) e37337 in
 let e37340 := branch (active s (26375%num)) e37341 e37337 in
 let e37339 := branch (active s (26368%num)) e37340 e37337 in
 let e37338 := branch (active s (26329%num)) e37339 e37337 in
 let e37332 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37338 e37337 in
 let e37335 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op3 s)) e37332 in
 let e37334 := branch (active s (24168%num)) e37335 e37332 in
 let e37333 := branch (active s (24129%num)) e37334 e37332 in
 let e37326 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37333 e37332 in
 let e37330 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op4 s)) e37326 in
 let e37329 := branch (active s (22008%num)) e37330 e37326 in
 let e37328 := branch (active s (22003%num)) e37329 e37326 in
 let e37327 := branch (active s (21965%num)) e37328 e37326 in
 let e37320 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37327 e37326 in
 let e37324 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op5 s)) e37320 in
 let e37323 := branch (active s (19676%num)) e37324 e37320 in
 let e37322 := branch (active s (19670%num)) e37323 e37320 in
 let e37321 := branch (active s (19631%num)) e37322 e37320 in
 let e37319 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37321 e37320 in
 let e37318 := branch b e37319 None in
 e37318.

Definition pmpcfg1_enabled (s:Store.t) (b:bool) : option request :=
 let e37280 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op0 s)) None in
 let e37279 := branch (active s (30706%num)) e37280 None in
 let e37278 := branch (active s (30666%num)) e37279 None in
 let e37272 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37278 None in
 let e37276 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op1 s)) e37272 in
 let e37275 := branch (active s (28545%num)) e37276 e37272 in
 let e37274 := branch (active s (28538%num)) e37275 e37272 in
 let e37273 := branch (active s (28500%num)) e37274 e37272 in
 let e37266 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37273 e37272 in
 let e37270 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op2 s)) e37266 in
 let e37269 := branch (active s (26375%num)) e37270 e37266 in
 let e37268 := branch (active s (26368%num)) e37269 e37266 in
 let e37267 := branch (active s (26329%num)) e37268 e37266 in
 let e37261 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37267 e37266 in
 let e37264 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op3 s)) e37261 in
 let e37263 := branch (active s (24168%num)) e37264 e37261 in
 let e37262 := branch (active s (24129%num)) e37263 e37261 in
 let e37255 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37262 e37261 in
 let e37259 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op4 s)) e37255 in
 let e37258 := branch (active s (22008%num)) e37259 e37255 in
 let e37257 := branch (active s (22003%num)) e37258 e37255 in
 let e37256 := branch (active s (21965%num)) e37257 e37255 in
 let e37249 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37256 e37255 in
 let e37253 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op5 s)) e37249 in
 let e37252 := branch (active s (19676%num)) e37253 e37249 in
 let e37251 := branch (active s (19670%num)) e37252 e37249 in
 let e37250 := branch (active s (19631%num)) e37251 e37249 in
 let e37248 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37250 e37249 in
 let e37247 := branch b e37248 None in
 e37247.

Lemma silence q s : inactive q s -> RequestsRelaxed.issue q s.
Proof.
 move=> [Ref Idle].
 have Rmscratch : mscratch_reference s = None.
 { change (mscratch_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmscratch : previous q mscratch_issue = None.
 { destruct q as [x|]; last reflexivity. change (mscratch_issue x = None).
   unfold mscratch_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rsscratch : sscratch_reference s = None.
 { change (sscratch_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsscratch : previous q sscratch_issue = None.
 { destruct q as [x|]; last reflexivity. change (sscratch_issue x = None).
   unfold sscratch_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rpmpcfg0 : pmpcfg0_reference s = None.
 { change (pmpcfg0_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpcfg0 : previous q pmpcfg0_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpcfg0_issue x = None).
   unfold pmpcfg0_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rpmpcfg1 : pmpcfg1_reference s = None.
 { change (pmpcfg1_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpcfg1 : previous q pmpcfg1_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpcfg1_issue x = None).
   unfold pmpcfg1_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsRelaxed.issue.
 split; first (rewrite Rmscratch; left; exact Dmscratch).
 split; first (rewrite Rsscratch; left; exact Dsscratch).
 split; first (rewrite Rpmpcfg0; left; exact Dpmpcfg0).
 (rewrite Rpmpcfg1; left; exact Dpmpcfg1).
Qed.
Definition active_protocol := protocol RequestsRelaxed.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_49_38_requests choices inputs result Run Assumptions
   (restore_issue RequestsRelaxed.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_67_20_requests choices inputs result Run Assumptions
   (restore_issue RequestsRelaxed.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_69_18_requests choices inputs result Run Assumptions
   (restore_issue RequestsRelaxed.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_70_17_requests choices inputs result Run Assumptions
   (restore_issue RequestsRelaxed.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_active.
End ActiveRelaxed.
From NutFixed Require Import CSRPortAddr.
Module ActiveAddr.
Import CSRPortAddrIntent CSRPortAddrRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition pmpaddr3_enabled (s:Store.t) (b:bool) : option request :=
 let e36002 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op0 s)) None in
 let e36001 := branch (active s (30706%num)) e36002 None in
 let e36000 := branch (active s (30666%num)) e36001 None in
 let e35994 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36000 None in
 let e35998 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op1 s)) e35994 in
 let e35997 := branch (active s (28545%num)) e35998 e35994 in
 let e35996 := branch (active s (28538%num)) e35997 e35994 in
 let e35995 := branch (active s (28500%num)) e35996 e35994 in
 let e35988 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e35995 e35994 in
 let e35992 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op2 s)) e35988 in
 let e35991 := branch (active s (26375%num)) e35992 e35988 in
 let e35990 := branch (active s (26368%num)) e35991 e35988 in
 let e35989 := branch (active s (26329%num)) e35990 e35988 in
 let e35983 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e35989 e35988 in
 let e35986 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op3 s)) e35983 in
 let e35985 := branch (active s (24168%num)) e35986 e35983 in
 let e35984 := branch (active s (24129%num)) e35985 e35983 in
 let e35977 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e35984 e35983 in
 let e35981 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op4 s)) e35977 in
 let e35980 := branch (active s (22008%num)) e35981 e35977 in
 let e35979 := branch (active s (22003%num)) e35980 e35977 in
 let e35978 := branch (active s (21965%num)) e35979 e35977 in
 let e35971 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e35978 e35977 in
 let e35975 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op5 s)) e35971 in
 let e35974 := branch (active s (19676%num)) e35975 e35971 in
 let e35973 := branch (active s (19670%num)) e35974 e35971 in
 let e35972 := branch (active s (19631%num)) e35973 e35971 in
 let e35970 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e35972 e35971 in
 let e35969 := branch b e35970 None in
 e35969.

Definition pmpaddr2_enabled (s:Store.t) (b:bool) : option request :=
 let e36073 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op0 s)) None in
 let e36072 := branch (active s (30706%num)) e36073 None in
 let e36071 := branch (active s (30666%num)) e36072 None in
 let e36065 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36071 None in
 let e36069 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op1 s)) e36065 in
 let e36068 := branch (active s (28545%num)) e36069 e36065 in
 let e36067 := branch (active s (28538%num)) e36068 e36065 in
 let e36066 := branch (active s (28500%num)) e36067 e36065 in
 let e36059 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36066 e36065 in
 let e36063 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op2 s)) e36059 in
 let e36062 := branch (active s (26375%num)) e36063 e36059 in
 let e36061 := branch (active s (26368%num)) e36062 e36059 in
 let e36060 := branch (active s (26329%num)) e36061 e36059 in
 let e36054 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36060 e36059 in
 let e36057 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op3 s)) e36054 in
 let e36056 := branch (active s (24168%num)) e36057 e36054 in
 let e36055 := branch (active s (24129%num)) e36056 e36054 in
 let e36048 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36055 e36054 in
 let e36052 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op4 s)) e36048 in
 let e36051 := branch (active s (22008%num)) e36052 e36048 in
 let e36050 := branch (active s (22003%num)) e36051 e36048 in
 let e36049 := branch (active s (21965%num)) e36050 e36048 in
 let e36042 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36049 e36048 in
 let e36046 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op5 s)) e36042 in
 let e36045 := branch (active s (19676%num)) e36046 e36042 in
 let e36044 := branch (active s (19670%num)) e36045 e36042 in
 let e36043 := branch (active s (19631%num)) e36044 e36042 in
 let e36041 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36043 e36042 in
 let e36040 := branch b e36041 None in
 e36040.

Definition pmpaddr1_enabled (s:Store.t) (b:bool) : option request :=
 let e36144 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op0 s)) None in
 let e36143 := branch (active s (30706%num)) e36144 None in
 let e36142 := branch (active s (30666%num)) e36143 None in
 let e36136 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36142 None in
 let e36140 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op1 s)) e36136 in
 let e36139 := branch (active s (28545%num)) e36140 e36136 in
 let e36138 := branch (active s (28538%num)) e36139 e36136 in
 let e36137 := branch (active s (28500%num)) e36138 e36136 in
 let e36130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36137 e36136 in
 let e36134 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op2 s)) e36130 in
 let e36133 := branch (active s (26375%num)) e36134 e36130 in
 let e36132 := branch (active s (26368%num)) e36133 e36130 in
 let e36131 := branch (active s (26329%num)) e36132 e36130 in
 let e36125 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36131 e36130 in
 let e36128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op3 s)) e36125 in
 let e36127 := branch (active s (24168%num)) e36128 e36125 in
 let e36126 := branch (active s (24129%num)) e36127 e36125 in
 let e36119 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36126 e36125 in
 let e36123 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op4 s)) e36119 in
 let e36122 := branch (active s (22008%num)) e36123 e36119 in
 let e36121 := branch (active s (22003%num)) e36122 e36119 in
 let e36120 := branch (active s (21965%num)) e36121 e36119 in
 let e36113 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36120 e36119 in
 let e36117 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op5 s)) e36113 in
 let e36116 := branch (active s (19676%num)) e36117 e36113 in
 let e36115 := branch (active s (19670%num)) e36116 e36113 in
 let e36114 := branch (active s (19631%num)) e36115 e36113 in
 let e36112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36114 e36113 in
 let e36111 := branch b e36112 None in
 e36111.

Definition pmpaddr0_enabled (s:Store.t) (b:bool) : option request :=
 let e36215 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op0 s)) None in
 let e36214 := branch (active s (30706%num)) e36215 None in
 let e36213 := branch (active s (30666%num)) e36214 None in
 let e36207 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36213 None in
 let e36211 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op1 s)) e36207 in
 let e36210 := branch (active s (28545%num)) e36211 e36207 in
 let e36209 := branch (active s (28538%num)) e36210 e36207 in
 let e36208 := branch (active s (28500%num)) e36209 e36207 in
 let e36201 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36208 e36207 in
 let e36205 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op2 s)) e36201 in
 let e36204 := branch (active s (26375%num)) e36205 e36201 in
 let e36203 := branch (active s (26368%num)) e36204 e36201 in
 let e36202 := branch (active s (26329%num)) e36203 e36201 in
 let e36196 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36202 e36201 in
 let e36199 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op3 s)) e36196 in
 let e36198 := branch (active s (24168%num)) e36199 e36196 in
 let e36197 := branch (active s (24129%num)) e36198 e36196 in
 let e36190 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36197 e36196 in
 let e36194 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op4 s)) e36190 in
 let e36193 := branch (active s (22008%num)) e36194 e36190 in
 let e36192 := branch (active s (22003%num)) e36193 e36190 in
 let e36191 := branch (active s (21965%num)) e36192 e36190 in
 let e36184 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36191 e36190 in
 let e36188 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op5 s)) e36184 in
 let e36187 := branch (active s (19676%num)) e36188 e36184 in
 let e36186 := branch (active s (19670%num)) e36187 e36184 in
 let e36185 := branch (active s (19631%num)) e36186 e36184 in
 let e36183 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36185 e36184 in
 let e36182 := branch b e36183 None in
 e36182.

Lemma silence q s : inactive q s -> RequestsAddr.issue q s.
Proof.
 move=> [Ref Idle].
 have Rpmpaddr3 : pmpaddr3_reference s = None.
 { change (pmpaddr3_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpaddr3 : previous q pmpaddr3_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpaddr3_issue x = None).
   unfold pmpaddr3_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rpmpaddr2 : pmpaddr2_reference s = None.
 { change (pmpaddr2_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpaddr2 : previous q pmpaddr2_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpaddr2_issue x = None).
   unfold pmpaddr2_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rpmpaddr1 : pmpaddr1_reference s = None.
 { change (pmpaddr1_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpaddr1 : previous q pmpaddr1_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpaddr1_issue x = None).
   unfold pmpaddr1_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rpmpaddr0 : pmpaddr0_reference s = None.
 { change (pmpaddr0_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpaddr0 : previous q pmpaddr0_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpaddr0_issue x = None).
   unfold pmpaddr0_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsAddr.issue.
 split; first (rewrite Rpmpaddr3; left; exact Dpmpaddr3).
 split; first (rewrite Rpmpaddr2; left; exact Dpmpaddr2).
 split; first (rewrite Rpmpaddr1; left; exact Dpmpaddr1).
 (rewrite Rpmpaddr0; left; exact Dpmpaddr0).
Qed.
Definition active_protocol := protocol RequestsAddr.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_76_11_requests choices inputs result Run Assumptions
   (restore_issue RequestsAddr.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_76_11_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_75_12_requests choices inputs result Run Assumptions
   (restore_issue RequestsAddr.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_75_12_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_74_13_requests choices inputs result Run Assumptions
   (restore_issue RequestsAddr.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_74_13_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_73_14_requests choices inputs result Run Assumptions
   (restore_issue RequestsAddr.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_73_14_active.
End ActiveAddr.
From NutFixed Require Import CSRPortConfig.
Module ActiveConfig.
Import CSRPortConfigIntent CSRPortConfigRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition pmpcfg3_enabled (s:Store.t) (b:bool) : option request :=
 let e37138 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op0 s)) None in
 let e37137 := branch (active s (30706%num)) e37138 None in
 let e37136 := branch (active s (30666%num)) e37137 None in
 let e37130 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37136 None in
 let e37134 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op1 s)) e37130 in
 let e37133 := branch (active s (28545%num)) e37134 e37130 in
 let e37132 := branch (active s (28538%num)) e37133 e37130 in
 let e37131 := branch (active s (28500%num)) e37132 e37130 in
 let e37124 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37131 e37130 in
 let e37128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op2 s)) e37124 in
 let e37127 := branch (active s (26375%num)) e37128 e37124 in
 let e37126 := branch (active s (26368%num)) e37127 e37124 in
 let e37125 := branch (active s (26329%num)) e37126 e37124 in
 let e37119 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37125 e37124 in
 let e37122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op3 s)) e37119 in
 let e37121 := branch (active s (24168%num)) e37122 e37119 in
 let e37120 := branch (active s (24129%num)) e37121 e37119 in
 let e37113 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37120 e37119 in
 let e37117 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op4 s)) e37113 in
 let e37116 := branch (active s (22008%num)) e37117 e37113 in
 let e37115 := branch (active s (22003%num)) e37116 e37113 in
 let e37114 := branch (active s (21965%num)) e37115 e37113 in
 let e37107 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37114 e37113 in
 let e37111 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op5 s)) e37107 in
 let e37110 := branch (active s (19676%num)) e37111 e37107 in
 let e37109 := branch (active s (19670%num)) e37110 e37107 in
 let e37108 := branch (active s (19631%num)) e37109 e37107 in
 let e37106 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37108 e37107 in
 let e37105 := branch b e37106 None in
 e37105.

Definition pmpcfg2_enabled (s:Store.t) (b:bool) : option request :=
 let e37209 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op0 s)) None in
 let e37208 := branch (active s (30706%num)) e37209 None in
 let e37207 := branch (active s (30666%num)) e37208 None in
 let e37201 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37207 None in
 let e37205 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op1 s)) e37201 in
 let e37204 := branch (active s (28545%num)) e37205 e37201 in
 let e37203 := branch (active s (28538%num)) e37204 e37201 in
 let e37202 := branch (active s (28500%num)) e37203 e37201 in
 let e37195 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37202 e37201 in
 let e37199 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op2 s)) e37195 in
 let e37198 := branch (active s (26375%num)) e37199 e37195 in
 let e37197 := branch (active s (26368%num)) e37198 e37195 in
 let e37196 := branch (active s (26329%num)) e37197 e37195 in
 let e37190 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37196 e37195 in
 let e37193 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op3 s)) e37190 in
 let e37192 := branch (active s (24168%num)) e37193 e37190 in
 let e37191 := branch (active s (24129%num)) e37192 e37190 in
 let e37184 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37191 e37190 in
 let e37188 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op4 s)) e37184 in
 let e37187 := branch (active s (22008%num)) e37188 e37184 in
 let e37186 := branch (active s (22003%num)) e37187 e37184 in
 let e37185 := branch (active s (21965%num)) e37186 e37184 in
 let e37178 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37185 e37184 in
 let e37182 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op5 s)) e37178 in
 let e37181 := branch (active s (19676%num)) e37182 e37178 in
 let e37180 := branch (active s (19670%num)) e37181 e37178 in
 let e37179 := branch (active s (19631%num)) e37180 e37178 in
 let e37177 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37179 e37178 in
 let e37176 := branch b e37177 None in
 e37176.

Definition stvec_enabled (s:Store.t) (b:bool) : option request :=
 let e31511 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op0 s)) None in
 let e31510 := branch (active s (30706%num)) e31511 None in
 let e31509 := branch (active s (30666%num)) e31510 None in
 let e31503 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31509 None in
 let e31507 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op1 s)) e31503 in
 let e31506 := branch (active s (28545%num)) e31507 e31503 in
 let e31505 := branch (active s (28538%num)) e31506 e31503 in
 let e31504 := branch (active s (28500%num)) e31505 e31503 in
 let e31497 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31504 e31503 in
 let e31501 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op2 s)) e31497 in
 let e31500 := branch (active s (26375%num)) e31501 e31497 in
 let e31499 := branch (active s (26368%num)) e31500 e31497 in
 let e31498 := branch (active s (26329%num)) e31499 e31497 in
 let e31492 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31498 e31497 in
 let e31495 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op3 s)) e31492 in
 let e31494 := branch (active s (24168%num)) e31495 e31492 in
 let e31493 := branch (active s (24129%num)) e31494 e31492 in
 let e31486 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31493 e31492 in
 let e31490 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op4 s)) e31486 in
 let e31489 := branch (active s (22008%num)) e31490 e31486 in
 let e31488 := branch (active s (22003%num)) e31489 e31486 in
 let e31487 := branch (active s (21965%num)) e31488 e31486 in
 let e31480 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31487 e31486 in
 let e31484 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op5 s)) e31480 in
 let e31483 := branch (active s (19676%num)) e31484 e31480 in
 let e31482 := branch (active s (19670%num)) e31483 e31480 in
 let e31481 := branch (active s (19631%num)) e31482 e31480 in
 let e31479 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31481 e31480 in
 let e31478 := branch b e31479 None in
 e31478.

Definition scounteren_enabled (s:Store.t) (b:bool) : option request :=
 let e31440 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op0 s)) None in
 let e31439 := branch (active s (30706%num)) e31440 None in
 let e31438 := branch (active s (30666%num)) e31439 None in
 let e31432 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31438 None in
 let e31436 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op1 s)) e31432 in
 let e31435 := branch (active s (28545%num)) e31436 e31432 in
 let e31434 := branch (active s (28538%num)) e31435 e31432 in
 let e31433 := branch (active s (28500%num)) e31434 e31432 in
 let e31426 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31433 e31432 in
 let e31430 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op2 s)) e31426 in
 let e31429 := branch (active s (26375%num)) e31430 e31426 in
 let e31428 := branch (active s (26368%num)) e31429 e31426 in
 let e31427 := branch (active s (26329%num)) e31428 e31426 in
 let e31421 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31427 e31426 in
 let e31424 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op3 s)) e31421 in
 let e31423 := branch (active s (24168%num)) e31424 e31421 in
 let e31422 := branch (active s (24129%num)) e31423 e31421 in
 let e31415 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31422 e31421 in
 let e31419 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op4 s)) e31415 in
 let e31418 := branch (active s (22008%num)) e31419 e31415 in
 let e31417 := branch (active s (22003%num)) e31418 e31415 in
 let e31416 := branch (active s (21965%num)) e31417 e31415 in
 let e31409 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31416 e31415 in
 let e31413 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op5 s)) e31409 in
 let e31412 := branch (active s (19676%num)) e31413 e31409 in
 let e31411 := branch (active s (19670%num)) e31412 e31409 in
 let e31410 := branch (active s (19631%num)) e31411 e31409 in
 let e31408 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31410 e31409 in
 let e31407 := branch b e31408 None in
 e31407.

Lemma silence q s : inactive q s -> RequestsConfig.issue q s.
Proof.
 move=> [Ref Idle].
 have Rpmpcfg3 : pmpcfg3_reference s = None.
 { change (pmpcfg3_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpcfg3 : previous q pmpcfg3_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpcfg3_issue x = None).
   unfold pmpcfg3_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rpmpcfg2 : pmpcfg2_reference s = None.
 { change (pmpcfg2_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dpmpcfg2 : previous q pmpcfg2_issue = None.
 { destruct q as [x|]; last reflexivity. change (pmpcfg2_issue x = None).
   unfold pmpcfg2_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rstvec : stvec_reference s = None.
 { change (stvec_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dstvec : previous q stvec_issue = None.
 { destruct q as [x|]; last reflexivity. change (stvec_issue x = None).
   unfold stvec_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rscounteren : scounteren_reference s = None.
 { change (scounteren_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dscounteren : previous q scounteren_issue = None.
 { destruct q as [x|]; last reflexivity. change (scounteren_issue x = None).
   unfold scounteren_issue, CSRPortWrites.CSRPortWrites.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsConfig.issue.
 split; first (rewrite Rpmpcfg3; left; exact Dpmpcfg3).
 split; first (rewrite Rpmpcfg2; left; exact Dpmpcfg2).
 split; first (rewrite Rstvec; left; exact Dstvec).
 (rewrite Rscounteren; left; exact Dscounteren).
Qed.
Definition active_protocol := protocol RequestsConfig.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_72_15_requests choices inputs result Run Assumptions
   (restore_issue RequestsConfig.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_72_15_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_71_16_requests choices inputs result Run Assumptions
   (restore_issue RequestsConfig.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_71_16_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_61_26_requests choices inputs result Run Assumptions
   (restore_issue RequestsConfig.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_61_26_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_59_28_requests choices inputs result Run Assumptions
   (restore_issue RequestsConfig.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_59_28_active.
End ActiveConfig.
