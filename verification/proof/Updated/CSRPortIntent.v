From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero.

From NutUpdated Require Import CSRPortSourceCones CSRPortArithmetic CSRPortDecode CSRPortData DUTAdd64Cone.
Import CSRPortSourceCones.CSRPortSourceCones CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
From NutUpdated Require Import CSRPortALU CSRPortMasks CSRPortWrites.
Import CSRPortALU.CSRPortALU CSRPortMasks.CSRPortMasks CSRPortWrites.CSRPortWrites.
Module CSRPortIntent.
(* Match control flow and source operands before the write-data ALU.
   The reference decode tests the instruction's opcode and funct3.
   Valid, legality, CSR presence and write suppression are control inputs. *)
Definition branch (condition:bool) (l r:option request) := if condition then l else r.
Lemma route s c condition l r x y :
 condition = active s c -> option_map data l = x -> option_map data r = y ->
 option_map data (branch condition l r) = choose s c x y.
Proof. move=> -> <- <-. unfold branch,choose. by case: (active s c). Qed.


Definition mscratch_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 832))))
 then Some (ex_request s) else None.
Definition mscratch_reference (s:Store.t) : option request :=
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
 let e41421 := branch (active s (11610%num)) e41422 None in
 e41421.
Lemma mscratch_projection s : operands s -> mscratch_effects s ->
 option_map data (mscratch_issue s) = issue s (79037%num) (79036%num) /\
 option_map data (mscratch_reference s) = mscratch_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41428 [M41434 [M41439 [M41445 [M41451 [M41482 [M79036 [C20442 [C22774 [C24936 [C27141 [C29311 [C41420 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,mscratch_issue,choose,active. rewrite Gate M79036 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 832))))).
 - have H21510 : option_map data None = None by reflexivity.
   have H41428 : option_map data (Some (op5 s)) = Some (Store.acc (41428%num) s) by rewrite M41428 R5.
   have H41434 : option_map data (Some (op4 s)) = Some (Store.acc (41434%num) s) by rewrite M41434 R4.
   have H41439 : option_map data (Some (op3 s)) = Some (Store.acc (41439%num) s) by rewrite M41439 R3.
   have H41445 : option_map data (Some (op2 s)) = Some (Store.acc (41445%num) s) by rewrite M41445 R2.
   have H41451 : option_map data (Some (op1 s)) = Some (Store.acc (41451%num) s) by rewrite M41451 R1.
   have H41482 : option_map data (Some (op0 s)) = Some (Store.acc (41482%num) s) by rewrite M41482 R0.
   have G41420 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) = active s (41420%num) by rewrite /active C41420.
   pose e41454 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op0 s)) None.
   pose a41454 := choose s (41420%num) (Some (Store.acc (41482%num) s)) None.
   have H41454 : option_map data e41454 = a41454 := route s (41420%num) _ (Some (op0 s)) None (Some (Store.acc (41482%num) s)) None G41420 H41482 H21510.
   pose e41453 := branch (active s (30706%num)) e41454 None.
   pose a41453 := choose s (30706%num) a41454 None.
   have H41453 : option_map data e41453 = a41453 := route s (30706%num) (active s (30706%num)) e41454 None a41454 None Logic.eq_refl H41454 H21510.
   pose e41452 := branch (active s (30666%num)) e41453 None.
   pose a41452 := choose s (30666%num) a41453 None.
   have H41452 : option_map data e41452 = a41452 := route s (30666%num) (active s (30666%num)) e41453 None a41453 None Logic.eq_refl H41453 H21510.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e41446 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41452 None.
   pose a41446 := choose s (30588%num) a41452 None.
   have H41446 : option_map data e41446 = a41446 := route s (30588%num) _ e41452 None a41452 None G30588 H41452 H21510.
   have G29311 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) = active s (29311%num) by rewrite /active C29311.
   pose e41450 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op1 s)) e41446.
   pose a41450 := choose s (29311%num) (Some (Store.acc (41451%num) s)) a41446.
   have H41450 : option_map data e41450 = a41450 := route s (29311%num) _ (Some (op1 s)) e41446 (Some (Store.acc (41451%num) s)) a41446 G29311 H41451 H41446.
   pose e41449 := branch (active s (28545%num)) e41450 e41446.
   pose a41449 := choose s (28545%num) a41450 a41446.
   have H41449 : option_map data e41449 = a41449 := route s (28545%num) (active s (28545%num)) e41450 e41446 a41450 a41446 Logic.eq_refl H41450 H41446.
   pose e41448 := branch (active s (28538%num)) e41449 e41446.
   pose a41448 := choose s (28538%num) a41449 a41446.
   have H41448 : option_map data e41448 = a41448 := route s (28538%num) (active s (28538%num)) e41449 e41446 a41449 a41446 Logic.eq_refl H41449 H41446.
   pose e41447 := branch (active s (28500%num)) e41448 e41446.
   pose a41447 := choose s (28500%num) a41448 a41446.
   have H41447 : option_map data e41447 = a41447 := route s (28500%num) (active s (28500%num)) e41448 e41446 a41448 a41446 Logic.eq_refl H41448 H41446.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e41440 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41447 e41446.
   pose a41440 := choose s (28418%num) a41447 a41446.
   have H41440 : option_map data e41440 = a41440 := route s (28418%num) _ e41447 e41446 a41447 a41446 G28418 H41447 H41446.
   have G27141 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) = active s (27141%num) by rewrite /active C27141.
   pose e41444 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op2 s)) e41440.
   pose a41444 := choose s (27141%num) (Some (Store.acc (41445%num) s)) a41440.
   have H41444 : option_map data e41444 = a41444 := route s (27141%num) _ (Some (op2 s)) e41440 (Some (Store.acc (41445%num) s)) a41440 G27141 H41445 H41440.
   pose e41443 := branch (active s (26375%num)) e41444 e41440.
   pose a41443 := choose s (26375%num) a41444 a41440.
   have H41443 : option_map data e41443 = a41443 := route s (26375%num) (active s (26375%num)) e41444 e41440 a41444 a41440 Logic.eq_refl H41444 H41440.
   pose e41442 := branch (active s (26368%num)) e41443 e41440.
   pose a41442 := choose s (26368%num) a41443 a41440.
   have H41442 : option_map data e41442 = a41442 := route s (26368%num) (active s (26368%num)) e41443 e41440 a41443 a41440 Logic.eq_refl H41443 H41440.
   pose e41441 := branch (active s (26329%num)) e41442 e41440.
   pose a41441 := choose s (26329%num) a41442 a41440.
   have H41441 : option_map data e41441 = a41441 := route s (26329%num) (active s (26329%num)) e41442 e41440 a41442 a41440 Logic.eq_refl H41442 H41440.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e41435 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41441 e41440.
   pose a41435 := choose s (26247%num) a41441 a41440.
   have H41435 : option_map data e41435 = a41435 := route s (26247%num) _ e41441 e41440 a41441 a41440 G26247 H41441 H41440.
   have G24936 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) = active s (24936%num) by rewrite /active C24936.
   pose e41438 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op3 s)) e41435.
   pose a41438 := choose s (24936%num) (Some (Store.acc (41439%num) s)) a41435.
   have H41438 : option_map data e41438 = a41438 := route s (24936%num) _ (Some (op3 s)) e41435 (Some (Store.acc (41439%num) s)) a41435 G24936 H41439 H41435.
   pose e41437 := branch (active s (24168%num)) e41438 e41435.
   pose a41437 := choose s (24168%num) a41438 a41435.
   have H41437 : option_map data e41437 = a41437 := route s (24168%num) (active s (24168%num)) e41438 e41435 a41438 a41435 Logic.eq_refl H41438 H41435.
   pose e41436 := branch (active s (24129%num)) e41437 e41435.
   pose a41436 := choose s (24129%num) a41437 a41435.
   have H41436 : option_map data e41436 = a41436 := route s (24129%num) (active s (24129%num)) e41437 e41435 a41437 a41435 Logic.eq_refl H41437 H41435.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e41429 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41436 e41435.
   pose a41429 := choose s (24051%num) a41436 a41435.
   have H41429 : option_map data e41429 = a41429 := route s (24051%num) _ e41436 e41435 a41436 a41435 G24051 H41436 H41435.
   have G22774 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) = active s (22774%num) by rewrite /active C22774.
   pose e41433 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op4 s)) e41429.
   pose a41433 := choose s (22774%num) (Some (Store.acc (41434%num) s)) a41429.
   have H41433 : option_map data e41433 = a41433 := route s (22774%num) _ (Some (op4 s)) e41429 (Some (Store.acc (41434%num) s)) a41429 G22774 H41434 H41429.
   pose e41432 := branch (active s (22008%num)) e41433 e41429.
   pose a41432 := choose s (22008%num) a41433 a41429.
   have H41432 : option_map data e41432 = a41432 := route s (22008%num) (active s (22008%num)) e41433 e41429 a41433 a41429 Logic.eq_refl H41433 H41429.
   pose e41431 := branch (active s (22003%num)) e41432 e41429.
   pose a41431 := choose s (22003%num) a41432 a41429.
   have H41431 : option_map data e41431 = a41431 := route s (22003%num) (active s (22003%num)) e41432 e41429 a41432 a41429 Logic.eq_refl H41432 H41429.
   pose e41430 := branch (active s (21965%num)) e41431 e41429.
   pose a41430 := choose s (21965%num) a41431 a41429.
   have H41430 : option_map data e41430 = a41430 := route s (21965%num) (active s (21965%num)) e41431 e41429 a41431 a41429 Logic.eq_refl H41431 H41429.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e41423 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41430 e41429.
   pose a41423 := choose s (21887%num) a41430 a41429.
   have H41423 : option_map data e41423 = a41423 := route s (21887%num) _ e41430 e41429 a41430 a41429 G21887 H41430 H41429.
   have G20442 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) = active s (20442%num) by rewrite /active C20442.
   pose e41427 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832)))) (Some (op5 s)) e41423.
   pose a41427 := choose s (20442%num) (Some (Store.acc (41428%num) s)) a41423.
   have H41427 : option_map data e41427 = a41427 := route s (20442%num) _ (Some (op5 s)) e41423 (Some (Store.acc (41428%num) s)) a41423 G20442 H41428 H41423.
   pose e41426 := branch (active s (19676%num)) e41427 e41423.
   pose a41426 := choose s (19676%num) a41427 a41423.
   have H41426 : option_map data e41426 = a41426 := route s (19676%num) (active s (19676%num)) e41427 e41423 a41427 a41423 Logic.eq_refl H41427 H41423.
   pose e41425 := branch (active s (19670%num)) e41426 e41423.
   pose a41425 := choose s (19670%num) a41426 a41423.
   have H41425 : option_map data e41425 = a41425 := route s (19670%num) (active s (19670%num)) e41426 e41423 a41426 a41423 Logic.eq_refl H41426 H41423.
   pose e41424 := branch (active s (19631%num)) e41425 e41423.
   pose a41424 := choose s (19631%num) a41425 a41423.
   have H41424 : option_map data e41424 = a41424 := route s (19631%num) (active s (19631%num)) e41425 e41423 a41425 a41423 Logic.eq_refl H41425 H41423.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e41422 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41424 e41423.
   pose a41422 := choose s (19553%num) a41424 a41423.
   have H41422 : option_map data e41422 = a41422 := route s (19553%num) _ e41424 e41423 a41424 a41423 G19553 H41424 H41423.
   pose e41421 := branch (active s (11610%num)) e41422 None.
   pose a41421 := choose s (11610%num) a41422 None.
   have H41421 : option_map data e41421 = a41421 := route s (11610%num) (active s (11610%num)) e41422 None a41422 None Logic.eq_refl H41422 H21510.
   exact H41421.
Qed.
Definition sscratch_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78886%num) s) (literal 9 (from_nat 9 320))))
 then Some (ex_request s) else None.
Definition sscratch_reference (s:Store.t) : option request :=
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
 let e31194 := branch (active s (11610%num)) e31195 None in
 e31194.
Lemma sscratch_projection s : operands s -> sscratch_effects s ->
 option_map data (sscratch_issue s) = issue s (79202%num) (79201%num) /\
 option_map data (sscratch_reference s) = sscratch_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M31201 [M31207 [M31212 [M31218 [M31224 [M31255 [M79201 [C19717 [C22049 [C24211 [C26416 [C28586 [C31193 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,sscratch_issue,choose,active. rewrite Gate M79201 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78886%num) s) (literal 9 (from_nat 9 320))))).
 - have H21044 : option_map data None = None by reflexivity.
   have H31201 : option_map data (Some (op5 s)) = Some (Store.acc (31201%num) s) by rewrite M31201 R5.
   have H31207 : option_map data (Some (op4 s)) = Some (Store.acc (31207%num) s) by rewrite M31207 R4.
   have H31212 : option_map data (Some (op3 s)) = Some (Store.acc (31212%num) s) by rewrite M31212 R3.
   have H31218 : option_map data (Some (op2 s)) = Some (Store.acc (31218%num) s) by rewrite M31218 R2.
   have H31224 : option_map data (Some (op1 s)) = Some (Store.acc (31224%num) s) by rewrite M31224 R1.
   have H31255 : option_map data (Some (op0 s)) = Some (Store.acc (31255%num) s) by rewrite M31255 R0.
   have G31193 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) = active s (31193%num) by rewrite /active C31193.
   pose e31227 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op0 s)) None.
   pose a31227 := choose s (31193%num) (Some (Store.acc (31255%num) s)) None.
   have H31227 : option_map data e31227 = a31227 := route s (31193%num) _ (Some (op0 s)) None (Some (Store.acc (31255%num) s)) None G31193 H31255 H21044.
   pose e31226 := branch (active s (30706%num)) e31227 None.
   pose a31226 := choose s (30706%num) a31227 None.
   have H31226 : option_map data e31226 = a31226 := route s (30706%num) (active s (30706%num)) e31227 None a31227 None Logic.eq_refl H31227 H21044.
   pose e31225 := branch (active s (30666%num)) e31226 None.
   pose a31225 := choose s (30666%num) a31226 None.
   have H31225 : option_map data e31225 = a31225 := route s (30666%num) (active s (30666%num)) e31226 None a31226 None Logic.eq_refl H31226 H21044.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e31219 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31225 None.
   pose a31219 := choose s (30588%num) a31225 None.
   have H31219 : option_map data e31219 = a31219 := route s (30588%num) _ e31225 None a31225 None G30588 H31225 H21044.
   have G28586 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) = active s (28586%num) by rewrite /active C28586.
   pose e31223 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op1 s)) e31219.
   pose a31223 := choose s (28586%num) (Some (Store.acc (31224%num) s)) a31219.
   have H31223 : option_map data e31223 = a31223 := route s (28586%num) _ (Some (op1 s)) e31219 (Some (Store.acc (31224%num) s)) a31219 G28586 H31224 H31219.
   pose e31222 := branch (active s (28545%num)) e31223 e31219.
   pose a31222 := choose s (28545%num) a31223 a31219.
   have H31222 : option_map data e31222 = a31222 := route s (28545%num) (active s (28545%num)) e31223 e31219 a31223 a31219 Logic.eq_refl H31223 H31219.
   pose e31221 := branch (active s (28538%num)) e31222 e31219.
   pose a31221 := choose s (28538%num) a31222 a31219.
   have H31221 : option_map data e31221 = a31221 := route s (28538%num) (active s (28538%num)) e31222 e31219 a31222 a31219 Logic.eq_refl H31222 H31219.
   pose e31220 := branch (active s (28500%num)) e31221 e31219.
   pose a31220 := choose s (28500%num) a31221 a31219.
   have H31220 : option_map data e31220 = a31220 := route s (28500%num) (active s (28500%num)) e31221 e31219 a31221 a31219 Logic.eq_refl H31221 H31219.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e31213 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31220 e31219.
   pose a31213 := choose s (28418%num) a31220 a31219.
   have H31213 : option_map data e31213 = a31213 := route s (28418%num) _ e31220 e31219 a31220 a31219 G28418 H31220 H31219.
   have G26416 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) = active s (26416%num) by rewrite /active C26416.
   pose e31217 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op2 s)) e31213.
   pose a31217 := choose s (26416%num) (Some (Store.acc (31218%num) s)) a31213.
   have H31217 : option_map data e31217 = a31217 := route s (26416%num) _ (Some (op2 s)) e31213 (Some (Store.acc (31218%num) s)) a31213 G26416 H31218 H31213.
   pose e31216 := branch (active s (26375%num)) e31217 e31213.
   pose a31216 := choose s (26375%num) a31217 a31213.
   have H31216 : option_map data e31216 = a31216 := route s (26375%num) (active s (26375%num)) e31217 e31213 a31217 a31213 Logic.eq_refl H31217 H31213.
   pose e31215 := branch (active s (26368%num)) e31216 e31213.
   pose a31215 := choose s (26368%num) a31216 a31213.
   have H31215 : option_map data e31215 = a31215 := route s (26368%num) (active s (26368%num)) e31216 e31213 a31216 a31213 Logic.eq_refl H31216 H31213.
   pose e31214 := branch (active s (26329%num)) e31215 e31213.
   pose a31214 := choose s (26329%num) a31215 a31213.
   have H31214 : option_map data e31214 = a31214 := route s (26329%num) (active s (26329%num)) e31215 e31213 a31215 a31213 Logic.eq_refl H31215 H31213.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e31208 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31214 e31213.
   pose a31208 := choose s (26247%num) a31214 a31213.
   have H31208 : option_map data e31208 = a31208 := route s (26247%num) _ e31214 e31213 a31214 a31213 G26247 H31214 H31213.
   have G24211 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) = active s (24211%num) by rewrite /active C24211.
   pose e31211 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op3 s)) e31208.
   pose a31211 := choose s (24211%num) (Some (Store.acc (31212%num) s)) a31208.
   have H31211 : option_map data e31211 = a31211 := route s (24211%num) _ (Some (op3 s)) e31208 (Some (Store.acc (31212%num) s)) a31208 G24211 H31212 H31208.
   pose e31210 := branch (active s (24168%num)) e31211 e31208.
   pose a31210 := choose s (24168%num) a31211 a31208.
   have H31210 : option_map data e31210 = a31210 := route s (24168%num) (active s (24168%num)) e31211 e31208 a31211 a31208 Logic.eq_refl H31211 H31208.
   pose e31209 := branch (active s (24129%num)) e31210 e31208.
   pose a31209 := choose s (24129%num) a31210 a31208.
   have H31209 : option_map data e31209 = a31209 := route s (24129%num) (active s (24129%num)) e31210 e31208 a31210 a31208 Logic.eq_refl H31210 H31208.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e31202 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31209 e31208.
   pose a31202 := choose s (24051%num) a31209 a31208.
   have H31202 : option_map data e31202 = a31202 := route s (24051%num) _ e31209 e31208 a31209 a31208 G24051 H31209 H31208.
   have G22049 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) = active s (22049%num) by rewrite /active C22049.
   pose e31206 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op4 s)) e31202.
   pose a31206 := choose s (22049%num) (Some (Store.acc (31207%num) s)) a31202.
   have H31206 : option_map data e31206 = a31206 := route s (22049%num) _ (Some (op4 s)) e31202 (Some (Store.acc (31207%num) s)) a31202 G22049 H31207 H31202.
   pose e31205 := branch (active s (22008%num)) e31206 e31202.
   pose a31205 := choose s (22008%num) a31206 a31202.
   have H31205 : option_map data e31205 = a31205 := route s (22008%num) (active s (22008%num)) e31206 e31202 a31206 a31202 Logic.eq_refl H31206 H31202.
   pose e31204 := branch (active s (22003%num)) e31205 e31202.
   pose a31204 := choose s (22003%num) a31205 a31202.
   have H31204 : option_map data e31204 = a31204 := route s (22003%num) (active s (22003%num)) e31205 e31202 a31205 a31202 Logic.eq_refl H31205 H31202.
   pose e31203 := branch (active s (21965%num)) e31204 e31202.
   pose a31203 := choose s (21965%num) a31204 a31202.
   have H31203 : option_map data e31203 = a31203 := route s (21965%num) (active s (21965%num)) e31204 e31202 a31204 a31202 Logic.eq_refl H31204 H31202.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e31196 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31203 e31202.
   pose a31196 := choose s (21887%num) a31203 a31202.
   have H31196 : option_map data e31196 = a31196 := route s (21887%num) _ e31203 e31202 a31203 a31202 G21887 H31203 H31202.
   have G19717 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) = active s (19717%num) by rewrite /active C19717.
   pose e31200 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320)))) (Some (op5 s)) e31196.
   pose a31200 := choose s (19717%num) (Some (Store.acc (31201%num) s)) a31196.
   have H31200 : option_map data e31200 = a31200 := route s (19717%num) _ (Some (op5 s)) e31196 (Some (Store.acc (31201%num) s)) a31196 G19717 H31201 H31196.
   pose e31199 := branch (active s (19676%num)) e31200 e31196.
   pose a31199 := choose s (19676%num) a31200 a31196.
   have H31199 : option_map data e31199 = a31199 := route s (19676%num) (active s (19676%num)) e31200 e31196 a31200 a31196 Logic.eq_refl H31200 H31196.
   pose e31198 := branch (active s (19670%num)) e31199 e31196.
   pose a31198 := choose s (19670%num) a31199 a31196.
   have H31198 : option_map data e31198 = a31198 := route s (19670%num) (active s (19670%num)) e31199 e31196 a31199 a31196 Logic.eq_refl H31199 H31196.
   pose e31197 := branch (active s (19631%num)) e31198 e31196.
   pose a31197 := choose s (19631%num) a31198 a31196.
   have H31197 : option_map data e31197 = a31197 := route s (19631%num) (active s (19631%num)) e31198 e31196 a31198 a31196 Logic.eq_refl H31198 H31196.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e31195 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31197 e31196.
   pose a31195 := choose s (19553%num) a31197 a31196.
   have H31195 : option_map data e31195 = a31195 := route s (19553%num) _ e31197 e31196 a31197 a31196 G19553 H31197 H31196.
   pose e31194 := branch (active s (11610%num)) e31195 None.
   pose a31194 := choose s (11610%num) a31195 None.
   have H31194 : option_map data e31194 = a31194 := route s (11610%num) (active s (11610%num)) e31195 None a31195 None Logic.eq_refl H31195 H21044.
   exact H31194.
Qed.
Definition pmpcfg0_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 928))))
 then Some (ex_request s) else None.
Definition pmpcfg0_reference (s:Store.t) : option request :=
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
 let e37318 := branch (active s (11610%num)) e37319 None in
 e37318.
Lemma pmpcfg0_projection s : operands s -> pmpcfg0_effects s ->
 option_map data (pmpcfg0_issue s) = issue s (79009%num) (79008%num) /\
 option_map data (pmpcfg0_reference s) = pmpcfg0_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M37325 [M37331 [M37336 [M37342 [M37348 [M37379 [M79008 [C20165 [C22497 [C24659 [C26864 [C29034 [C37317 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpcfg0_issue,choose,active. rewrite Gate M79008 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 928))))).
 - have H21313 : option_map data None = None by reflexivity.
   have H37325 : option_map data (Some (op5 s)) = Some (Store.acc (37325%num) s) by rewrite M37325 R5.
   have H37331 : option_map data (Some (op4 s)) = Some (Store.acc (37331%num) s) by rewrite M37331 R4.
   have H37336 : option_map data (Some (op3 s)) = Some (Store.acc (37336%num) s) by rewrite M37336 R3.
   have H37342 : option_map data (Some (op2 s)) = Some (Store.acc (37342%num) s) by rewrite M37342 R2.
   have H37348 : option_map data (Some (op1 s)) = Some (Store.acc (37348%num) s) by rewrite M37348 R1.
   have H37379 : option_map data (Some (op0 s)) = Some (Store.acc (37379%num) s) by rewrite M37379 R0.
   have G37317 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) = active s (37317%num) by rewrite /active C37317.
   pose e37351 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op0 s)) None.
   pose a37351 := choose s (37317%num) (Some (Store.acc (37379%num) s)) None.
   have H37351 : option_map data e37351 = a37351 := route s (37317%num) _ (Some (op0 s)) None (Some (Store.acc (37379%num) s)) None G37317 H37379 H21313.
   pose e37350 := branch (active s (30706%num)) e37351 None.
   pose a37350 := choose s (30706%num) a37351 None.
   have H37350 : option_map data e37350 = a37350 := route s (30706%num) (active s (30706%num)) e37351 None a37351 None Logic.eq_refl H37351 H21313.
   pose e37349 := branch (active s (30666%num)) e37350 None.
   pose a37349 := choose s (30666%num) a37350 None.
   have H37349 : option_map data e37349 = a37349 := route s (30666%num) (active s (30666%num)) e37350 None a37350 None Logic.eq_refl H37350 H21313.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e37343 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37349 None.
   pose a37343 := choose s (30588%num) a37349 None.
   have H37343 : option_map data e37343 = a37343 := route s (30588%num) _ e37349 None a37349 None G30588 H37349 H21313.
   have G29034 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) = active s (29034%num) by rewrite /active C29034.
   pose e37347 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op1 s)) e37343.
   pose a37347 := choose s (29034%num) (Some (Store.acc (37348%num) s)) a37343.
   have H37347 : option_map data e37347 = a37347 := route s (29034%num) _ (Some (op1 s)) e37343 (Some (Store.acc (37348%num) s)) a37343 G29034 H37348 H37343.
   pose e37346 := branch (active s (28545%num)) e37347 e37343.
   pose a37346 := choose s (28545%num) a37347 a37343.
   have H37346 : option_map data e37346 = a37346 := route s (28545%num) (active s (28545%num)) e37347 e37343 a37347 a37343 Logic.eq_refl H37347 H37343.
   pose e37345 := branch (active s (28538%num)) e37346 e37343.
   pose a37345 := choose s (28538%num) a37346 a37343.
   have H37345 : option_map data e37345 = a37345 := route s (28538%num) (active s (28538%num)) e37346 e37343 a37346 a37343 Logic.eq_refl H37346 H37343.
   pose e37344 := branch (active s (28500%num)) e37345 e37343.
   pose a37344 := choose s (28500%num) a37345 a37343.
   have H37344 : option_map data e37344 = a37344 := route s (28500%num) (active s (28500%num)) e37345 e37343 a37345 a37343 Logic.eq_refl H37345 H37343.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e37337 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37344 e37343.
   pose a37337 := choose s (28418%num) a37344 a37343.
   have H37337 : option_map data e37337 = a37337 := route s (28418%num) _ e37344 e37343 a37344 a37343 G28418 H37344 H37343.
   have G26864 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) = active s (26864%num) by rewrite /active C26864.
   pose e37341 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op2 s)) e37337.
   pose a37341 := choose s (26864%num) (Some (Store.acc (37342%num) s)) a37337.
   have H37341 : option_map data e37341 = a37341 := route s (26864%num) _ (Some (op2 s)) e37337 (Some (Store.acc (37342%num) s)) a37337 G26864 H37342 H37337.
   pose e37340 := branch (active s (26375%num)) e37341 e37337.
   pose a37340 := choose s (26375%num) a37341 a37337.
   have H37340 : option_map data e37340 = a37340 := route s (26375%num) (active s (26375%num)) e37341 e37337 a37341 a37337 Logic.eq_refl H37341 H37337.
   pose e37339 := branch (active s (26368%num)) e37340 e37337.
   pose a37339 := choose s (26368%num) a37340 a37337.
   have H37339 : option_map data e37339 = a37339 := route s (26368%num) (active s (26368%num)) e37340 e37337 a37340 a37337 Logic.eq_refl H37340 H37337.
   pose e37338 := branch (active s (26329%num)) e37339 e37337.
   pose a37338 := choose s (26329%num) a37339 a37337.
   have H37338 : option_map data e37338 = a37338 := route s (26329%num) (active s (26329%num)) e37339 e37337 a37339 a37337 Logic.eq_refl H37339 H37337.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e37332 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37338 e37337.
   pose a37332 := choose s (26247%num) a37338 a37337.
   have H37332 : option_map data e37332 = a37332 := route s (26247%num) _ e37338 e37337 a37338 a37337 G26247 H37338 H37337.
   have G24659 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) = active s (24659%num) by rewrite /active C24659.
   pose e37335 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op3 s)) e37332.
   pose a37335 := choose s (24659%num) (Some (Store.acc (37336%num) s)) a37332.
   have H37335 : option_map data e37335 = a37335 := route s (24659%num) _ (Some (op3 s)) e37332 (Some (Store.acc (37336%num) s)) a37332 G24659 H37336 H37332.
   pose e37334 := branch (active s (24168%num)) e37335 e37332.
   pose a37334 := choose s (24168%num) a37335 a37332.
   have H37334 : option_map data e37334 = a37334 := route s (24168%num) (active s (24168%num)) e37335 e37332 a37335 a37332 Logic.eq_refl H37335 H37332.
   pose e37333 := branch (active s (24129%num)) e37334 e37332.
   pose a37333 := choose s (24129%num) a37334 a37332.
   have H37333 : option_map data e37333 = a37333 := route s (24129%num) (active s (24129%num)) e37334 e37332 a37334 a37332 Logic.eq_refl H37334 H37332.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e37326 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37333 e37332.
   pose a37326 := choose s (24051%num) a37333 a37332.
   have H37326 : option_map data e37326 = a37326 := route s (24051%num) _ e37333 e37332 a37333 a37332 G24051 H37333 H37332.
   have G22497 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) = active s (22497%num) by rewrite /active C22497.
   pose e37330 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op4 s)) e37326.
   pose a37330 := choose s (22497%num) (Some (Store.acc (37331%num) s)) a37326.
   have H37330 : option_map data e37330 = a37330 := route s (22497%num) _ (Some (op4 s)) e37326 (Some (Store.acc (37331%num) s)) a37326 G22497 H37331 H37326.
   pose e37329 := branch (active s (22008%num)) e37330 e37326.
   pose a37329 := choose s (22008%num) a37330 a37326.
   have H37329 : option_map data e37329 = a37329 := route s (22008%num) (active s (22008%num)) e37330 e37326 a37330 a37326 Logic.eq_refl H37330 H37326.
   pose e37328 := branch (active s (22003%num)) e37329 e37326.
   pose a37328 := choose s (22003%num) a37329 a37326.
   have H37328 : option_map data e37328 = a37328 := route s (22003%num) (active s (22003%num)) e37329 e37326 a37329 a37326 Logic.eq_refl H37329 H37326.
   pose e37327 := branch (active s (21965%num)) e37328 e37326.
   pose a37327 := choose s (21965%num) a37328 a37326.
   have H37327 : option_map data e37327 = a37327 := route s (21965%num) (active s (21965%num)) e37328 e37326 a37328 a37326 Logic.eq_refl H37328 H37326.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e37320 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37327 e37326.
   pose a37320 := choose s (21887%num) a37327 a37326.
   have H37320 : option_map data e37320 = a37320 := route s (21887%num) _ e37327 e37326 a37327 a37326 G21887 H37327 H37326.
   have G20165 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) = active s (20165%num) by rewrite /active C20165.
   pose e37324 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928)))) (Some (op5 s)) e37320.
   pose a37324 := choose s (20165%num) (Some (Store.acc (37325%num) s)) a37320.
   have H37324 : option_map data e37324 = a37324 := route s (20165%num) _ (Some (op5 s)) e37320 (Some (Store.acc (37325%num) s)) a37320 G20165 H37325 H37320.
   pose e37323 := branch (active s (19676%num)) e37324 e37320.
   pose a37323 := choose s (19676%num) a37324 a37320.
   have H37323 : option_map data e37323 = a37323 := route s (19676%num) (active s (19676%num)) e37324 e37320 a37324 a37320 Logic.eq_refl H37324 H37320.
   pose e37322 := branch (active s (19670%num)) e37323 e37320.
   pose a37322 := choose s (19670%num) a37323 a37320.
   have H37322 : option_map data e37322 = a37322 := route s (19670%num) (active s (19670%num)) e37323 e37320 a37323 a37320 Logic.eq_refl H37323 H37320.
   pose e37321 := branch (active s (19631%num)) e37322 e37320.
   pose a37321 := choose s (19631%num) a37322 a37320.
   have H37321 : option_map data e37321 = a37321 := route s (19631%num) (active s (19631%num)) e37322 e37320 a37322 a37320 Logic.eq_refl H37322 H37320.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e37319 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37321 e37320.
   pose a37319 := choose s (19553%num) a37321 a37320.
   have H37319 : option_map data e37319 = a37319 := route s (19553%num) _ e37321 e37320 a37321 a37320 G19553 H37321 H37320.
   pose e37318 := branch (active s (11610%num)) e37319 None.
   pose a37318 := choose s (11610%num) a37319 None.
   have H37318 : option_map data e37318 = a37318 := route s (11610%num) (active s (11610%num)) e37319 None a37319 None Logic.eq_refl H37319 H21313.
   exact H37318.
Qed.
Definition pmpcfg1_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 929))))
 then Some (ex_request s) else None.
Definition pmpcfg1_reference (s:Store.t) : option request :=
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
 let e37247 := branch (active s (11610%num)) e37248 None in
 e37247.
Lemma pmpcfg1_projection s : operands s -> pmpcfg1_effects s ->
 option_map data (pmpcfg1_issue s) = issue s (79044%num) (79043%num) /\
 option_map data (pmpcfg1_reference s) = pmpcfg1_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M37254 [M37260 [M37265 [M37271 [M37277 [M37308 [M79043 [C20160 [C22492 [C24654 [C26859 [C29029 [C37246 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpcfg1_issue,choose,active. rewrite Gate M79043 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 929))))).
 - have H21310 : option_map data None = None by reflexivity.
   have H37254 : option_map data (Some (op5 s)) = Some (Store.acc (37254%num) s) by rewrite M37254 R5.
   have H37260 : option_map data (Some (op4 s)) = Some (Store.acc (37260%num) s) by rewrite M37260 R4.
   have H37265 : option_map data (Some (op3 s)) = Some (Store.acc (37265%num) s) by rewrite M37265 R3.
   have H37271 : option_map data (Some (op2 s)) = Some (Store.acc (37271%num) s) by rewrite M37271 R2.
   have H37277 : option_map data (Some (op1 s)) = Some (Store.acc (37277%num) s) by rewrite M37277 R1.
   have H37308 : option_map data (Some (op0 s)) = Some (Store.acc (37308%num) s) by rewrite M37308 R0.
   have G37246 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) = active s (37246%num) by rewrite /active C37246.
   pose e37280 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op0 s)) None.
   pose a37280 := choose s (37246%num) (Some (Store.acc (37308%num) s)) None.
   have H37280 : option_map data e37280 = a37280 := route s (37246%num) _ (Some (op0 s)) None (Some (Store.acc (37308%num) s)) None G37246 H37308 H21310.
   pose e37279 := branch (active s (30706%num)) e37280 None.
   pose a37279 := choose s (30706%num) a37280 None.
   have H37279 : option_map data e37279 = a37279 := route s (30706%num) (active s (30706%num)) e37280 None a37280 None Logic.eq_refl H37280 H21310.
   pose e37278 := branch (active s (30666%num)) e37279 None.
   pose a37278 := choose s (30666%num) a37279 None.
   have H37278 : option_map data e37278 = a37278 := route s (30666%num) (active s (30666%num)) e37279 None a37279 None Logic.eq_refl H37279 H21310.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e37272 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37278 None.
   pose a37272 := choose s (30588%num) a37278 None.
   have H37272 : option_map data e37272 = a37272 := route s (30588%num) _ e37278 None a37278 None G30588 H37278 H21310.
   have G29029 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) = active s (29029%num) by rewrite /active C29029.
   pose e37276 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op1 s)) e37272.
   pose a37276 := choose s (29029%num) (Some (Store.acc (37277%num) s)) a37272.
   have H37276 : option_map data e37276 = a37276 := route s (29029%num) _ (Some (op1 s)) e37272 (Some (Store.acc (37277%num) s)) a37272 G29029 H37277 H37272.
   pose e37275 := branch (active s (28545%num)) e37276 e37272.
   pose a37275 := choose s (28545%num) a37276 a37272.
   have H37275 : option_map data e37275 = a37275 := route s (28545%num) (active s (28545%num)) e37276 e37272 a37276 a37272 Logic.eq_refl H37276 H37272.
   pose e37274 := branch (active s (28538%num)) e37275 e37272.
   pose a37274 := choose s (28538%num) a37275 a37272.
   have H37274 : option_map data e37274 = a37274 := route s (28538%num) (active s (28538%num)) e37275 e37272 a37275 a37272 Logic.eq_refl H37275 H37272.
   pose e37273 := branch (active s (28500%num)) e37274 e37272.
   pose a37273 := choose s (28500%num) a37274 a37272.
   have H37273 : option_map data e37273 = a37273 := route s (28500%num) (active s (28500%num)) e37274 e37272 a37274 a37272 Logic.eq_refl H37274 H37272.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e37266 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37273 e37272.
   pose a37266 := choose s (28418%num) a37273 a37272.
   have H37266 : option_map data e37266 = a37266 := route s (28418%num) _ e37273 e37272 a37273 a37272 G28418 H37273 H37272.
   have G26859 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) = active s (26859%num) by rewrite /active C26859.
   pose e37270 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op2 s)) e37266.
   pose a37270 := choose s (26859%num) (Some (Store.acc (37271%num) s)) a37266.
   have H37270 : option_map data e37270 = a37270 := route s (26859%num) _ (Some (op2 s)) e37266 (Some (Store.acc (37271%num) s)) a37266 G26859 H37271 H37266.
   pose e37269 := branch (active s (26375%num)) e37270 e37266.
   pose a37269 := choose s (26375%num) a37270 a37266.
   have H37269 : option_map data e37269 = a37269 := route s (26375%num) (active s (26375%num)) e37270 e37266 a37270 a37266 Logic.eq_refl H37270 H37266.
   pose e37268 := branch (active s (26368%num)) e37269 e37266.
   pose a37268 := choose s (26368%num) a37269 a37266.
   have H37268 : option_map data e37268 = a37268 := route s (26368%num) (active s (26368%num)) e37269 e37266 a37269 a37266 Logic.eq_refl H37269 H37266.
   pose e37267 := branch (active s (26329%num)) e37268 e37266.
   pose a37267 := choose s (26329%num) a37268 a37266.
   have H37267 : option_map data e37267 = a37267 := route s (26329%num) (active s (26329%num)) e37268 e37266 a37268 a37266 Logic.eq_refl H37268 H37266.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e37261 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37267 e37266.
   pose a37261 := choose s (26247%num) a37267 a37266.
   have H37261 : option_map data e37261 = a37261 := route s (26247%num) _ e37267 e37266 a37267 a37266 G26247 H37267 H37266.
   have G24654 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) = active s (24654%num) by rewrite /active C24654.
   pose e37264 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op3 s)) e37261.
   pose a37264 := choose s (24654%num) (Some (Store.acc (37265%num) s)) a37261.
   have H37264 : option_map data e37264 = a37264 := route s (24654%num) _ (Some (op3 s)) e37261 (Some (Store.acc (37265%num) s)) a37261 G24654 H37265 H37261.
   pose e37263 := branch (active s (24168%num)) e37264 e37261.
   pose a37263 := choose s (24168%num) a37264 a37261.
   have H37263 : option_map data e37263 = a37263 := route s (24168%num) (active s (24168%num)) e37264 e37261 a37264 a37261 Logic.eq_refl H37264 H37261.
   pose e37262 := branch (active s (24129%num)) e37263 e37261.
   pose a37262 := choose s (24129%num) a37263 a37261.
   have H37262 : option_map data e37262 = a37262 := route s (24129%num) (active s (24129%num)) e37263 e37261 a37263 a37261 Logic.eq_refl H37263 H37261.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e37255 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37262 e37261.
   pose a37255 := choose s (24051%num) a37262 a37261.
   have H37255 : option_map data e37255 = a37255 := route s (24051%num) _ e37262 e37261 a37262 a37261 G24051 H37262 H37261.
   have G22492 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) = active s (22492%num) by rewrite /active C22492.
   pose e37259 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op4 s)) e37255.
   pose a37259 := choose s (22492%num) (Some (Store.acc (37260%num) s)) a37255.
   have H37259 : option_map data e37259 = a37259 := route s (22492%num) _ (Some (op4 s)) e37255 (Some (Store.acc (37260%num) s)) a37255 G22492 H37260 H37255.
   pose e37258 := branch (active s (22008%num)) e37259 e37255.
   pose a37258 := choose s (22008%num) a37259 a37255.
   have H37258 : option_map data e37258 = a37258 := route s (22008%num) (active s (22008%num)) e37259 e37255 a37259 a37255 Logic.eq_refl H37259 H37255.
   pose e37257 := branch (active s (22003%num)) e37258 e37255.
   pose a37257 := choose s (22003%num) a37258 a37255.
   have H37257 : option_map data e37257 = a37257 := route s (22003%num) (active s (22003%num)) e37258 e37255 a37258 a37255 Logic.eq_refl H37258 H37255.
   pose e37256 := branch (active s (21965%num)) e37257 e37255.
   pose a37256 := choose s (21965%num) a37257 a37255.
   have H37256 : option_map data e37256 = a37256 := route s (21965%num) (active s (21965%num)) e37257 e37255 a37257 a37255 Logic.eq_refl H37257 H37255.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e37249 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37256 e37255.
   pose a37249 := choose s (21887%num) a37256 a37255.
   have H37249 : option_map data e37249 = a37249 := route s (21887%num) _ e37256 e37255 a37256 a37255 G21887 H37256 H37255.
   have G20160 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) = active s (20160%num) by rewrite /active C20160.
   pose e37253 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929)))) (Some (op5 s)) e37249.
   pose a37253 := choose s (20160%num) (Some (Store.acc (37254%num) s)) a37249.
   have H37253 : option_map data e37253 = a37253 := route s (20160%num) _ (Some (op5 s)) e37249 (Some (Store.acc (37254%num) s)) a37249 G20160 H37254 H37249.
   pose e37252 := branch (active s (19676%num)) e37253 e37249.
   pose a37252 := choose s (19676%num) a37253 a37249.
   have H37252 : option_map data e37252 = a37252 := route s (19676%num) (active s (19676%num)) e37253 e37249 a37253 a37249 Logic.eq_refl H37253 H37249.
   pose e37251 := branch (active s (19670%num)) e37252 e37249.
   pose a37251 := choose s (19670%num) a37252 a37249.
   have H37251 : option_map data e37251 = a37251 := route s (19670%num) (active s (19670%num)) e37252 e37249 a37252 a37249 Logic.eq_refl H37252 H37249.
   pose e37250 := branch (active s (19631%num)) e37251 e37249.
   pose a37250 := choose s (19631%num) a37251 a37249.
   have H37250 : option_map data e37250 = a37250 := route s (19631%num) (active s (19631%num)) e37251 e37249 a37251 a37249 Logic.eq_refl H37251 H37249.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e37248 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37250 e37249.
   pose a37248 := choose s (19553%num) a37250 a37249.
   have H37248 : option_map data e37248 = a37248 := route s (19553%num) _ e37250 e37249 a37250 a37249 G19553 H37250 H37249.
   pose e37247 := branch (active s (11610%num)) e37248 None.
   pose a37247 := choose s (11610%num) a37248 None.
   have H37247 : option_map data e37247 = a37247 := route s (11610%num) (active s (11610%num)) e37248 None a37248 None Logic.eq_refl H37248 H21310.
   exact H37247.
Qed.
End CSRPortIntent.
