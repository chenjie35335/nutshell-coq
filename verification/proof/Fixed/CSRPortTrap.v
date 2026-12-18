From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources.
Module CSRPortTrapIntent.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortTrapMasks CSRPortTrapLogic.CSRPortTrapLogic GroupWrites.
(* Match control flow and source operands before the write-data ALU.
   The reference decode tests the instruction's opcode and funct3.
   Valid, legality, CSR presence and write suppression are control inputs. *)
Inductive command := Software (req:request) | Trap (source:bits).
Definition result_of cmd := match cmd with Software req => data req | Trap source => source end.
Definition branch (condition:bool) (l r:option command) := if condition then l else r.
Lemma route s c condition l r x y :
 condition = active s c -> option_map result_of l = x -> option_map result_of r = y ->
 option_map result_of (branch condition l r) = choose s c x y.
Proof. move=> -> <- <-. unfold branch,choose. by case: (active s c). Qed.


Definition sepc_issue (s:Store.t) :=
 if reset s then None else
 (choose s (77895%num) (choose s (77999%num) (Some (Trap (run_binop Bcat 25 39 (Store.acc (78026%num) s) (Store.acc (76034%num) s)))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 321))))) then Some (Software (ex_request s)) else None)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 321))))) then Some (Software (ex_request s)) else None)).
Definition sepc_reference (s:Store.t) : option command :=
 let e45395 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op0 s))) None in
 let e45394 := branch (active s (30706%num)) e45395 None in
 let e45393 := branch (active s (30666%num)) e45394 None in
 let e45387 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45393 None in
 let e45391 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op1 s))) e45387 in
 let e45390 := branch (active s (28545%num)) e45391 e45387 in
 let e45389 := branch (active s (28538%num)) e45390 e45387 in
 let e45388 := branch (active s (28500%num)) e45389 e45387 in
 let e45381 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45388 e45387 in
 let e45385 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op2 s))) e45381 in
 let e45384 := branch (active s (26375%num)) e45385 e45381 in
 let e45383 := branch (active s (26368%num)) e45384 e45381 in
 let e45382 := branch (active s (26329%num)) e45383 e45381 in
 let e45376 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45382 e45381 in
 let e45379 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op3 s))) e45376 in
 let e45378 := branch (active s (24168%num)) e45379 e45376 in
 let e45377 := branch (active s (24129%num)) e45378 e45376 in
 let e45370 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45377 e45376 in
 let e45374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op4 s))) e45370 in
 let e45373 := branch (active s (22008%num)) e45374 e45370 in
 let e45372 := branch (active s (22003%num)) e45373 e45370 in
 let e45371 := branch (active s (21965%num)) e45372 e45370 in
 let e45364 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45371 e45370 in
 let e45368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op5 s))) e45364 in
 let e45367 := branch (active s (19676%num)) e45368 e45364 in
 let e45366 := branch (active s (19670%num)) e45367 e45364 in
 let e45365 := branch (active s (19631%num)) e45366 e45364 in
 let e45360 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45365 e45364 in
 let e45363 := branch (active s (19455%num)) (Some (Trap (Store.acc (19147%num) s))) e45360 in
 let e45362 := branch (active s (19449%num)) (Some (Trap (Store.acc (19147%num) s))) e45363 in
 let e45361 := branch (active s (19320%num)) e45362 e45360 in
 let e45359 := branch (active s (19315%num)) e45361 e45360 in
 let e45358 := branch (active s (11610%num)) e45359 None in
 e45358.
Lemma sepc_projection s : operands s -> sepc_effects s ->
 option_map result_of (sepc_issue s) = issue s (79194%num) (79193%num) /\
 option_map result_of (sepc_reference s) = sepc_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M45369 [M45375 [M45380 [M45386 [M45392 [M45396 [M79181 [C19712 [C22044 [C24206 [C26411 [C28581 [C31188 [Gate X78009]]]]]]]]]]]]]].
 split.
 - unfold issue,sepc_issue. case: (reset s); first reflexivity.
   change (option_map result_of (choose s (77895%num) (choose s (77999%num) (Some (Trap (run_binop Bcat 25 39 (Store.acc (78026%num) s) (Store.acc (76034%num) s)))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 321))))) then Some (Software (ex_request s)) else None)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 321))))) then Some (Software (ex_request s)) else None)) = (choose s (77895%num) (choose s (77999%num) (Some (Store.acc (78021%num) s)) (choose s (79194%num) (Some (Store.acc (79193%num) s)) None)) (choose s (79194%num) (Some (Store.acc (79193%num) s)) None))).
   unfold choose,active. rewrite Gate M79181 DUT.
   rewrite X78009.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 321))))); reflexivity.
 - have H21041 : option_map result_of None = None by reflexivity.
   have H19147 : option_map result_of (Some (Trap (Store.acc (19147%num) s))) = (Some (Store.acc (19147%num) s)) by reflexivity.
   have H45369 : option_map result_of (Some (Software (op5 s))) = Some (Store.acc (45369%num) s) by rewrite M45369 R5.
   have H45375 : option_map result_of (Some (Software (op4 s))) = Some (Store.acc (45375%num) s) by rewrite M45375 R4.
   have H45380 : option_map result_of (Some (Software (op3 s))) = Some (Store.acc (45380%num) s) by rewrite M45380 R3.
   have H45386 : option_map result_of (Some (Software (op2 s))) = Some (Store.acc (45386%num) s) by rewrite M45386 R2.
   have H45392 : option_map result_of (Some (Software (op1 s))) = Some (Store.acc (45392%num) s) by rewrite M45392 R1.
   have H45396 : option_map result_of (Some (Software (op0 s))) = Some (Store.acc (45396%num) s) by rewrite M45396 R0.
   have G31188 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) = active s (31188%num) by rewrite /active C31188.
   pose e45395 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op0 s))) None.
   pose a45395 := choose s (31188%num) (Some (Store.acc (45396%num) s)) None.
   have H45395 : option_map result_of e45395 = a45395 := route s (31188%num) _ (Some (Software (op0 s))) None (Some (Store.acc (45396%num) s)) None G31188 H45396 H21041.
   pose e45394 := branch (active s (30706%num)) e45395 None.
   pose a45394 := choose s (30706%num) a45395 None.
   have H45394 : option_map result_of e45394 = a45394 := route s (30706%num) (active s (30706%num)) e45395 None a45395 None Logic.eq_refl H45395 H21041.
   pose e45393 := branch (active s (30666%num)) e45394 None.
   pose a45393 := choose s (30666%num) a45394 None.
   have H45393 : option_map result_of e45393 = a45393 := route s (30666%num) (active s (30666%num)) e45394 None a45394 None Logic.eq_refl H45394 H21041.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e45387 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45393 None.
   pose a45387 := choose s (30588%num) a45393 None.
   have H45387 : option_map result_of e45387 = a45387 := route s (30588%num) _ e45393 None a45393 None G30588 H45393 H21041.
   have G28581 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) = active s (28581%num) by rewrite /active C28581.
   pose e45391 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op1 s))) e45387.
   pose a45391 := choose s (28581%num) (Some (Store.acc (45392%num) s)) a45387.
   have H45391 : option_map result_of e45391 = a45391 := route s (28581%num) _ (Some (Software (op1 s))) e45387 (Some (Store.acc (45392%num) s)) a45387 G28581 H45392 H45387.
   pose e45390 := branch (active s (28545%num)) e45391 e45387.
   pose a45390 := choose s (28545%num) a45391 a45387.
   have H45390 : option_map result_of e45390 = a45390 := route s (28545%num) (active s (28545%num)) e45391 e45387 a45391 a45387 Logic.eq_refl H45391 H45387.
   pose e45389 := branch (active s (28538%num)) e45390 e45387.
   pose a45389 := choose s (28538%num) a45390 a45387.
   have H45389 : option_map result_of e45389 = a45389 := route s (28538%num) (active s (28538%num)) e45390 e45387 a45390 a45387 Logic.eq_refl H45390 H45387.
   pose e45388 := branch (active s (28500%num)) e45389 e45387.
   pose a45388 := choose s (28500%num) a45389 a45387.
   have H45388 : option_map result_of e45388 = a45388 := route s (28500%num) (active s (28500%num)) e45389 e45387 a45389 a45387 Logic.eq_refl H45389 H45387.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e45381 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45388 e45387.
   pose a45381 := choose s (28418%num) a45388 a45387.
   have H45381 : option_map result_of e45381 = a45381 := route s (28418%num) _ e45388 e45387 a45388 a45387 G28418 H45388 H45387.
   have G26411 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) = active s (26411%num) by rewrite /active C26411.
   pose e45385 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op2 s))) e45381.
   pose a45385 := choose s (26411%num) (Some (Store.acc (45386%num) s)) a45381.
   have H45385 : option_map result_of e45385 = a45385 := route s (26411%num) _ (Some (Software (op2 s))) e45381 (Some (Store.acc (45386%num) s)) a45381 G26411 H45386 H45381.
   pose e45384 := branch (active s (26375%num)) e45385 e45381.
   pose a45384 := choose s (26375%num) a45385 a45381.
   have H45384 : option_map result_of e45384 = a45384 := route s (26375%num) (active s (26375%num)) e45385 e45381 a45385 a45381 Logic.eq_refl H45385 H45381.
   pose e45383 := branch (active s (26368%num)) e45384 e45381.
   pose a45383 := choose s (26368%num) a45384 a45381.
   have H45383 : option_map result_of e45383 = a45383 := route s (26368%num) (active s (26368%num)) e45384 e45381 a45384 a45381 Logic.eq_refl H45384 H45381.
   pose e45382 := branch (active s (26329%num)) e45383 e45381.
   pose a45382 := choose s (26329%num) a45383 a45381.
   have H45382 : option_map result_of e45382 = a45382 := route s (26329%num) (active s (26329%num)) e45383 e45381 a45383 a45381 Logic.eq_refl H45383 H45381.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e45376 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45382 e45381.
   pose a45376 := choose s (26247%num) a45382 a45381.
   have H45376 : option_map result_of e45376 = a45376 := route s (26247%num) _ e45382 e45381 a45382 a45381 G26247 H45382 H45381.
   have G24206 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) = active s (24206%num) by rewrite /active C24206.
   pose e45379 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op3 s))) e45376.
   pose a45379 := choose s (24206%num) (Some (Store.acc (45380%num) s)) a45376.
   have H45379 : option_map result_of e45379 = a45379 := route s (24206%num) _ (Some (Software (op3 s))) e45376 (Some (Store.acc (45380%num) s)) a45376 G24206 H45380 H45376.
   pose e45378 := branch (active s (24168%num)) e45379 e45376.
   pose a45378 := choose s (24168%num) a45379 a45376.
   have H45378 : option_map result_of e45378 = a45378 := route s (24168%num) (active s (24168%num)) e45379 e45376 a45379 a45376 Logic.eq_refl H45379 H45376.
   pose e45377 := branch (active s (24129%num)) e45378 e45376.
   pose a45377 := choose s (24129%num) a45378 a45376.
   have H45377 : option_map result_of e45377 = a45377 := route s (24129%num) (active s (24129%num)) e45378 e45376 a45378 a45376 Logic.eq_refl H45378 H45376.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e45370 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45377 e45376.
   pose a45370 := choose s (24051%num) a45377 a45376.
   have H45370 : option_map result_of e45370 = a45370 := route s (24051%num) _ e45377 e45376 a45377 a45376 G24051 H45377 H45376.
   have G22044 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) = active s (22044%num) by rewrite /active C22044.
   pose e45374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op4 s))) e45370.
   pose a45374 := choose s (22044%num) (Some (Store.acc (45375%num) s)) a45370.
   have H45374 : option_map result_of e45374 = a45374 := route s (22044%num) _ (Some (Software (op4 s))) e45370 (Some (Store.acc (45375%num) s)) a45370 G22044 H45375 H45370.
   pose e45373 := branch (active s (22008%num)) e45374 e45370.
   pose a45373 := choose s (22008%num) a45374 a45370.
   have H45373 : option_map result_of e45373 = a45373 := route s (22008%num) (active s (22008%num)) e45374 e45370 a45374 a45370 Logic.eq_refl H45374 H45370.
   pose e45372 := branch (active s (22003%num)) e45373 e45370.
   pose a45372 := choose s (22003%num) a45373 a45370.
   have H45372 : option_map result_of e45372 = a45372 := route s (22003%num) (active s (22003%num)) e45373 e45370 a45373 a45370 Logic.eq_refl H45373 H45370.
   pose e45371 := branch (active s (21965%num)) e45372 e45370.
   pose a45371 := choose s (21965%num) a45372 a45370.
   have H45371 : option_map result_of e45371 = a45371 := route s (21965%num) (active s (21965%num)) e45372 e45370 a45372 a45370 Logic.eq_refl H45372 H45370.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e45364 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45371 e45370.
   pose a45364 := choose s (21887%num) a45371 a45370.
   have H45364 : option_map result_of e45364 = a45364 := route s (21887%num) _ e45371 e45370 a45371 a45370 G21887 H45371 H45370.
   have G19712 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) = active s (19712%num) by rewrite /active C19712.
   pose e45368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op5 s))) e45364.
   pose a45368 := choose s (19712%num) (Some (Store.acc (45369%num) s)) a45364.
   have H45368 : option_map result_of e45368 = a45368 := route s (19712%num) _ (Some (Software (op5 s))) e45364 (Some (Store.acc (45369%num) s)) a45364 G19712 H45369 H45364.
   pose e45367 := branch (active s (19676%num)) e45368 e45364.
   pose a45367 := choose s (19676%num) a45368 a45364.
   have H45367 : option_map result_of e45367 = a45367 := route s (19676%num) (active s (19676%num)) e45368 e45364 a45368 a45364 Logic.eq_refl H45368 H45364.
   pose e45366 := branch (active s (19670%num)) e45367 e45364.
   pose a45366 := choose s (19670%num) a45367 a45364.
   have H45366 : option_map result_of e45366 = a45366 := route s (19670%num) (active s (19670%num)) e45367 e45364 a45367 a45364 Logic.eq_refl H45367 H45364.
   pose e45365 := branch (active s (19631%num)) e45366 e45364.
   pose a45365 := choose s (19631%num) a45366 a45364.
   have H45365 : option_map result_of e45365 = a45365 := route s (19631%num) (active s (19631%num)) e45366 e45364 a45366 a45364 Logic.eq_refl H45366 H45364.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e45360 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45365 e45364.
   pose a45360 := choose s (19553%num) a45365 a45364.
   have H45360 : option_map result_of e45360 = a45360 := route s (19553%num) _ e45365 e45364 a45365 a45364 G19553 H45365 H45364.
   pose e45363 := branch (active s (19455%num)) (Some (Trap (Store.acc (19147%num) s))) e45360.
   pose a45363 := choose s (19455%num) (Some (Store.acc (19147%num) s)) a45360.
   have H45363 : option_map result_of e45363 = a45363 := route s (19455%num) (active s (19455%num)) (Some (Trap (Store.acc (19147%num) s))) e45360 (Some (Store.acc (19147%num) s)) a45360 Logic.eq_refl H19147 H45360.
   pose e45362 := branch (active s (19449%num)) (Some (Trap (Store.acc (19147%num) s))) e45363.
   pose a45362 := choose s (19449%num) (Some (Store.acc (19147%num) s)) a45363.
   have H45362 : option_map result_of e45362 = a45362 := route s (19449%num) (active s (19449%num)) (Some (Trap (Store.acc (19147%num) s))) e45363 (Some (Store.acc (19147%num) s)) a45363 Logic.eq_refl H19147 H45363.
   pose e45361 := branch (active s (19320%num)) e45362 e45360.
   pose a45361 := choose s (19320%num) a45362 a45360.
   have H45361 : option_map result_of e45361 = a45361 := route s (19320%num) (active s (19320%num)) e45362 e45360 a45362 a45360 Logic.eq_refl H45362 H45360.
   pose e45359 := branch (active s (19315%num)) e45361 e45360.
   pose a45359 := choose s (19315%num) a45361 a45360.
   have H45359 : option_map result_of e45359 = a45359 := route s (19315%num) (active s (19315%num)) e45361 e45360 a45361 a45360 Logic.eq_refl H45361 H45360.
   pose e45358 := branch (active s (11610%num)) e45359 None.
   pose a45358 := choose s (11610%num) a45359 None.
   have H45358 : option_map result_of e45358 = a45358 := route s (11610%num) (active s (11610%num)) e45359 None a45359 None Logic.eq_refl H45359 H21041.
   exact H45358.
Qed.
Definition scause_issue (s:Store.t) :=
 if reset s then None else
 (choose s (77895%num) (choose s (77999%num) (Some (Trap (run_binop Bor 64 4 (Store.acc (78463%num) s) (Store.acc (78462%num) s)))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 322))))) then Some (Software (ex_request s)) else None)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 322))))) then Some (Software (ex_request s)) else None)).
Definition scause_reference (s:Store.t) : option command :=
 let e31149 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op0 s))) None in
 let e31148 := branch (active s (30706%num)) e31149 None in
 let e31147 := branch (active s (30666%num)) e31148 None in
 let e31141 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31147 None in
 let e31145 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op1 s))) e31141 in
 let e31144 := branch (active s (28545%num)) e31145 e31141 in
 let e31143 := branch (active s (28538%num)) e31144 e31141 in
 let e31142 := branch (active s (28500%num)) e31143 e31141 in
 let e31135 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31142 e31141 in
 let e31139 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op2 s))) e31135 in
 let e31138 := branch (active s (26375%num)) e31139 e31135 in
 let e31137 := branch (active s (26368%num)) e31138 e31135 in
 let e31136 := branch (active s (26329%num)) e31137 e31135 in
 let e31130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31136 e31135 in
 let e31133 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op3 s))) e31130 in
 let e31132 := branch (active s (24168%num)) e31133 e31130 in
 let e31131 := branch (active s (24129%num)) e31132 e31130 in
 let e31124 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31131 e31130 in
 let e31128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op4 s))) e31124 in
 let e31127 := branch (active s (22008%num)) e31128 e31124 in
 let e31126 := branch (active s (22003%num)) e31127 e31124 in
 let e31125 := branch (active s (21965%num)) e31126 e31124 in
 let e31118 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31125 e31124 in
 let e31122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op5 s))) e31118 in
 let e31121 := branch (active s (19676%num)) e31122 e31118 in
 let e31120 := branch (active s (19670%num)) e31121 e31118 in
 let e31119 := branch (active s (19631%num)) e31120 e31118 in
 let e31112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31119 e31118 in
 let e31115 := branch (active s (19455%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e31112 in
 let e31114 := branch (active s (19449%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e31115 in
 let e31113 := branch (active s (19320%num)) e31114 e31112 in
 let e31111 := branch (active s (19315%num)) e31113 e31112 in
 let e31110 := branch (active s (11610%num)) e31111 None in
 e31110.
Lemma scause_projection s : operands s -> scause_effects s ->
 option_map result_of (scause_issue s) = issue s (79013%num) (79012%num) /\
 option_map result_of (scause_reference s) = scause_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M31123 [M31129 [M31134 [M31140 [M31146 [M31179 [M79000 [C19707 [C22039 [C24201 [C26406 [C28576 [C31109 [Gate [X77998 [X31116 X31117]]]]]]]]]]]]]]]].
 split.
 - unfold issue,scause_issue. case: (reset s); first reflexivity.
   change (option_map result_of (choose s (77895%num) (choose s (77999%num) (Some (Trap (run_binop Bor 64 4 (Store.acc (78463%num) s) (Store.acc (78462%num) s)))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 322))))) then Some (Software (ex_request s)) else None)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 322))))) then Some (Software (ex_request s)) else None)) = (choose s (77895%num) (choose s (77999%num) (Some (Store.acc (78010%num) s)) (choose s (79013%num) (Some (Store.acc (79012%num) s)) None)) (choose s (79013%num) (Some (Store.acc (79012%num) s)) None))).
   unfold choose,active. rewrite Gate M79000 DUT.
   rewrite X77998.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 322))))); reflexivity.
 - have H21038 : option_map result_of None = None by reflexivity.
   have H31116 : option_map result_of (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) = (Some (zext 32 (Store.acc (31116%num) s))) by rewrite X31116.
   have H31117 : option_map result_of (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) = (Some (Store.acc (31117%num) s)) by rewrite X31117.
   have H31123 : option_map result_of (Some (Software (op5 s))) = Some (Store.acc (31123%num) s) by rewrite M31123 R5.
   have H31129 : option_map result_of (Some (Software (op4 s))) = Some (Store.acc (31129%num) s) by rewrite M31129 R4.
   have H31134 : option_map result_of (Some (Software (op3 s))) = Some (Store.acc (31134%num) s) by rewrite M31134 R3.
   have H31140 : option_map result_of (Some (Software (op2 s))) = Some (Store.acc (31140%num) s) by rewrite M31140 R2.
   have H31146 : option_map result_of (Some (Software (op1 s))) = Some (Store.acc (31146%num) s) by rewrite M31146 R1.
   have H31179 : option_map result_of (Some (Software (op0 s))) = Some (Store.acc (31179%num) s) by rewrite M31179 R0.
   have G31109 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) = active s (31109%num) by rewrite /active C31109.
   pose e31149 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op0 s))) None.
   pose a31149 := choose s (31109%num) (Some (Store.acc (31179%num) s)) None.
   have H31149 : option_map result_of e31149 = a31149 := route s (31109%num) _ (Some (Software (op0 s))) None (Some (Store.acc (31179%num) s)) None G31109 H31179 H21038.
   pose e31148 := branch (active s (30706%num)) e31149 None.
   pose a31148 := choose s (30706%num) a31149 None.
   have H31148 : option_map result_of e31148 = a31148 := route s (30706%num) (active s (30706%num)) e31149 None a31149 None Logic.eq_refl H31149 H21038.
   pose e31147 := branch (active s (30666%num)) e31148 None.
   pose a31147 := choose s (30666%num) a31148 None.
   have H31147 : option_map result_of e31147 = a31147 := route s (30666%num) (active s (30666%num)) e31148 None a31148 None Logic.eq_refl H31148 H21038.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e31141 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31147 None.
   pose a31141 := choose s (30588%num) a31147 None.
   have H31141 : option_map result_of e31141 = a31141 := route s (30588%num) _ e31147 None a31147 None G30588 H31147 H21038.
   have G28576 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) = active s (28576%num) by rewrite /active C28576.
   pose e31145 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op1 s))) e31141.
   pose a31145 := choose s (28576%num) (Some (Store.acc (31146%num) s)) a31141.
   have H31145 : option_map result_of e31145 = a31145 := route s (28576%num) _ (Some (Software (op1 s))) e31141 (Some (Store.acc (31146%num) s)) a31141 G28576 H31146 H31141.
   pose e31144 := branch (active s (28545%num)) e31145 e31141.
   pose a31144 := choose s (28545%num) a31145 a31141.
   have H31144 : option_map result_of e31144 = a31144 := route s (28545%num) (active s (28545%num)) e31145 e31141 a31145 a31141 Logic.eq_refl H31145 H31141.
   pose e31143 := branch (active s (28538%num)) e31144 e31141.
   pose a31143 := choose s (28538%num) a31144 a31141.
   have H31143 : option_map result_of e31143 = a31143 := route s (28538%num) (active s (28538%num)) e31144 e31141 a31144 a31141 Logic.eq_refl H31144 H31141.
   pose e31142 := branch (active s (28500%num)) e31143 e31141.
   pose a31142 := choose s (28500%num) a31143 a31141.
   have H31142 : option_map result_of e31142 = a31142 := route s (28500%num) (active s (28500%num)) e31143 e31141 a31143 a31141 Logic.eq_refl H31143 H31141.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e31135 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31142 e31141.
   pose a31135 := choose s (28418%num) a31142 a31141.
   have H31135 : option_map result_of e31135 = a31135 := route s (28418%num) _ e31142 e31141 a31142 a31141 G28418 H31142 H31141.
   have G26406 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) = active s (26406%num) by rewrite /active C26406.
   pose e31139 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op2 s))) e31135.
   pose a31139 := choose s (26406%num) (Some (Store.acc (31140%num) s)) a31135.
   have H31139 : option_map result_of e31139 = a31139 := route s (26406%num) _ (Some (Software (op2 s))) e31135 (Some (Store.acc (31140%num) s)) a31135 G26406 H31140 H31135.
   pose e31138 := branch (active s (26375%num)) e31139 e31135.
   pose a31138 := choose s (26375%num) a31139 a31135.
   have H31138 : option_map result_of e31138 = a31138 := route s (26375%num) (active s (26375%num)) e31139 e31135 a31139 a31135 Logic.eq_refl H31139 H31135.
   pose e31137 := branch (active s (26368%num)) e31138 e31135.
   pose a31137 := choose s (26368%num) a31138 a31135.
   have H31137 : option_map result_of e31137 = a31137 := route s (26368%num) (active s (26368%num)) e31138 e31135 a31138 a31135 Logic.eq_refl H31138 H31135.
   pose e31136 := branch (active s (26329%num)) e31137 e31135.
   pose a31136 := choose s (26329%num) a31137 a31135.
   have H31136 : option_map result_of e31136 = a31136 := route s (26329%num) (active s (26329%num)) e31137 e31135 a31137 a31135 Logic.eq_refl H31137 H31135.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e31130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31136 e31135.
   pose a31130 := choose s (26247%num) a31136 a31135.
   have H31130 : option_map result_of e31130 = a31130 := route s (26247%num) _ e31136 e31135 a31136 a31135 G26247 H31136 H31135.
   have G24201 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) = active s (24201%num) by rewrite /active C24201.
   pose e31133 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op3 s))) e31130.
   pose a31133 := choose s (24201%num) (Some (Store.acc (31134%num) s)) a31130.
   have H31133 : option_map result_of e31133 = a31133 := route s (24201%num) _ (Some (Software (op3 s))) e31130 (Some (Store.acc (31134%num) s)) a31130 G24201 H31134 H31130.
   pose e31132 := branch (active s (24168%num)) e31133 e31130.
   pose a31132 := choose s (24168%num) a31133 a31130.
   have H31132 : option_map result_of e31132 = a31132 := route s (24168%num) (active s (24168%num)) e31133 e31130 a31133 a31130 Logic.eq_refl H31133 H31130.
   pose e31131 := branch (active s (24129%num)) e31132 e31130.
   pose a31131 := choose s (24129%num) a31132 a31130.
   have H31131 : option_map result_of e31131 = a31131 := route s (24129%num) (active s (24129%num)) e31132 e31130 a31132 a31130 Logic.eq_refl H31132 H31130.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e31124 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31131 e31130.
   pose a31124 := choose s (24051%num) a31131 a31130.
   have H31124 : option_map result_of e31124 = a31124 := route s (24051%num) _ e31131 e31130 a31131 a31130 G24051 H31131 H31130.
   have G22039 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) = active s (22039%num) by rewrite /active C22039.
   pose e31128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op4 s))) e31124.
   pose a31128 := choose s (22039%num) (Some (Store.acc (31129%num) s)) a31124.
   have H31128 : option_map result_of e31128 = a31128 := route s (22039%num) _ (Some (Software (op4 s))) e31124 (Some (Store.acc (31129%num) s)) a31124 G22039 H31129 H31124.
   pose e31127 := branch (active s (22008%num)) e31128 e31124.
   pose a31127 := choose s (22008%num) a31128 a31124.
   have H31127 : option_map result_of e31127 = a31127 := route s (22008%num) (active s (22008%num)) e31128 e31124 a31128 a31124 Logic.eq_refl H31128 H31124.
   pose e31126 := branch (active s (22003%num)) e31127 e31124.
   pose a31126 := choose s (22003%num) a31127 a31124.
   have H31126 : option_map result_of e31126 = a31126 := route s (22003%num) (active s (22003%num)) e31127 e31124 a31127 a31124 Logic.eq_refl H31127 H31124.
   pose e31125 := branch (active s (21965%num)) e31126 e31124.
   pose a31125 := choose s (21965%num) a31126 a31124.
   have H31125 : option_map result_of e31125 = a31125 := route s (21965%num) (active s (21965%num)) e31126 e31124 a31126 a31124 Logic.eq_refl H31126 H31124.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e31118 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31125 e31124.
   pose a31118 := choose s (21887%num) a31125 a31124.
   have H31118 : option_map result_of e31118 = a31118 := route s (21887%num) _ e31125 e31124 a31125 a31124 G21887 H31125 H31124.
   have G19707 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) = active s (19707%num) by rewrite /active C19707.
   pose e31122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op5 s))) e31118.
   pose a31122 := choose s (19707%num) (Some (Store.acc (31123%num) s)) a31118.
   have H31122 : option_map result_of e31122 = a31122 := route s (19707%num) _ (Some (Software (op5 s))) e31118 (Some (Store.acc (31123%num) s)) a31118 G19707 H31123 H31118.
   pose e31121 := branch (active s (19676%num)) e31122 e31118.
   pose a31121 := choose s (19676%num) a31122 a31118.
   have H31121 : option_map result_of e31121 = a31121 := route s (19676%num) (active s (19676%num)) e31122 e31118 a31122 a31118 Logic.eq_refl H31122 H31118.
   pose e31120 := branch (active s (19670%num)) e31121 e31118.
   pose a31120 := choose s (19670%num) a31121 a31118.
   have H31120 : option_map result_of e31120 = a31120 := route s (19670%num) (active s (19670%num)) e31121 e31118 a31121 a31118 Logic.eq_refl H31121 H31118.
   pose e31119 := branch (active s (19631%num)) e31120 e31118.
   pose a31119 := choose s (19631%num) a31120 a31118.
   have H31119 : option_map result_of e31119 = a31119 := route s (19631%num) (active s (19631%num)) e31120 e31118 a31120 a31118 Logic.eq_refl H31120 H31118.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e31112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31119 e31118.
   pose a31112 := choose s (19553%num) a31119 a31118.
   have H31112 : option_map result_of e31112 = a31112 := route s (19553%num) _ e31119 e31118 a31119 a31118 G19553 H31119 H31118.
   pose e31115 := branch (active s (19455%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e31112.
   pose a31115 := choose s (19455%num) (Some (Store.acc (31117%num) s)) a31112.
   have H31115 : option_map result_of e31115 = a31115 := route s (19455%num) (active s (19455%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e31112 (Some (Store.acc (31117%num) s)) a31112 Logic.eq_refl H31117 H31112.
   pose e31114 := branch (active s (19449%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e31115.
   pose a31114 := choose s (19449%num) (Some (zext 32 (Store.acc (31116%num) s))) a31115.
   have H31114 : option_map result_of e31114 = a31114 := route s (19449%num) (active s (19449%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e31115 (Some (zext 32 (Store.acc (31116%num) s))) a31115 Logic.eq_refl H31116 H31115.
   pose e31113 := branch (active s (19320%num)) e31114 e31112.
   pose a31113 := choose s (19320%num) a31114 a31112.
   have H31113 : option_map result_of e31113 = a31113 := route s (19320%num) (active s (19320%num)) e31114 e31112 a31114 a31112 Logic.eq_refl H31114 H31112.
   pose e31111 := branch (active s (19315%num)) e31113 e31112.
   pose a31111 := choose s (19315%num) a31113 a31112.
   have H31111 : option_map result_of e31111 = a31111 := route s (19315%num) (active s (19315%num)) e31113 e31112 a31113 a31112 Logic.eq_refl H31113 H31112.
   pose e31110 := branch (active s (11610%num)) e31111 None.
   pose a31110 := choose s (11610%num) a31111 None.
   have H31110 : option_map result_of e31110 = a31110 := route s (11610%num) (active s (11610%num)) e31111 None a31111 None Logic.eq_refl H31111 H21038.
   exact H31110.
Qed.
Definition mcause_issue (s:Store.t) :=
 if reset s then None else
 (choose s (77895%num) (choose s (77999%num) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 834))))) then Some (Software (ex_request s)) else None) (Some (Trap (run_binop Bor 64 4 (Store.acc (78463%num) s) (Store.acc (78462%num) s))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 834))))) then Some (Software (ex_request s)) else None)).
Definition mcause_reference (s:Store.t) : option command :=
 let e41378 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op0 s))) None in
 let e41377 := branch (active s (30706%num)) e41378 None in
 let e41376 := branch (active s (30666%num)) e41377 None in
 let e41370 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41376 None in
 let e41374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op1 s))) e41370 in
 let e41373 := branch (active s (28545%num)) e41374 e41370 in
 let e41372 := branch (active s (28538%num)) e41373 e41370 in
 let e41371 := branch (active s (28500%num)) e41372 e41370 in
 let e41364 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41371 e41370 in
 let e41368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op2 s))) e41364 in
 let e41367 := branch (active s (26375%num)) e41368 e41364 in
 let e41366 := branch (active s (26368%num)) e41367 e41364 in
 let e41365 := branch (active s (26329%num)) e41366 e41364 in
 let e41359 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41365 e41364 in
 let e41362 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op3 s))) e41359 in
 let e41361 := branch (active s (24168%num)) e41362 e41359 in
 let e41360 := branch (active s (24129%num)) e41361 e41359 in
 let e41353 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41360 e41359 in
 let e41357 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op4 s))) e41353 in
 let e41356 := branch (active s (22008%num)) e41357 e41353 in
 let e41355 := branch (active s (22003%num)) e41356 e41353 in
 let e41354 := branch (active s (21965%num)) e41355 e41353 in
 let e41347 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41354 e41353 in
 let e41351 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op5 s))) e41347 in
 let e41350 := branch (active s (19676%num)) e41351 e41347 in
 let e41349 := branch (active s (19670%num)) e41350 e41347 in
 let e41348 := branch (active s (19631%num)) e41349 e41347 in
 let e41339 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41348 e41347 in
 let e41342 := branch (active s (19334%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e41339 in
 let e41341 := branch (active s (19328%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e41342 in
 let e41340 := branch (active s (19320%num)) e41339 e41341 in
 let e41338 := branch (active s (19315%num)) e41340 e41339 in
 let e41337 := branch (active s (11610%num)) e41338 None in
 e41337.
Lemma mcause_projection s : operands s -> mcause_effects s ->
 option_map result_of (mcause_issue s) = issue s (79187%num) (79186%num) /\
 option_map result_of (mcause_reference s) = mcause_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41352 [M41358 [M41363 [M41369 [M41375 [M41406 [M79174 [C20432 [C22764 [C24926 [C27131 [C29301 [C41336 [Gate [X77998 [X41343 X41344]]]]]]]]]]]]]]]].
 split.
 - unfold issue,mcause_issue. case: (reset s); first reflexivity.
   change (option_map result_of (choose s (77895%num) (choose s (77999%num) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 834))))) then Some (Software (ex_request s)) else None) (Some (Trap (run_binop Bor 64 4 (Store.acc (78463%num) s) (Store.acc (78462%num) s))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 834))))) then Some (Software (ex_request s)) else None)) = (choose s (77895%num) (choose s (77999%num) (choose s (79187%num) (Some (Store.acc (79186%num) s)) None) (Some (Store.acc (78010%num) s))) (choose s (79187%num) (Some (Store.acc (79186%num) s)) None))).
   unfold choose,active. rewrite Gate M79174 DUT.
   rewrite X77998.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 834))))); reflexivity.
 - have H21505 : option_map result_of None = None by reflexivity.
   have H41343 : option_map result_of (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) = (Some (zext 32 (Store.acc (41343%num) s))) by rewrite X41343.
   have H41344 : option_map result_of (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) = (Some (Store.acc (41344%num) s)) by rewrite X41344.
   have H41352 : option_map result_of (Some (Software (op5 s))) = Some (Store.acc (41352%num) s) by rewrite M41352 R5.
   have H41358 : option_map result_of (Some (Software (op4 s))) = Some (Store.acc (41358%num) s) by rewrite M41358 R4.
   have H41363 : option_map result_of (Some (Software (op3 s))) = Some (Store.acc (41363%num) s) by rewrite M41363 R3.
   have H41369 : option_map result_of (Some (Software (op2 s))) = Some (Store.acc (41369%num) s) by rewrite M41369 R2.
   have H41375 : option_map result_of (Some (Software (op1 s))) = Some (Store.acc (41375%num) s) by rewrite M41375 R1.
   have H41406 : option_map result_of (Some (Software (op0 s))) = Some (Store.acc (41406%num) s) by rewrite M41406 R0.
   have G41336 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) = active s (41336%num) by rewrite /active C41336.
   pose e41378 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op0 s))) None.
   pose a41378 := choose s (41336%num) (Some (Store.acc (41406%num) s)) None.
   have H41378 : option_map result_of e41378 = a41378 := route s (41336%num) _ (Some (Software (op0 s))) None (Some (Store.acc (41406%num) s)) None G41336 H41406 H21505.
   pose e41377 := branch (active s (30706%num)) e41378 None.
   pose a41377 := choose s (30706%num) a41378 None.
   have H41377 : option_map result_of e41377 = a41377 := route s (30706%num) (active s (30706%num)) e41378 None a41378 None Logic.eq_refl H41378 H21505.
   pose e41376 := branch (active s (30666%num)) e41377 None.
   pose a41376 := choose s (30666%num) a41377 None.
   have H41376 : option_map result_of e41376 = a41376 := route s (30666%num) (active s (30666%num)) e41377 None a41377 None Logic.eq_refl H41377 H21505.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e41370 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41376 None.
   pose a41370 := choose s (30588%num) a41376 None.
   have H41370 : option_map result_of e41370 = a41370 := route s (30588%num) _ e41376 None a41376 None G30588 H41376 H21505.
   have G29301 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) = active s (29301%num) by rewrite /active C29301.
   pose e41374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op1 s))) e41370.
   pose a41374 := choose s (29301%num) (Some (Store.acc (41375%num) s)) a41370.
   have H41374 : option_map result_of e41374 = a41374 := route s (29301%num) _ (Some (Software (op1 s))) e41370 (Some (Store.acc (41375%num) s)) a41370 G29301 H41375 H41370.
   pose e41373 := branch (active s (28545%num)) e41374 e41370.
   pose a41373 := choose s (28545%num) a41374 a41370.
   have H41373 : option_map result_of e41373 = a41373 := route s (28545%num) (active s (28545%num)) e41374 e41370 a41374 a41370 Logic.eq_refl H41374 H41370.
   pose e41372 := branch (active s (28538%num)) e41373 e41370.
   pose a41372 := choose s (28538%num) a41373 a41370.
   have H41372 : option_map result_of e41372 = a41372 := route s (28538%num) (active s (28538%num)) e41373 e41370 a41373 a41370 Logic.eq_refl H41373 H41370.
   pose e41371 := branch (active s (28500%num)) e41372 e41370.
   pose a41371 := choose s (28500%num) a41372 a41370.
   have H41371 : option_map result_of e41371 = a41371 := route s (28500%num) (active s (28500%num)) e41372 e41370 a41372 a41370 Logic.eq_refl H41372 H41370.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e41364 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41371 e41370.
   pose a41364 := choose s (28418%num) a41371 a41370.
   have H41364 : option_map result_of e41364 = a41364 := route s (28418%num) _ e41371 e41370 a41371 a41370 G28418 H41371 H41370.
   have G27131 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) = active s (27131%num) by rewrite /active C27131.
   pose e41368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op2 s))) e41364.
   pose a41368 := choose s (27131%num) (Some (Store.acc (41369%num) s)) a41364.
   have H41368 : option_map result_of e41368 = a41368 := route s (27131%num) _ (Some (Software (op2 s))) e41364 (Some (Store.acc (41369%num) s)) a41364 G27131 H41369 H41364.
   pose e41367 := branch (active s (26375%num)) e41368 e41364.
   pose a41367 := choose s (26375%num) a41368 a41364.
   have H41367 : option_map result_of e41367 = a41367 := route s (26375%num) (active s (26375%num)) e41368 e41364 a41368 a41364 Logic.eq_refl H41368 H41364.
   pose e41366 := branch (active s (26368%num)) e41367 e41364.
   pose a41366 := choose s (26368%num) a41367 a41364.
   have H41366 : option_map result_of e41366 = a41366 := route s (26368%num) (active s (26368%num)) e41367 e41364 a41367 a41364 Logic.eq_refl H41367 H41364.
   pose e41365 := branch (active s (26329%num)) e41366 e41364.
   pose a41365 := choose s (26329%num) a41366 a41364.
   have H41365 : option_map result_of e41365 = a41365 := route s (26329%num) (active s (26329%num)) e41366 e41364 a41366 a41364 Logic.eq_refl H41366 H41364.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e41359 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41365 e41364.
   pose a41359 := choose s (26247%num) a41365 a41364.
   have H41359 : option_map result_of e41359 = a41359 := route s (26247%num) _ e41365 e41364 a41365 a41364 G26247 H41365 H41364.
   have G24926 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) = active s (24926%num) by rewrite /active C24926.
   pose e41362 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op3 s))) e41359.
   pose a41362 := choose s (24926%num) (Some (Store.acc (41363%num) s)) a41359.
   have H41362 : option_map result_of e41362 = a41362 := route s (24926%num) _ (Some (Software (op3 s))) e41359 (Some (Store.acc (41363%num) s)) a41359 G24926 H41363 H41359.
   pose e41361 := branch (active s (24168%num)) e41362 e41359.
   pose a41361 := choose s (24168%num) a41362 a41359.
   have H41361 : option_map result_of e41361 = a41361 := route s (24168%num) (active s (24168%num)) e41362 e41359 a41362 a41359 Logic.eq_refl H41362 H41359.
   pose e41360 := branch (active s (24129%num)) e41361 e41359.
   pose a41360 := choose s (24129%num) a41361 a41359.
   have H41360 : option_map result_of e41360 = a41360 := route s (24129%num) (active s (24129%num)) e41361 e41359 a41361 a41359 Logic.eq_refl H41361 H41359.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e41353 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41360 e41359.
   pose a41353 := choose s (24051%num) a41360 a41359.
   have H41353 : option_map result_of e41353 = a41353 := route s (24051%num) _ e41360 e41359 a41360 a41359 G24051 H41360 H41359.
   have G22764 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) = active s (22764%num) by rewrite /active C22764.
   pose e41357 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op4 s))) e41353.
   pose a41357 := choose s (22764%num) (Some (Store.acc (41358%num) s)) a41353.
   have H41357 : option_map result_of e41357 = a41357 := route s (22764%num) _ (Some (Software (op4 s))) e41353 (Some (Store.acc (41358%num) s)) a41353 G22764 H41358 H41353.
   pose e41356 := branch (active s (22008%num)) e41357 e41353.
   pose a41356 := choose s (22008%num) a41357 a41353.
   have H41356 : option_map result_of e41356 = a41356 := route s (22008%num) (active s (22008%num)) e41357 e41353 a41357 a41353 Logic.eq_refl H41357 H41353.
   pose e41355 := branch (active s (22003%num)) e41356 e41353.
   pose a41355 := choose s (22003%num) a41356 a41353.
   have H41355 : option_map result_of e41355 = a41355 := route s (22003%num) (active s (22003%num)) e41356 e41353 a41356 a41353 Logic.eq_refl H41356 H41353.
   pose e41354 := branch (active s (21965%num)) e41355 e41353.
   pose a41354 := choose s (21965%num) a41355 a41353.
   have H41354 : option_map result_of e41354 = a41354 := route s (21965%num) (active s (21965%num)) e41355 e41353 a41355 a41353 Logic.eq_refl H41355 H41353.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e41347 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41354 e41353.
   pose a41347 := choose s (21887%num) a41354 a41353.
   have H41347 : option_map result_of e41347 = a41347 := route s (21887%num) _ e41354 e41353 a41354 a41353 G21887 H41354 H41353.
   have G20432 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) = active s (20432%num) by rewrite /active C20432.
   pose e41351 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op5 s))) e41347.
   pose a41351 := choose s (20432%num) (Some (Store.acc (41352%num) s)) a41347.
   have H41351 : option_map result_of e41351 = a41351 := route s (20432%num) _ (Some (Software (op5 s))) e41347 (Some (Store.acc (41352%num) s)) a41347 G20432 H41352 H41347.
   pose e41350 := branch (active s (19676%num)) e41351 e41347.
   pose a41350 := choose s (19676%num) a41351 a41347.
   have H41350 : option_map result_of e41350 = a41350 := route s (19676%num) (active s (19676%num)) e41351 e41347 a41351 a41347 Logic.eq_refl H41351 H41347.
   pose e41349 := branch (active s (19670%num)) e41350 e41347.
   pose a41349 := choose s (19670%num) a41350 a41347.
   have H41349 : option_map result_of e41349 = a41349 := route s (19670%num) (active s (19670%num)) e41350 e41347 a41350 a41347 Logic.eq_refl H41350 H41347.
   pose e41348 := branch (active s (19631%num)) e41349 e41347.
   pose a41348 := choose s (19631%num) a41349 a41347.
   have H41348 : option_map result_of e41348 = a41348 := route s (19631%num) (active s (19631%num)) e41349 e41347 a41349 a41347 Logic.eq_refl H41349 H41347.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e41339 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41348 e41347.
   pose a41339 := choose s (19553%num) a41348 a41347.
   have H41339 : option_map result_of e41339 = a41339 := route s (19553%num) _ e41348 e41347 a41348 a41347 G19553 H41348 H41347.
   pose e41342 := branch (active s (19334%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e41339.
   pose a41342 := choose s (19334%num) (Some (Store.acc (41344%num) s)) a41339.
   have H41342 : option_map result_of e41342 = a41342 := route s (19334%num) (active s (19334%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e41339 (Some (Store.acc (41344%num) s)) a41339 Logic.eq_refl H41344 H41339.
   pose e41341 := branch (active s (19328%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e41342.
   pose a41341 := choose s (19328%num) (Some (zext 32 (Store.acc (41343%num) s))) a41342.
   have H41341 : option_map result_of e41341 = a41341 := route s (19328%num) (active s (19328%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e41342 (Some (zext 32 (Store.acc (41343%num) s))) a41342 Logic.eq_refl H41343 H41342.
   pose e41340 := branch (active s (19320%num)) e41339 e41341.
   pose a41340 := choose s (19320%num) a41339 a41341.
   have H41340 : option_map result_of e41340 = a41340 := route s (19320%num) (active s (19320%num)) e41339 e41341 a41339 a41341 Logic.eq_refl H41339 H41341.
   pose e41338 := branch (active s (19315%num)) e41340 e41339.
   pose a41338 := choose s (19315%num) a41340 a41339.
   have H41338 : option_map result_of e41338 = a41338 := route s (19315%num) (active s (19315%num)) e41340 e41339 a41340 a41339 Logic.eq_refl H41340 H41339.
   pose e41337 := branch (active s (11610%num)) e41338 None.
   pose a41337 := choose s (11610%num) a41338 None.
   have H41337 : option_map result_of e41337 = a41337 := route s (11610%num) (active s (11610%num)) e41338 None a41338 None Logic.eq_refl H41338 H21505.
   exact H41337.
Qed.
Definition mcounteren_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 774))))) then Some (Software (ex_request s)) else None).
Definition mcounteren_reference (s:Store.t) : option command :=
 let e31590 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op0 s))) None in
 let e31589 := branch (active s (30706%num)) e31590 None in
 let e31588 := branch (active s (30666%num)) e31589 None in
 let e31582 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31588 None in
 let e31586 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op1 s))) e31582 in
 let e31585 := branch (active s (28545%num)) e31586 e31582 in
 let e31584 := branch (active s (28538%num)) e31585 e31582 in
 let e31583 := branch (active s (28500%num)) e31584 e31582 in
 let e31576 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31583 e31582 in
 let e31580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op2 s))) e31576 in
 let e31579 := branch (active s (26375%num)) e31580 e31576 in
 let e31578 := branch (active s (26368%num)) e31579 e31576 in
 let e31577 := branch (active s (26329%num)) e31578 e31576 in
 let e31571 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31577 e31576 in
 let e31574 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op3 s))) e31571 in
 let e31573 := branch (active s (24168%num)) e31574 e31571 in
 let e31572 := branch (active s (24129%num)) e31573 e31571 in
 let e31565 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31572 e31571 in
 let e31569 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op4 s))) e31565 in
 let e31568 := branch (active s (22008%num)) e31569 e31565 in
 let e31567 := branch (active s (22003%num)) e31568 e31565 in
 let e31566 := branch (active s (21965%num)) e31567 e31565 in
 let e31559 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31566 e31565 in
 let e31563 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op5 s))) e31559 in
 let e31562 := branch (active s (19676%num)) e31563 e31559 in
 let e31561 := branch (active s (19670%num)) e31562 e31559 in
 let e31560 := branch (active s (19631%num)) e31561 e31559 in
 let e31558 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31560 e31559 in
 let e31557 := branch (active s (11610%num)) e31558 None in
 e31557.
Lemma mcounteren_projection s : operands s -> mcounteren_effects s ->
 option_map result_of (mcounteren_issue s) = issue s (79180%num) (79179%num) /\
 option_map result_of (mcounteren_reference s) = mcounteren_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M31564 [M31570 [M31575 [M31581 [M31587 [M31618 [M79167 [C19750 [C22082 [C24244 [C26449 [C28619 [C31556 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,mcounteren_issue. case: (reset s); first reflexivity.
   change (option_map result_of (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 774))))) then Some (Software (ex_request s)) else None) = (choose s (77895%num) (choose s (79180%num) (Some (Store.acc (79179%num) s)) None) (choose s (79180%num) (Some (Store.acc (79179%num) s)) None))).
   unfold choose,active. rewrite Gate M79167 DUT.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 774))))); reflexivity.
 - have H21064 : option_map result_of None = None by reflexivity.
   have H31564 : option_map result_of (Some (Software (op5 s))) = Some (Store.acc (31564%num) s) by rewrite M31564 R5.
   have H31570 : option_map result_of (Some (Software (op4 s))) = Some (Store.acc (31570%num) s) by rewrite M31570 R4.
   have H31575 : option_map result_of (Some (Software (op3 s))) = Some (Store.acc (31575%num) s) by rewrite M31575 R3.
   have H31581 : option_map result_of (Some (Software (op2 s))) = Some (Store.acc (31581%num) s) by rewrite M31581 R2.
   have H31587 : option_map result_of (Some (Software (op1 s))) = Some (Store.acc (31587%num) s) by rewrite M31587 R1.
   have H31618 : option_map result_of (Some (Software (op0 s))) = Some (Store.acc (31618%num) s) by rewrite M31618 R0.
   have G31556 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) = active s (31556%num) by rewrite /active C31556.
   pose e31590 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op0 s))) None.
   pose a31590 := choose s (31556%num) (Some (Store.acc (31618%num) s)) None.
   have H31590 : option_map result_of e31590 = a31590 := route s (31556%num) _ (Some (Software (op0 s))) None (Some (Store.acc (31618%num) s)) None G31556 H31618 H21064.
   pose e31589 := branch (active s (30706%num)) e31590 None.
   pose a31589 := choose s (30706%num) a31590 None.
   have H31589 : option_map result_of e31589 = a31589 := route s (30706%num) (active s (30706%num)) e31590 None a31590 None Logic.eq_refl H31590 H21064.
   pose e31588 := branch (active s (30666%num)) e31589 None.
   pose a31588 := choose s (30666%num) a31589 None.
   have H31588 : option_map result_of e31588 = a31588 := route s (30666%num) (active s (30666%num)) e31589 None a31589 None Logic.eq_refl H31589 H21064.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e31582 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31588 None.
   pose a31582 := choose s (30588%num) a31588 None.
   have H31582 : option_map result_of e31582 = a31582 := route s (30588%num) _ e31588 None a31588 None G30588 H31588 H21064.
   have G28619 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) = active s (28619%num) by rewrite /active C28619.
   pose e31586 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op1 s))) e31582.
   pose a31586 := choose s (28619%num) (Some (Store.acc (31587%num) s)) a31582.
   have H31586 : option_map result_of e31586 = a31586 := route s (28619%num) _ (Some (Software (op1 s))) e31582 (Some (Store.acc (31587%num) s)) a31582 G28619 H31587 H31582.
   pose e31585 := branch (active s (28545%num)) e31586 e31582.
   pose a31585 := choose s (28545%num) a31586 a31582.
   have H31585 : option_map result_of e31585 = a31585 := route s (28545%num) (active s (28545%num)) e31586 e31582 a31586 a31582 Logic.eq_refl H31586 H31582.
   pose e31584 := branch (active s (28538%num)) e31585 e31582.
   pose a31584 := choose s (28538%num) a31585 a31582.
   have H31584 : option_map result_of e31584 = a31584 := route s (28538%num) (active s (28538%num)) e31585 e31582 a31585 a31582 Logic.eq_refl H31585 H31582.
   pose e31583 := branch (active s (28500%num)) e31584 e31582.
   pose a31583 := choose s (28500%num) a31584 a31582.
   have H31583 : option_map result_of e31583 = a31583 := route s (28500%num) (active s (28500%num)) e31584 e31582 a31584 a31582 Logic.eq_refl H31584 H31582.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e31576 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31583 e31582.
   pose a31576 := choose s (28418%num) a31583 a31582.
   have H31576 : option_map result_of e31576 = a31576 := route s (28418%num) _ e31583 e31582 a31583 a31582 G28418 H31583 H31582.
   have G26449 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) = active s (26449%num) by rewrite /active C26449.
   pose e31580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op2 s))) e31576.
   pose a31580 := choose s (26449%num) (Some (Store.acc (31581%num) s)) a31576.
   have H31580 : option_map result_of e31580 = a31580 := route s (26449%num) _ (Some (Software (op2 s))) e31576 (Some (Store.acc (31581%num) s)) a31576 G26449 H31581 H31576.
   pose e31579 := branch (active s (26375%num)) e31580 e31576.
   pose a31579 := choose s (26375%num) a31580 a31576.
   have H31579 : option_map result_of e31579 = a31579 := route s (26375%num) (active s (26375%num)) e31580 e31576 a31580 a31576 Logic.eq_refl H31580 H31576.
   pose e31578 := branch (active s (26368%num)) e31579 e31576.
   pose a31578 := choose s (26368%num) a31579 a31576.
   have H31578 : option_map result_of e31578 = a31578 := route s (26368%num) (active s (26368%num)) e31579 e31576 a31579 a31576 Logic.eq_refl H31579 H31576.
   pose e31577 := branch (active s (26329%num)) e31578 e31576.
   pose a31577 := choose s (26329%num) a31578 a31576.
   have H31577 : option_map result_of e31577 = a31577 := route s (26329%num) (active s (26329%num)) e31578 e31576 a31578 a31576 Logic.eq_refl H31578 H31576.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e31571 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31577 e31576.
   pose a31571 := choose s (26247%num) a31577 a31576.
   have H31571 : option_map result_of e31571 = a31571 := route s (26247%num) _ e31577 e31576 a31577 a31576 G26247 H31577 H31576.
   have G24244 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) = active s (24244%num) by rewrite /active C24244.
   pose e31574 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op3 s))) e31571.
   pose a31574 := choose s (24244%num) (Some (Store.acc (31575%num) s)) a31571.
   have H31574 : option_map result_of e31574 = a31574 := route s (24244%num) _ (Some (Software (op3 s))) e31571 (Some (Store.acc (31575%num) s)) a31571 G24244 H31575 H31571.
   pose e31573 := branch (active s (24168%num)) e31574 e31571.
   pose a31573 := choose s (24168%num) a31574 a31571.
   have H31573 : option_map result_of e31573 = a31573 := route s (24168%num) (active s (24168%num)) e31574 e31571 a31574 a31571 Logic.eq_refl H31574 H31571.
   pose e31572 := branch (active s (24129%num)) e31573 e31571.
   pose a31572 := choose s (24129%num) a31573 a31571.
   have H31572 : option_map result_of e31572 = a31572 := route s (24129%num) (active s (24129%num)) e31573 e31571 a31573 a31571 Logic.eq_refl H31573 H31571.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e31565 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31572 e31571.
   pose a31565 := choose s (24051%num) a31572 a31571.
   have H31565 : option_map result_of e31565 = a31565 := route s (24051%num) _ e31572 e31571 a31572 a31571 G24051 H31572 H31571.
   have G22082 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) = active s (22082%num) by rewrite /active C22082.
   pose e31569 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op4 s))) e31565.
   pose a31569 := choose s (22082%num) (Some (Store.acc (31570%num) s)) a31565.
   have H31569 : option_map result_of e31569 = a31569 := route s (22082%num) _ (Some (Software (op4 s))) e31565 (Some (Store.acc (31570%num) s)) a31565 G22082 H31570 H31565.
   pose e31568 := branch (active s (22008%num)) e31569 e31565.
   pose a31568 := choose s (22008%num) a31569 a31565.
   have H31568 : option_map result_of e31568 = a31568 := route s (22008%num) (active s (22008%num)) e31569 e31565 a31569 a31565 Logic.eq_refl H31569 H31565.
   pose e31567 := branch (active s (22003%num)) e31568 e31565.
   pose a31567 := choose s (22003%num) a31568 a31565.
   have H31567 : option_map result_of e31567 = a31567 := route s (22003%num) (active s (22003%num)) e31568 e31565 a31568 a31565 Logic.eq_refl H31568 H31565.
   pose e31566 := branch (active s (21965%num)) e31567 e31565.
   pose a31566 := choose s (21965%num) a31567 a31565.
   have H31566 : option_map result_of e31566 = a31566 := route s (21965%num) (active s (21965%num)) e31567 e31565 a31567 a31565 Logic.eq_refl H31567 H31565.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e31559 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31566 e31565.
   pose a31559 := choose s (21887%num) a31566 a31565.
   have H31559 : option_map result_of e31559 = a31559 := route s (21887%num) _ e31566 e31565 a31566 a31565 G21887 H31566 H31565.
   have G19750 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) = active s (19750%num) by rewrite /active C19750.
   pose e31563 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op5 s))) e31559.
   pose a31563 := choose s (19750%num) (Some (Store.acc (31564%num) s)) a31559.
   have H31563 : option_map result_of e31563 = a31563 := route s (19750%num) _ (Some (Software (op5 s))) e31559 (Some (Store.acc (31564%num) s)) a31559 G19750 H31564 H31559.
   pose e31562 := branch (active s (19676%num)) e31563 e31559.
   pose a31562 := choose s (19676%num) a31563 a31559.
   have H31562 : option_map result_of e31562 = a31562 := route s (19676%num) (active s (19676%num)) e31563 e31559 a31563 a31559 Logic.eq_refl H31563 H31559.
   pose e31561 := branch (active s (19670%num)) e31562 e31559.
   pose a31561 := choose s (19670%num) a31562 a31559.
   have H31561 : option_map result_of e31561 = a31561 := route s (19670%num) (active s (19670%num)) e31562 e31559 a31562 a31559 Logic.eq_refl H31562 H31559.
   pose e31560 := branch (active s (19631%num)) e31561 e31559.
   pose a31560 := choose s (19631%num) a31561 a31559.
   have H31560 : option_map result_of e31560 = a31560 := route s (19631%num) (active s (19631%num)) e31561 e31559 a31561 a31559 Logic.eq_refl H31561 H31559.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e31558 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31560 e31559.
   pose a31558 := choose s (19553%num) a31560 a31559.
   have H31558 : option_map result_of e31558 = a31558 := route s (19553%num) _ e31560 e31559 a31560 a31559 G19553 H31560 H31559.
   pose e31557 := branch (active s (11610%num)) e31558 None.
   pose a31557 := choose s (11610%num) a31558 None.
   have H31557 : option_map result_of e31557 = a31557 := route s (11610%num) (active s (11610%num)) e31558 None a31558 None Logic.eq_refl H31558 H21064.
   exact H31557.
Qed.
End CSRPortTrapIntent.

Module CSRPortTrapRelaxed.
Import CSRPortALU.CSRPortALU CSRPortTrapIntent CSRPortTrapLocal CSRPortSilent.CSRPortSilent CSRPortTrapLogic.CSRPortTrapLogic CSRPortData.CSRPortData.
Import CSRIdPredicates.CSRIdPredicates.
Lemma port_type_9986 : abstract_node_types (9986%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9990 : abstract_node_types (9990%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_10000 : abstract_node_types (10000%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_10008 : abstract_node_types (10008%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.


Definition previous (q:option Store.t) (f:Store.t -> option command) :=
 match q with None => None | Some s => f s end.
(* The two stores here are distinct evaluation results, two edges apart.
   The request slots are instruction forms and pre-ALU source operands. *)
(* A suppressed reference write is accepted for an idempotent DUT set/clear.
   The extra case checks a zero register/immediate operand and the CSR read
   at the issuing cycle. It places no condition on the resulting write bus. *)
Definition corresponds q v f wr :=
 previous q f = wr \/
 exists (prior:Store.t) req, q = Some prior /\ f prior = Some (Software req) /\
    silent (read prior v) req /\ wr = None.
Definition corresponding q p s :=
 control q p s /\
 corresponds q (76571%num) sepc_issue (sepc_reference s) /\
 corresponds q (76575%num) scause_issue (scause_reference s) /\
 corresponds q (76581%num) mcause_issue (mcause_reference s) /\
 corresponds q (76593%num) mcounteren_issue (mcounteren_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortTrapSilentHistory.values older) (CSRPortTrapSilentHistory.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Definition valid q := match q with None => True | Some s => facts s end.
Lemma effect q v f wr en bus out :
 valid q -> corresponds q v f wr ->
 (forall x, facts x -> option_map result_of (f x) = issue x en bus) ->
 option_map result_of wr = out ->
 compatible q v en bus out.
Proof.
 move=> Good [Same|[prior [req [Eq [Port [Silent NoneSelected]]]]]] Issue <-.
 - left. rewrite -Same. destruct q as [x|]; last reflexivity.
   exact (Logic.eq_sym (Issue x Good)).
 - subst q wr. right. exists prior. split; first reflexivity.
   split; last reflexivity.
   change (issue prior en bus = Some (read prior v)).
   rewrite -(Issue prior Good) Port. cbn [option_map result_of].
   by rewrite (silent_data (Store.acc v prior) req Silent).
Qed.
Lemma project q p s :
 valid q -> facts s -> corresponding q p s -> CSRPortTrapSilentHistory.matched q p s.
Proof.
 move=> Old [Operands [M [S [P0 P1]]]] [Reset [L0 [L1 [L2 L3]]]].
 split; first exact Reset.
 have [_ R0] := sepc_projection s Operands M.
 have [_ R1] := scause_projection s Operands S.
 have [_ R2] := mcause_projection s Operands P0.
 have [_ R3] := mcounteren_projection s Operands P1.
 split; first exact (effect _ _ _ _ _ _ _ Old L0
   (fun x hx => proj1 (sepc_projection x (proj1 hx) (proj1 (proj2 hx)))) R0).
 split; first exact (effect _ _ _ _ _ _ _ Old L1
   (fun x hx => proj1 (scause_projection x (proj1 hx) (proj1 (proj2 (proj2 hx))))) R1).
 split; first exact (effect _ _ _ _ _ _ _ Old L2
   (fun x hx => proj1 (mcause_projection x (proj1 hx) (proj1 (proj2 (proj2 (proj2 hx)))))) R2).
 exact (effect _ _ _ _ _ _ _ Old L3
   (fun x hx => proj1 (mcounteren_projection x (proj1 hx) (proj2 (proj2 (proj2 (proj2 hx)))))) R3).
Qed.

Lemma bridge older prev current :
 valid (CSRPortTrapSilentHistory.values older) -> good current -> source_gates older prev current ->
 CSRPortTrapSilentHistory.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortTrapSilentHistory.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortTrapSilentHistory.values (Some current)).
Proof.
 unfold good,CSRPortTrapSilentHistory.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortTrapSilentHistory.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortTrapSilentHistory.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortTrapSilentHistory.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_62_25_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_62_25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortTrapSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_62_25.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_25_enable lo_assert_25_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9986%num)
    port_type_9986).
 - change (Some (Store.acc (9986%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_62_25_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_60_27_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_60_27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortTrapSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_60_27.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_27_enable lo_assert_27_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9990%num)
    port_type_9990).
 - change (Some (Store.acc (9990%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_60_27_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_55_32_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_55_32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortTrapSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_55_32.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_32_enable lo_assert_32_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10000%num)
    port_type_10000).
 - change (Some (Store.acc (10000%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_55_32_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_51_36_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_51_36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortTrapSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_51_36.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_36_enable lo_assert_36_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10008%num)
    port_type_10008).
 - change (Some (Store.acc (10008%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_51_36_operands.

End CSRPortTrapRelaxed.
