From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import DUTAdd64Cone CSRPortOwnerFlow CSRPortDecode CSRPortALU CSRPortData
 CSRPortIntent CSRPortOpcode.
From NutFixed Require Import CSRPortWritePolicy.
Module CSRPortCommand.
Import CSRPortData.CSRPortData CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode.
Section Route.
Variable A : Type.
Variable put : CSRPortALU.CSRPortALU.request -> option A -> option A.
Variable prior : option A.
Definition branch (b:bool) (l r:option A) := if b then l else r.
Definition stages (s:Store.t) (a b c d e f:bool) : option A :=
 let e41454 := put (op0 s) prior in
 let e41453 := branch (active s (30706%num)) e41454 prior in
 let e41452 := branch (active s (30666%num)) e41453 prior in
 let e41446 := branch a e41452 prior in
 let e41450 := put (op1 s) e41446 in
 let e41449 := branch (active s (28545%num)) e41450 e41446 in
 let e41448 := branch (active s (28538%num)) e41449 e41446 in
 let e41447 := branch (active s (28500%num)) e41448 e41446 in
 let e41440 := branch b e41447 e41446 in
 let e41444 := put (op2 s) e41440 in
 let e41443 := branch (active s (26375%num)) e41444 e41440 in
 let e41442 := branch (active s (26368%num)) e41443 e41440 in
 let e41441 := branch (active s (26329%num)) e41442 e41440 in
 let e41435 := branch c e41441 e41440 in
 let e41438 := put (op3 s) e41435 in
 let e41437 := branch (active s (24168%num)) e41438 e41435 in
 let e41436 := branch (active s (24129%num)) e41437 e41435 in
 let e41429 := branch d e41436 e41435 in
 let e41433 := put (op4 s) e41429 in
 let e41432 := branch (active s (22008%num)) e41433 e41429 in
 let e41431 := branch (active s (22003%num)) e41432 e41429 in
 let e41430 := branch (active s (21965%num)) e41431 e41429 in
 let e41423 := branch e e41430 e41429 in
 let e41427 := put (op5 s) e41423 in
 let e41426 := branch (active s (19676%num)) e41427 e41423 in
 let e41425 := branch (active s (19670%num)) e41426 e41423 in
 let e41424 := branch (active s (19631%num)) e41425 e41423 in
 let e41422 := branch f e41424 e41423 in
 e41422.
Definition dispatch s word := stages s (group RW word) (group RS word) (group RC word) (group RWI word) (group RSI word) (group RCI word).
Lemma select f s :
 dispatch s (literal32 f) =
 if CSRPortWritePolicy.CSRPortWritePolicy.permit f s then put (CSRPortOpcode.CSRPortOpcode.drive f s) prior else prior.
Proof.
 rewrite /dispatch !onehot. destruct f.
 - change ((if active s (30666%num) then (if active s (30706%num) then (put (op0 s) prior) else prior) else prior) =
     if CSRPortWritePolicy.CSRPortWritePolicy.permit RW s then put (CSRPortOpcode.CSRPortOpcode.drive RW s) prior else prior).
   unfold CSRPortWritePolicy.CSRPortWritePolicy.permit. case:(active s (30666%num)); case:(active s (30706%num)); reflexivity.
 - change ((if active s (28500%num) then (if active s (28538%num) then (if active s (28545%num) then (put (op1 s) prior) else prior) else prior) else prior) =
     if CSRPortWritePolicy.CSRPortWritePolicy.permit RS s then put (CSRPortOpcode.CSRPortOpcode.drive RS s) prior else prior).
   unfold CSRPortWritePolicy.CSRPortWritePolicy.permit. case:(active s (28500%num)); case:(active s (28538%num)); case:(active s (28545%num)); reflexivity.
 - change ((if active s (26329%num) then (if active s (26368%num) then (if active s (26375%num) then (put (op2 s) prior) else prior) else prior) else prior) =
     if CSRPortWritePolicy.CSRPortWritePolicy.permit RC s then put (CSRPortOpcode.CSRPortOpcode.drive RC s) prior else prior).
   unfold CSRPortWritePolicy.CSRPortWritePolicy.permit. case:(active s (26329%num)); case:(active s (26368%num)); case:(active s (26375%num)); reflexivity.
 - change ((if active s (24129%num) then (if active s (24168%num) then (put (op3 s) prior) else prior) else prior) =
     if CSRPortWritePolicy.CSRPortWritePolicy.permit RWI s then put (CSRPortOpcode.CSRPortOpcode.drive RWI s) prior else prior).
   unfold CSRPortWritePolicy.CSRPortWritePolicy.permit. case:(active s (24129%num)); case:(active s (24168%num)); reflexivity.
 - change ((if active s (21965%num) then (if active s (22003%num) then (if active s (22008%num) then (put (op4 s) prior) else prior) else prior) else prior) =
     if CSRPortWritePolicy.CSRPortWritePolicy.permit RSI s then put (CSRPortOpcode.CSRPortOpcode.drive RSI s) prior else prior).
   unfold CSRPortWritePolicy.CSRPortWritePolicy.permit. case:(active s (21965%num)); case:(active s (22003%num)); case:(active s (22008%num)); reflexivity.
 - change ((if active s (19631%num) then (if active s (19670%num) then (if active s (19676%num) then (put (op5 s) prior) else prior) else prior) else prior) =
     if CSRPortWritePolicy.CSRPortWritePolicy.permit RCI s then put (CSRPortOpcode.CSRPortOpcode.drive RCI s) prior else prior).
   unfold CSRPortWritePolicy.CSRPortWritePolicy.permit. case:(active s (19631%num)); case:(active s (19670%num)); case:(active s (19676%num)); reflexivity.
Qed.
Lemma route f s : opcode (Store.acc 19145%num s) = literal32 f ->
 dispatch s (opcode (Store.acc 19145%num s)) =
 if CSRPortWritePolicy.CSRPortWritePolicy.permit f s then put (CSRPortOpcode.CSRPortOpcode.drive f s) prior else prior.
Proof. move=> Code. by rewrite Code select. Qed.
End Route.
Print Assumptions route.
End CSRPortCommand.
