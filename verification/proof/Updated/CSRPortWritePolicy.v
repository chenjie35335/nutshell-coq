From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import DUTAdd64Cone CSRPortOwnerFlow CSRPortDecode CSRPortALU CSRPortData
 CSRPortIntent CSRPortOpcode.
Module CSRPortWritePolicy.
Import CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortALU.CSRPortALU
 CSRPortIntent.CSRPortIntent CSRPortOpcode.CSRPortOpcode.
Definition permit f s := match f with
 | RW => active s 30666%num && active s 30706%num
 | RS => active s 28500%num && active s 28538%num && active s 28545%num
 | RC => active s 26329%num && active s 26368%num && active s 26375%num
 | RWI => active s 24129%num && active s 24168%num
 | RSI => active s 21965%num && active s 22003%num && active s 22008%num
 | RCI => active s 19631%num && active s 19670%num && active s 19676%num
 end.
Definition hit s n := testR 12 12 (from_nat 12 n) (Store.acc 19671%num s).
Definition stages (s:Store.t) (a b c d e f:bool) (address:bool) (valid:bool) : option CSRPortALU.CSRPortALU.request :=
 let e41454 := branch address (Some (op0 s)) None in
 let e41453 := branch (active s (30706%num)) e41454 None in
 let e41452 := branch (active s (30666%num)) e41453 None in
 let e41446 := branch a e41452 None in
 let e41450 := branch address (Some (op1 s)) e41446 in
 let e41449 := branch (active s (28545%num)) e41450 e41446 in
 let e41448 := branch (active s (28538%num)) e41449 e41446 in
 let e41447 := branch (active s (28500%num)) e41448 e41446 in
 let e41440 := branch b e41447 e41446 in
 let e41444 := branch address (Some (op2 s)) e41440 in
 let e41443 := branch (active s (26375%num)) e41444 e41440 in
 let e41442 := branch (active s (26368%num)) e41443 e41440 in
 let e41441 := branch (active s (26329%num)) e41442 e41440 in
 let e41435 := branch c e41441 e41440 in
 let e41438 := branch address (Some (op3 s)) e41435 in
 let e41437 := branch (active s (24168%num)) e41438 e41435 in
 let e41436 := branch (active s (24129%num)) e41437 e41435 in
 let e41429 := branch d e41436 e41435 in
 let e41433 := branch address (Some (op4 s)) e41429 in
 let e41432 := branch (active s (22008%num)) e41433 e41429 in
 let e41431 := branch (active s (22003%num)) e41432 e41429 in
 let e41430 := branch (active s (21965%num)) e41431 e41429 in
 let e41423 := branch e e41430 e41429 in
 let e41427 := branch address (Some (op5 s)) e41423 in
 let e41426 := branch (active s (19676%num)) e41427 e41423 in
 let e41425 := branch (active s (19670%num)) e41426 e41423 in
 let e41424 := branch (active s (19631%num)) e41425 e41423 in
 let e41422 := branch f e41424 e41423 in
 let e41421 := branch valid e41422 None in
 e41421.
Definition dispatch s word := stages s (group RW word) (group RS word) (group RC word) (group RWI word) (group RSI word) (group RCI word).
Definition reference s n := dispatch s (opcode (Store.acc 19145%num s)) (hit s n) (active s 11610%num).
Lemma select f s address :
 dispatch s (literal32 f) address true =
 if permit f s && address then Some (drive f s) else None.
Proof.
 rewrite /dispatch !onehot. destruct f.
 - change ((if active s (30666%num) then (if active s (30706%num) then (if address then Some (op0 s) else None) else None) else None) =
     if permit RW s && address then Some (drive RW s) else None).
   unfold permit. case:(active s (30666%num)); case:(active s (30706%num)); case:address; reflexivity.
 - change ((if active s (28500%num) then (if active s (28538%num) then (if active s (28545%num) then (if address then Some (op1 s) else None) else None) else None) else None) =
     if permit RS s && address then Some (drive RS s) else None).
   unfold permit. case:(active s (28500%num)); case:(active s (28538%num)); case:(active s (28545%num)); case:address; reflexivity.
 - change ((if active s (26329%num) then (if active s (26368%num) then (if active s (26375%num) then (if address then Some (op2 s) else None) else None) else None) else None) =
     if permit RC s && address then Some (drive RC s) else None).
   unfold permit. case:(active s (26329%num)); case:(active s (26368%num)); case:(active s (26375%num)); case:address; reflexivity.
 - change ((if active s (24129%num) then (if active s (24168%num) then (if address then Some (op3 s) else None) else None) else None) =
     if permit RWI s && address then Some (drive RWI s) else None).
   unfold permit. case:(active s (24129%num)); case:(active s (24168%num)); case:address; reflexivity.
 - change ((if active s (21965%num) then (if active s (22003%num) then (if active s (22008%num) then (if address then Some (op4 s) else None) else None) else None) else None) =
     if permit RSI s && address then Some (drive RSI s) else None).
   unfold permit. case:(active s (21965%num)); case:(active s (22003%num)); case:(active s (22008%num)); case:address; reflexivity.
 - change ((if active s (19631%num) then (if active s (19670%num) then (if active s (19676%num) then (if address then Some (op5 s) else None) else None) else None) else None) =
     if permit RCI s && address then Some (drive RCI s) else None).
   unfold permit. case:(active s (19631%num)); case:(active s (19670%num)); case:(active s (19676%num)); case:address; reflexivity.
Qed.
Lemma off s n : active s 11610%num = false -> reference s n = None.
Proof. move=> E. rewrite /reference E. reflexivity. Qed.
Definition accepted s n f := if permit f s && hit s n then Some (drive f s) else None.
Lemma route f s n : active s 11610%num = true -> opcode (Store.acc 19145%num s) = literal32 f ->
 reference s n = accepted s n f.
Proof. move=> V E. rewrite /reference V E. exact (select f s _). Qed.
Definition code (w n:nat) :=
 size (literal w (from_nat w n)) = w /\
 w <= 12 /\ zext (12-w) (literal w (from_nat w n)) = literal 12 (from_nat 12 n).
Lemma address w n x : code w n -> size x = 12 ->
 run_binop (Bcomp Beq) 12 w x (literal w (from_nat w n)) =
 run_binop (Bcomp Beq) 12 12 x (literal 12 (from_nat 12 n)).
Proof.
 move=> [Len [Bound Eq]] Width.
 have L : size (literal 12 (from_nat 12 n)) = 12 by rewrite /literal size_zext size_from_nat.
 change (LoCircuit.LoCircuit.fit (Fuint 1)
  [::zext (maxn (size x) (size (literal w (from_nat w n)))-size x) x ==
  zext (maxn (size x) (size (literal w (from_nat w n)))-size (literal w (from_nat w n))) (literal w (from_nat w n))] =
  LoCircuit.LoCircuit.fit (Fuint 1)
  [::zext (maxn (size x) (size (literal 12 (from_nat 12 n)))-size x) x ==
  zext (maxn (size x) (size (literal 12 (from_nat 12 n)))-size (literal 12 (from_nat 12 n))) (literal 12 (from_nat 12 n))]).
 by rewrite Width Len L (maxn_idPl Bound) maxnn ?subnn Eq ?zext0.
Qed.
Lemma band x y : size x = 1 -> size y = 1 ->
 ~~is_zero (run_binop Band 1 1 x y) = (~~is_zero x && ~~is_zero y).
Proof.
 destruct x as [|a [|b tl]],y as [|c [|d rest]]; try discriminate.
 move=> _ _. by destruct a,c.
Qed.
Definition port s w n :=
 if active s 76030%num then None else
 if ~~is_zero (run_binop Band 1 1 (Store.acc 79007%num s)
  (run_binop (Bcomp Beq) 12 w (Store.acc 78886%num s) (literal w (from_nat w n))))
 then Some (ex_request s) else None.
Lemma choose_port x y w n :
 code w n -> size (Store.acc 79007%num x) = 1 ->
 size (Store.acc 78886%num x) = 12 -> Store.acc 78886%num x = Store.acc 19671%num y ->
 port x w n = if (~~active x 76030%num && active x 79007%num) && hit y n then Some (ex_request x) else None.
Proof.
 move=> C E A Same. rewrite /port (address _ _ _ C A) Same.
 have Len : size (run_binop (Bcomp Beq) 12 12 (Store.acc 19671%num y) (literal 12 (from_nat 12 n))) = 1.
 { unfold run_binop. by rewrite dut_fit_uint_low size_low. }
 rewrite (band _ _ E Len). by case:(active x 76030%num).
Qed.
Print Assumptions route.
Print Assumptions choose_port.
End CSRPortWritePolicy.
