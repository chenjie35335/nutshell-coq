From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import CSRPortWritePolicy CSRPortTransaction CSRPortIssueEnable CSRPortOpcode
 CSRPortDecode CSRPortALU CSRPortData CSRPortIntent CSRPortSilent CSRPortRelaxed CSRPortRequestsPlain DUTAdd64Cone.
From NutUpdated Require Import CSRPortActivity.
Module CSRPortPlainOther.
Import CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortALU.CSRPortALU
 CSRPortIntent.CSRPortIntent CSRPortOpcode.CSRPortOpcode CSRPortSilent.CSRPortSilent
 CSRPortRelaxed.CSRPortRelaxed CSRPortTransaction.CSRPortTransaction CSRPortWritePolicy.CSRPortWritePolicy.
Definition disabled (q:option Store.t) :=
 match q with None=>True | Some x=>active x 76030%num = true \/ is_zero (Store.acc 79007%num x) = true end.
Definition unrelated y := active y 11610%num = false \/
 (forall f, group f (opcode (Store.acc 19145%num y)) = false).
Definition other q y n :=
 (disabled q /\ unrelated y) \/ exists x f,
 q=Some x /\ fetched f y /\ Store.acc 78886%num x=Store.acc 19671%num y /\
 size (Store.acc 79007%num x) = 1 /\ size (Store.acc 78886%num x) = 12 /\ hit y n=false.
Lemma blocked q w n : disabled q -> previous q (fun s=>port s w n)=None.
Proof.
 destruct q as [x|];last reflexivity. change (disabled (Some x) -> port x w n=None).
 case=>[R|Z].
 - by rewrite /port R.
 - rewrite /port (CSRPortActivity.CSRPortActivity.disabled _ _ Z). by case:(active x 76030%num).
Qed.
Lemma apart y n : unrelated y -> reference y n=None.
Proof.
 case=>[No|N];first exact (off _ _ No).
 rewrite /reference /dispatch (N RW) (N RS) (N RC) (N RWI) (N RSI) (N RCI).
 by case:(active y 11610%num).
Qed.
Lemma away q y w n : code w n -> other q y n ->
 previous q (fun s=>port s w n)=reference y n.
Proof.
 move=> C [[D N]|[x [f [-> [[Live Decode] [Addr [W [A Miss]]]]]]]].
 - by rewrite (blocked _ _ _ D) (apart _ _ N).
 - rewrite (route _ _ _ Live Decode) /accepted /previous (choose_port _ _ _ _ C W A Addr).
   by rewrite Miss !andbF.
Qed.
Definition generic (s:Store.t) (n:nat) : option CSRPortALU.CSRPortALU.request :=
 let e41454 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 n)))) (Some (op0 s)) None in
 let e41453 := branch (active s (30706%num)) e41454 None in
 let e41452 := branch (active s (30666%num)) e41453 None in
 let e41446 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41452 None in
 let e41450 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 n)))) (Some (op1 s)) e41446 in
 let e41449 := branch (active s (28545%num)) e41450 e41446 in
 let e41448 := branch (active s (28538%num)) e41449 e41446 in
 let e41447 := branch (active s (28500%num)) e41448 e41446 in
 let e41440 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41447 e41446 in
 let e41444 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 n)))) (Some (op2 s)) e41440 in
 let e41443 := branch (active s (26375%num)) e41444 e41440 in
 let e41442 := branch (active s (26368%num)) e41443 e41440 in
 let e41441 := branch (active s (26329%num)) e41442 e41440 in
 let e41435 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41441 e41440 in
 let e41438 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 n)))) (Some (op3 s)) e41435 in
 let e41437 := branch (active s (24168%num)) e41438 e41435 in
 let e41436 := branch (active s (24129%num)) e41437 e41435 in
 let e41429 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41436 e41435 in
 let e41433 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 n)))) (Some (op4 s)) e41429 in
 let e41432 := branch (active s (22008%num)) e41433 e41429 in
 let e41431 := branch (active s (22003%num)) e41432 e41429 in
 let e41430 := branch (active s (21965%num)) e41431 e41429 in
 let e41423 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41430 e41429 in
 let e41427 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 n)))) (Some (op5 s)) e41423 in
 let e41426 := branch (active s (19676%num)) e41427 e41423 in
 let e41425 := branch (active s (19670%num)) e41426 e41423 in
 let e41424 := branch (active s (19631%num)) e41425 e41423 in
 let e41422 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41424 e41423 in
 let e41421 := branch (active s (11610%num)) e41422 None in
 e41421.
Lemma shared y n : reference y n=generic y n.
Proof. reflexivity. Qed.
Theorem omit q y w n v : code w n -> other q y n ->
 corresponds q v (fun s=>port s w n) (generic y n).
Proof. move=> C O. left. exact (Logic.eq_trans (away _ _ _ _ C O) (shared _ _)). Qed.
Print Assumptions omit.
End CSRPortPlainOther.
