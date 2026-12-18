From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import CSRPortWritePolicy CSRPortTransaction CSRPortIssueEnable CSRPortOpcode
 CSRPortDecode CSRPortALU CSRPortData CSRPortIntent CSRPortSilent CSRPortRelaxed CSRPortRequestsPlain DUTAdd64Cone.
From NutUpdated Require Import CSRPortPlainOther.
From NutUpdated Require Import CSRPortAddr CSRPortConfig.
Module CSRPortQuietSlots.
Import CSRPortPlainOther.CSRPortPlainOther.
Import CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortALU.CSRPortALU
 CSRPortRelaxed.CSRPortRelaxed CSRPortWritePolicy.CSRPortWritePolicy.
Definition quiet q y n := disabled q /\ reference y n=None.
Lemma omit q y w n v : code w n -> quiet q y n ->
 corresponds q v (fun s=>port s w n) (generic y n).
Proof.
 move=> _ [Off Idle]. left. rewrite (blocked _ _ _ Off) -(shared y n). exact (Logic.eq_sym Idle).
Qed.
Definition template (branch:bool -> option CSRPortALU.CSRPortALU.request -> option CSRPortALU.CSRPortALU.request -> option CSRPortALU.CSRPortALU.request) (s:Store.t) (n:nat) : option CSRPortALU.CSRPortALU.request :=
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
Lemma lift b q y w n v : b = CSRPortIntent.CSRPortIntent.branch ->
 code w n -> quiet q y n ->
 corresponds q v (fun s=>port s w n) (template b y n).
Proof.
 move=> -> Code Other. exact (omit _ _ _ _ _ Code Other).
Qed.
Definition ids := [::832;320;928;929;947;946;945;944;931;930;261;262].
Definition outside q y := forall n, List.In n ids -> quiet q y n.
Theorem requests q y : outside q y ->
 RequestsRelaxed.issue q y /\ RequestsAddr.issue q y /\ RequestsConfig.issue q y.
Proof.
 move=> Other. unfold RequestsRelaxed.issue,RequestsAddr.issue,RequestsConfig.issue.
 split.
 split; first exact (omit q y 10 832 76585%num ltac:(vm_compute;repeat split;reflexivity) (Other 832 ltac:(unfold ids;repeat (first [by left|right])))).
 split; first exact (omit q y 9 320 76555%num ltac:(vm_compute;repeat split;reflexivity) (Other 320 ltac:(unfold ids;repeat (first [by left|right])))).
 split; first exact (omit q y 10 928 76551%num ltac:(vm_compute;repeat split;reflexivity) (Other 928 ltac:(unfold ids;repeat (first [by left|right])))).
 exact (omit q y 10 929 76549%num ltac:(vm_compute;repeat split;reflexivity) (Other 929 ltac:(unfold ids;repeat (first [by left|right])))).
 split.
 split; first exact (lift CSRPortAddrIntent.branch q y 10 947 76537%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 947 ltac:(unfold ids;repeat (first [by left|right])))).
 split; first exact (lift CSRPortAddrIntent.branch q y 10 946 76539%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 946 ltac:(unfold ids;repeat (first [by left|right])))).
 split; first exact (lift CSRPortAddrIntent.branch q y 10 945 76541%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 945 ltac:(unfold ids;repeat (first [by left|right])))).
 exact (lift CSRPortAddrIntent.branch q y 10 944 76543%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 944 ltac:(unfold ids;repeat (first [by left|right])))).
 split; first exact (lift CSRPortConfigIntent.branch q y 10 931 76545%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 931 ltac:(unfold ids;repeat (first [by left|right])))).
 split; first exact (lift CSRPortConfigIntent.branch q y 10 930 76547%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 930 ltac:(unfold ids;repeat (first [by left|right])))).
 split; first exact (lift CSRPortConfigIntent.branch q y 9 261 76561%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 261 ltac:(unfold ids;repeat (first [by left|right])))).
 exact (lift CSRPortConfigIntent.branch q y 9 262 76565%num Logic.eq_refl ltac:(vm_compute;repeat split;reflexivity) (Other 262 ltac:(unfold ids;repeat (first [by left|right])))).
Qed.
Print Assumptions requests.
End CSRPortQuietSlots.
