From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero.

From NutUpdated Require Import CSRPortData CSRPortWriteCones.
Import CSRPortData.CSRPortData CSRPortWriteCones.CSRPortWriteCones.
Module CSRPortWrites.
(* The reference effect is selected from six masked write ports by the
   generated decode tree. None means the old register value is selected. *)
Definition reset s := active s (76030%num).
Definition cold (p:option Store.t) := match p with None => true | Some s => reset s end.
Definition issue s enable data : option bits :=
 if reset s then None else choose s enable (Some (Store.acc data s)) None.
Definition pending p enable data :=
 match p with None => None | Some s => issue s enable data end.
Definition control q p s :=
 (reset s = true -> cold p = true) /\
 (p = None -> reset s = true) /\
 (cold p = true -> cold q = true) /\ active s (10444%num) = reset s.
Definition aligns q (s:Store.t) enable data (write:option bits) :=
 pending q enable data = write.
Definition related q p (s:Store.t) v d r en data :=
 exists old, (cold q = true -> old = zeros 64) /\
 Store.acc v s = norm (resolve (pending p en data) (resolve (pending q en data) old)) /\
 Store.acc d s = norm (resolve (pending q en data) old) /\ Store.acc r s = norm old.
Lemma from_cold p en data : cold p = true -> pending p en data = None.
Proof. case: p => [s|] //=. unfold issue. by move=> ->. Qed.
Definition mscratch_write (s : Store.t) : option bits :=
 let e41454 := choose s (41420%num) (Some (Store.acc (41482%num) s)) None in
 let e41453 := choose s (30706%num) e41454 None in
 let e41452 := choose s (30666%num) e41453 None in
 let e41446 := choose s (30588%num) e41452 None in
 let e41450 := choose s (29311%num) (Some (Store.acc (41451%num) s)) e41446 in
 let e41449 := choose s (28545%num) e41450 e41446 in
 let e41448 := choose s (28538%num) e41449 e41446 in
 let e41447 := choose s (28500%num) e41448 e41446 in
 let e41440 := choose s (28418%num) e41447 e41446 in
 let e41444 := choose s (27141%num) (Some (Store.acc (41445%num) s)) e41440 in
 let e41443 := choose s (26375%num) e41444 e41440 in
 let e41442 := choose s (26368%num) e41443 e41440 in
 let e41441 := choose s (26329%num) e41442 e41440 in
 let e41435 := choose s (26247%num) e41441 e41440 in
 let e41438 := choose s (24936%num) (Some (Store.acc (41439%num) s)) e41435 in
 let e41437 := choose s (24168%num) e41438 e41435 in
 let e41436 := choose s (24129%num) e41437 e41435 in
 let e41429 := choose s (24051%num) e41436 e41435 in
 let e41433 := choose s (22774%num) (Some (Store.acc (41434%num) s)) e41429 in
 let e41432 := choose s (22008%num) e41433 e41429 in
 let e41431 := choose s (22003%num) e41432 e41429 in
 let e41430 := choose s (21965%num) e41431 e41429 in
 let e41423 := choose s (21887%num) e41430 e41429 in
 let e41427 := choose s (20442%num) (Some (Store.acc (41428%num) s)) e41423 in
 let e41426 := choose s (19676%num) e41427 e41423 in
 let e41425 := choose s (19670%num) e41426 e41423 in
 let e41424 := choose s (19631%num) e41425 e41423 in
 let e41422 := choose s (19553%num) e41424 e41423 in
 let e41421 := choose s (11610%num) e41422 None in
 e41421.
Lemma mscratch_paths choices phase te s prior recent :
 equations choices phase te s mscratch_slice -> widths te mscratch_widths ->
 TE.vtyp (76585%num) te = Fuint 64 -> TE.vtyp (76586%num) te = Fuint 64 ->
 TE.vtyp (11505%num) te = Fuint 64 ->
 related prior recent s (76585%num) (76586%num) (11505%num) (79037%num) (79036%num) ->
 aligns prior s (79037%num) (79036%num) (mscratch_write s) ->
 Store.acc (10012%num) s = [::true] /\
 wire te s (12055%num) (zeros 64) /\
 wire te s (12054%num) (Store.acc (76586%num) s) /\
 wire te s (76667%num) (choose s (79037%num) (Store.acc (79036%num) s) (Store.acc (76585%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76585 : wire te s (76585%num) (Store.acc (76585%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76586 : wire te s (76586%num) (resolve (pending prior (79037%num) (79036%num)) old) := conj Td Delay.
 have H11505 : wire te s (11505%num) old := conj Tr Ref.
 destruct T as [T9890 T].
 destruct T as [T9508 T].
 destruct T as [T8142 T].
 destruct T as [T8838 T].
 destruct T as [T76332 T].
 destruct T as [T10542 T].
 destruct T as [T12573 T].
 destruct T as [T41428 T].
 destruct T as [T41434 T].
 destruct T as [T41439 T].
 destruct T as [T41445 T].
 destruct T as [T41451 T].
 destruct T as [T41482 T].
 destruct T as [T11506 T].
 destruct T as [T10380 T].
 destruct T as [T79036 T].
 destruct E as [E76903 E].
 destruct E as [E76332 E].
 destruct E as [E8838 E].
 destruct E as [E8141 E].
 destruct E as [E8142 E].
 destruct E as [E9507 E].
 destruct E as [E9508 E].
 destruct E as [E9890 E].
 destruct E as [E41428 E].
 destruct E as [E41434 E].
 destruct E as [E41439 E].
 destruct E as [E41445 E].
 destruct E as [E41451 E].
 destruct E as [E41482 E].
 destruct E as [E11506 E].
 destruct E as [E21510 E].
 destruct E as [E41454 E].
 destruct E as [E41453 E].
 destruct E as [E41452 E].
 destruct E as [E41446 E].
 destruct E as [E41450 E].
 destruct E as [E41449 E].
 destruct E as [E41448 E].
 destruct E as [E41447 E].
 destruct E as [E41440 E].
 destruct E as [E41444 E].
 destruct E as [E41443 E].
 destruct E as [E41442 E].
 destruct E as [E41441 E].
 destruct E as [E41435 E].
 destruct E as [E41438 E].
 destruct E as [E41437 E].
 destruct E as [E41436 E].
 destruct E as [E41429 E].
 destruct E as [E41433 E].
 destruct E as [E41432 E].
 destruct E as [E41431 E].
 destruct E as [E41430 E].
 destruct E as [E41423 E].
 destruct E as [E41427 E].
 destruct E as [E41426 E].
 destruct E as [E41425 E].
 destruct E as [E41424 E].
 destruct E as [E41422 E].
 destruct E as [E41421 E].
 destruct E as [E13756 E].
 destruct E as [E12573 E].
 destruct E as [E10542 E].
 destruct E as [E10012 E].
 destruct E as [E13470 E].
 destruct E as [E13469 E].
 destruct E as [E12055 E].
 destruct E as [E10380 E].
 destruct E as [E12054 E].
 destruct E as [E79036 E].
 destruct E as [E76667 E].
 have H76903 := alias choices phase te s (76903%num) (76586%num) _ E76903 H76586.
 have H76332 := connect choices phase te s (76332%num) (76903%num) _ E76332 T76332 H76903.
 have H8838 := connect choices phase te s (8838%num) (76332%num) _ E8838 T8838 H76332.
 have H8141 := alias choices phase te s (8141%num) (8838%num) _ E8141 H8838.
 have H8142 := connect choices phase te s (8142%num) (8141%num) _ E8142 T8142 H8141.
 have H9507 := alias choices phase te s (9507%num) (8142%num) _ E9507 H8142.
 have H9508 := connect choices phase te s (9508%num) (9507%num) _ E9508 T9508 H9507.
 have H9890 := connect choices phase te s (9890%num) (9508%num) _ E9890 T9890 H9508.
 have H41428 := leaf choices phase te s (41428%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41476%num)) (@Eref VarOrder.T (41475%num))) E41428 T41428.
 have H41434 := leaf choices phase te s (41434%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41471%num)) (@Eref VarOrder.T (41470%num))) E41434 T41434.
 have H41439 := leaf choices phase te s (41439%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41466%num)) (@Eref VarOrder.T (41465%num))) E41439 T41439.
 have H41445 := leaf choices phase te s (41445%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41461%num)) (@Eref VarOrder.T (41460%num))) E41445 T41445.
 have H41451 := leaf choices phase te s (41451%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41456%num)) (@Eref VarOrder.T (41455%num))) E41451 T41451.
 have H41482 := leaf choices phase te s (41482%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41484%num)) (@Eref VarOrder.T (41483%num))) E41482 T41482.
 have H11506 := connect choices phase te s (11506%num) (11505%num) _ E11506 T11506 H11505.
 have H21510 := alias choices phase te s (21510%num) (11506%num) _ E21510 H11506.
 pose e41454 := choose s (41420%num) (Some (Store.acc (41482%num) s)) None.
 have H41454 := branch choices phase te s (41454%num) (41420%num) (41482%num) (21510%num) (Some (Store.acc (41482%num) s)) None old E41454 H41482 H21510.
 pose e41453 := choose s (30706%num) e41454 None.
 have H41453 := branch choices phase te s (41453%num) (30706%num) (41454%num) (21510%num) e41454 None old E41453 H41454 H21510.
 pose e41452 := choose s (30666%num) e41453 None.
 have H41452 := branch choices phase te s (41452%num) (30666%num) (41453%num) (21510%num) e41453 None old E41452 H41453 H21510.
 pose e41446 := choose s (30588%num) e41452 None.
 have H41446 := branch choices phase te s (41446%num) (30588%num) (41452%num) (21510%num) e41452 None old E41446 H41452 H21510.
 pose e41450 := choose s (29311%num) (Some (Store.acc (41451%num) s)) e41446.
 have H41450 := branch choices phase te s (41450%num) (29311%num) (41451%num) (41446%num) (Some (Store.acc (41451%num) s)) e41446 old E41450 H41451 H41446.
 pose e41449 := choose s (28545%num) e41450 e41446.
 have H41449 := branch choices phase te s (41449%num) (28545%num) (41450%num) (41446%num) e41450 e41446 old E41449 H41450 H41446.
 pose e41448 := choose s (28538%num) e41449 e41446.
 have H41448 := branch choices phase te s (41448%num) (28538%num) (41449%num) (41446%num) e41449 e41446 old E41448 H41449 H41446.
 pose e41447 := choose s (28500%num) e41448 e41446.
 have H41447 := branch choices phase te s (41447%num) (28500%num) (41448%num) (41446%num) e41448 e41446 old E41447 H41448 H41446.
 pose e41440 := choose s (28418%num) e41447 e41446.
 have H41440 := branch choices phase te s (41440%num) (28418%num) (41447%num) (41446%num) e41447 e41446 old E41440 H41447 H41446.
 pose e41444 := choose s (27141%num) (Some (Store.acc (41445%num) s)) e41440.
 have H41444 := branch choices phase te s (41444%num) (27141%num) (41445%num) (41440%num) (Some (Store.acc (41445%num) s)) e41440 old E41444 H41445 H41440.
 pose e41443 := choose s (26375%num) e41444 e41440.
 have H41443 := branch choices phase te s (41443%num) (26375%num) (41444%num) (41440%num) e41444 e41440 old E41443 H41444 H41440.
 pose e41442 := choose s (26368%num) e41443 e41440.
 have H41442 := branch choices phase te s (41442%num) (26368%num) (41443%num) (41440%num) e41443 e41440 old E41442 H41443 H41440.
 pose e41441 := choose s (26329%num) e41442 e41440.
 have H41441 := branch choices phase te s (41441%num) (26329%num) (41442%num) (41440%num) e41442 e41440 old E41441 H41442 H41440.
 pose e41435 := choose s (26247%num) e41441 e41440.
 have H41435 := branch choices phase te s (41435%num) (26247%num) (41441%num) (41440%num) e41441 e41440 old E41435 H41441 H41440.
 pose e41438 := choose s (24936%num) (Some (Store.acc (41439%num) s)) e41435.
 have H41438 := branch choices phase te s (41438%num) (24936%num) (41439%num) (41435%num) (Some (Store.acc (41439%num) s)) e41435 old E41438 H41439 H41435.
 pose e41437 := choose s (24168%num) e41438 e41435.
 have H41437 := branch choices phase te s (41437%num) (24168%num) (41438%num) (41435%num) e41438 e41435 old E41437 H41438 H41435.
 pose e41436 := choose s (24129%num) e41437 e41435.
 have H41436 := branch choices phase te s (41436%num) (24129%num) (41437%num) (41435%num) e41437 e41435 old E41436 H41437 H41435.
 pose e41429 := choose s (24051%num) e41436 e41435.
 have H41429 := branch choices phase te s (41429%num) (24051%num) (41436%num) (41435%num) e41436 e41435 old E41429 H41436 H41435.
 pose e41433 := choose s (22774%num) (Some (Store.acc (41434%num) s)) e41429.
 have H41433 := branch choices phase te s (41433%num) (22774%num) (41434%num) (41429%num) (Some (Store.acc (41434%num) s)) e41429 old E41433 H41434 H41429.
 pose e41432 := choose s (22008%num) e41433 e41429.
 have H41432 := branch choices phase te s (41432%num) (22008%num) (41433%num) (41429%num) e41433 e41429 old E41432 H41433 H41429.
 pose e41431 := choose s (22003%num) e41432 e41429.
 have H41431 := branch choices phase te s (41431%num) (22003%num) (41432%num) (41429%num) e41432 e41429 old E41431 H41432 H41429.
 pose e41430 := choose s (21965%num) e41431 e41429.
 have H41430 := branch choices phase te s (41430%num) (21965%num) (41431%num) (41429%num) e41431 e41429 old E41430 H41431 H41429.
 pose e41423 := choose s (21887%num) e41430 e41429.
 have H41423 := branch choices phase te s (41423%num) (21887%num) (41430%num) (41429%num) e41430 e41429 old E41423 H41430 H41429.
 pose e41427 := choose s (20442%num) (Some (Store.acc (41428%num) s)) e41423.
 have H41427 := branch choices phase te s (41427%num) (20442%num) (41428%num) (41423%num) (Some (Store.acc (41428%num) s)) e41423 old E41427 H41428 H41423.
 pose e41426 := choose s (19676%num) e41427 e41423.
 have H41426 := branch choices phase te s (41426%num) (19676%num) (41427%num) (41423%num) e41427 e41423 old E41426 H41427 H41423.
 pose e41425 := choose s (19670%num) e41426 e41423.
 have H41425 := branch choices phase te s (41425%num) (19670%num) (41426%num) (41423%num) e41426 e41423 old E41425 H41426 H41423.
 pose e41424 := choose s (19631%num) e41425 e41423.
 have H41424 := branch choices phase te s (41424%num) (19631%num) (41425%num) (41423%num) e41425 e41423 old E41424 H41425 H41423.
 pose e41422 := choose s (19553%num) e41424 e41423.
 have H41422 := branch choices phase te s (41422%num) (19553%num) (41424%num) (41423%num) e41424 e41423 old E41422 H41424 H41423.
 pose e41421 := choose s (11610%num) e41422 None.
 have H41421 := branch choices phase te s (41421%num) (11610%num) (41422%num) (21510%num) e41422 None old E41421 H41422 H21510.
 change (wire te s (41421%num) (resolve (mscratch_write s) old)) in H41421.
 rewrite -Match in H41421.
 have H13756 := alias choices phase te s (13756%num) (41421%num) _ E13756 H41421.
 have H12573 := connect choices phase te s (12573%num) (13756%num) _ E12573 T12573 H13756.
 have H10542 := connect choices phase te s (10542%num) (12573%num) _ E10542 T10542 H12573.
 have H10012 := compare choices phase te s (10012%num) (9890%num) (10542%num) _ _ E10012 H9890 H10542 Logic.eq_refl.
 have H13470 : wire te s (13470%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13470%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13470 Logic.eq_refl.
 have H13469 := alias choices phase te s (13469%num) (13470%num) _ E13469 H13470.
 have H12055 := alias choices phase te s (12055%num) (13469%num) _ E12055 H13469.
 have H10380 := connect choices phase te s (10380%num) (9890%num) _ E10380 T10380 H9890.
 have H12054 := select choices phase te s (12054%num) (10430%num) (10380%num) (12573%num) _ _ E12054 H10380 H12573.
 have H79036 := leaf choices phase te s (79036%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79039%num)) (@Eref VarOrder.T (79038%num))) E79036 T79036.
 have H76667 := select choices phase te s (76667%num) (79037%num) (79036%num) (76585%num) _ _ E76667 H79036 H76585.
 split; first exact H10012. split; first exact H12055. split; last exact H76667.
 destruct H12054 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition sscratch_write (s : Store.t) : option bits :=
 let e31227 := choose s (31193%num) (Some (Store.acc (31255%num) s)) None in
 let e31226 := choose s (30706%num) e31227 None in
 let e31225 := choose s (30666%num) e31226 None in
 let e31219 := choose s (30588%num) e31225 None in
 let e31223 := choose s (28586%num) (Some (Store.acc (31224%num) s)) e31219 in
 let e31222 := choose s (28545%num) e31223 e31219 in
 let e31221 := choose s (28538%num) e31222 e31219 in
 let e31220 := choose s (28500%num) e31221 e31219 in
 let e31213 := choose s (28418%num) e31220 e31219 in
 let e31217 := choose s (26416%num) (Some (Store.acc (31218%num) s)) e31213 in
 let e31216 := choose s (26375%num) e31217 e31213 in
 let e31215 := choose s (26368%num) e31216 e31213 in
 let e31214 := choose s (26329%num) e31215 e31213 in
 let e31208 := choose s (26247%num) e31214 e31213 in
 let e31211 := choose s (24211%num) (Some (Store.acc (31212%num) s)) e31208 in
 let e31210 := choose s (24168%num) e31211 e31208 in
 let e31209 := choose s (24129%num) e31210 e31208 in
 let e31202 := choose s (24051%num) e31209 e31208 in
 let e31206 := choose s (22049%num) (Some (Store.acc (31207%num) s)) e31202 in
 let e31205 := choose s (22008%num) e31206 e31202 in
 let e31204 := choose s (22003%num) e31205 e31202 in
 let e31203 := choose s (21965%num) e31204 e31202 in
 let e31196 := choose s (21887%num) e31203 e31202 in
 let e31200 := choose s (19717%num) (Some (Store.acc (31201%num) s)) e31196 in
 let e31199 := choose s (19676%num) e31200 e31196 in
 let e31198 := choose s (19670%num) e31199 e31196 in
 let e31197 := choose s (19631%num) e31198 e31196 in
 let e31195 := choose s (19553%num) e31197 e31196 in
 let e31194 := choose s (11610%num) e31195 None in
 e31194.
Lemma sscratch_paths choices phase te s prior recent :
 equations choices phase te s sscratch_slice -> widths te sscratch_widths ->
 TE.vtyp (76555%num) te = Fuint 64 -> TE.vtyp (76556%num) te = Fuint 64 ->
 TE.vtyp (11077%num) te = Fuint 64 ->
 related prior recent s (76555%num) (76556%num) (11077%num) (79202%num) (79201%num) ->
 aligns prior s (79202%num) (79201%num) (sscratch_write s) ->
 Store.acc (9976%num) s = [::true] /\
 wire te s (11627%num) (zeros 64) /\
 wire te s (11626%num) (Store.acc (76556%num) s) /\
 wire te s (76653%num) (choose s (79202%num) (Store.acc (79201%num) s) (Store.acc (76555%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76555 : wire te s (76555%num) (Store.acc (76555%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76556 : wire te s (76556%num) (resolve (pending prior (79202%num) (79201%num)) old) := conj Td Delay.
 have H11077 : wire te s (11077%num) old := conj Tr Ref.
 destruct T as [T9676 T].
 destruct T as [T9080 T].
 destruct T as [T7714 T].
 destruct T as [T8624 T].
 destruct T as [T76118 T].
 destruct T as [T10490 T].
 destruct T as [T12160 T].
 destruct T as [T31201 T].
 destruct T as [T31207 T].
 destruct T as [T31212 T].
 destruct T as [T31218 T].
 destruct T as [T31224 T].
 destruct T as [T31255 T].
 destruct T as [T11078 T].
 destruct T as [T10166 T].
 destruct T as [T79201 T].
 destruct E as [E76689 E].
 destruct E as [E76118 E].
 destruct E as [E8624 E].
 destruct E as [E7713 E].
 destruct E as [E7714 E].
 destruct E as [E9079 E].
 destruct E as [E9080 E].
 destruct E as [E9676 E].
 destruct E as [E31201 E].
 destruct E as [E31207 E].
 destruct E as [E31212 E].
 destruct E as [E31218 E].
 destruct E as [E31224 E].
 destruct E as [E31255 E].
 destruct E as [E11078 E].
 destruct E as [E21044 E].
 destruct E as [E31227 E].
 destruct E as [E31226 E].
 destruct E as [E31225 E].
 destruct E as [E31219 E].
 destruct E as [E31223 E].
 destruct E as [E31222 E].
 destruct E as [E31221 E].
 destruct E as [E31220 E].
 destruct E as [E31213 E].
 destruct E as [E31217 E].
 destruct E as [E31216 E].
 destruct E as [E31215 E].
 destruct E as [E31214 E].
 destruct E as [E31208 E].
 destruct E as [E31211 E].
 destruct E as [E31210 E].
 destruct E as [E31209 E].
 destruct E as [E31202 E].
 destruct E as [E31206 E].
 destruct E as [E31205 E].
 destruct E as [E31204 E].
 destruct E as [E31203 E].
 destruct E as [E31196 E].
 destruct E as [E31200 E].
 destruct E as [E31199 E].
 destruct E as [E31198 E].
 destruct E as [E31197 E].
 destruct E as [E31195 E].
 destruct E as [E31194 E].
 destruct E as [E13542 E].
 destruct E as [E12160 E].
 destruct E as [E10490 E].
 destruct E as [E9976 E].
 destruct E as [E13042 E].
 destruct E as [E13041 E].
 destruct E as [E11627 E].
 destruct E as [E10166 E].
 destruct E as [E11626 E].
 destruct E as [E79201 E].
 destruct E as [E76653 E].
 have H76689 := alias choices phase te s (76689%num) (76556%num) _ E76689 H76556.
 have H76118 := connect choices phase te s (76118%num) (76689%num) _ E76118 T76118 H76689.
 have H8624 := connect choices phase te s (8624%num) (76118%num) _ E8624 T8624 H76118.
 have H7713 := alias choices phase te s (7713%num) (8624%num) _ E7713 H8624.
 have H7714 := connect choices phase te s (7714%num) (7713%num) _ E7714 T7714 H7713.
 have H9079 := alias choices phase te s (9079%num) (7714%num) _ E9079 H7714.
 have H9080 := connect choices phase te s (9080%num) (9079%num) _ E9080 T9080 H9079.
 have H9676 := connect choices phase te s (9676%num) (9080%num) _ E9676 T9676 H9080.
 have H31201 := leaf choices phase te s (31201%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31249%num)) (@Eref VarOrder.T (31248%num))) E31201 T31201.
 have H31207 := leaf choices phase te s (31207%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31244%num)) (@Eref VarOrder.T (31243%num))) E31207 T31207.
 have H31212 := leaf choices phase te s (31212%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31239%num)) (@Eref VarOrder.T (31238%num))) E31212 T31212.
 have H31218 := leaf choices phase te s (31218%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31234%num)) (@Eref VarOrder.T (31233%num))) E31218 T31218.
 have H31224 := leaf choices phase te s (31224%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31229%num)) (@Eref VarOrder.T (31228%num))) E31224 T31224.
 have H31255 := leaf choices phase te s (31255%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31257%num)) (@Eref VarOrder.T (31256%num))) E31255 T31255.
 have H11078 := connect choices phase te s (11078%num) (11077%num) _ E11078 T11078 H11077.
 have H21044 := alias choices phase te s (21044%num) (11078%num) _ E21044 H11078.
 pose e31227 := choose s (31193%num) (Some (Store.acc (31255%num) s)) None.
 have H31227 := branch choices phase te s (31227%num) (31193%num) (31255%num) (21044%num) (Some (Store.acc (31255%num) s)) None old E31227 H31255 H21044.
 pose e31226 := choose s (30706%num) e31227 None.
 have H31226 := branch choices phase te s (31226%num) (30706%num) (31227%num) (21044%num) e31227 None old E31226 H31227 H21044.
 pose e31225 := choose s (30666%num) e31226 None.
 have H31225 := branch choices phase te s (31225%num) (30666%num) (31226%num) (21044%num) e31226 None old E31225 H31226 H21044.
 pose e31219 := choose s (30588%num) e31225 None.
 have H31219 := branch choices phase te s (31219%num) (30588%num) (31225%num) (21044%num) e31225 None old E31219 H31225 H21044.
 pose e31223 := choose s (28586%num) (Some (Store.acc (31224%num) s)) e31219.
 have H31223 := branch choices phase te s (31223%num) (28586%num) (31224%num) (31219%num) (Some (Store.acc (31224%num) s)) e31219 old E31223 H31224 H31219.
 pose e31222 := choose s (28545%num) e31223 e31219.
 have H31222 := branch choices phase te s (31222%num) (28545%num) (31223%num) (31219%num) e31223 e31219 old E31222 H31223 H31219.
 pose e31221 := choose s (28538%num) e31222 e31219.
 have H31221 := branch choices phase te s (31221%num) (28538%num) (31222%num) (31219%num) e31222 e31219 old E31221 H31222 H31219.
 pose e31220 := choose s (28500%num) e31221 e31219.
 have H31220 := branch choices phase te s (31220%num) (28500%num) (31221%num) (31219%num) e31221 e31219 old E31220 H31221 H31219.
 pose e31213 := choose s (28418%num) e31220 e31219.
 have H31213 := branch choices phase te s (31213%num) (28418%num) (31220%num) (31219%num) e31220 e31219 old E31213 H31220 H31219.
 pose e31217 := choose s (26416%num) (Some (Store.acc (31218%num) s)) e31213.
 have H31217 := branch choices phase te s (31217%num) (26416%num) (31218%num) (31213%num) (Some (Store.acc (31218%num) s)) e31213 old E31217 H31218 H31213.
 pose e31216 := choose s (26375%num) e31217 e31213.
 have H31216 := branch choices phase te s (31216%num) (26375%num) (31217%num) (31213%num) e31217 e31213 old E31216 H31217 H31213.
 pose e31215 := choose s (26368%num) e31216 e31213.
 have H31215 := branch choices phase te s (31215%num) (26368%num) (31216%num) (31213%num) e31216 e31213 old E31215 H31216 H31213.
 pose e31214 := choose s (26329%num) e31215 e31213.
 have H31214 := branch choices phase te s (31214%num) (26329%num) (31215%num) (31213%num) e31215 e31213 old E31214 H31215 H31213.
 pose e31208 := choose s (26247%num) e31214 e31213.
 have H31208 := branch choices phase te s (31208%num) (26247%num) (31214%num) (31213%num) e31214 e31213 old E31208 H31214 H31213.
 pose e31211 := choose s (24211%num) (Some (Store.acc (31212%num) s)) e31208.
 have H31211 := branch choices phase te s (31211%num) (24211%num) (31212%num) (31208%num) (Some (Store.acc (31212%num) s)) e31208 old E31211 H31212 H31208.
 pose e31210 := choose s (24168%num) e31211 e31208.
 have H31210 := branch choices phase te s (31210%num) (24168%num) (31211%num) (31208%num) e31211 e31208 old E31210 H31211 H31208.
 pose e31209 := choose s (24129%num) e31210 e31208.
 have H31209 := branch choices phase te s (31209%num) (24129%num) (31210%num) (31208%num) e31210 e31208 old E31209 H31210 H31208.
 pose e31202 := choose s (24051%num) e31209 e31208.
 have H31202 := branch choices phase te s (31202%num) (24051%num) (31209%num) (31208%num) e31209 e31208 old E31202 H31209 H31208.
 pose e31206 := choose s (22049%num) (Some (Store.acc (31207%num) s)) e31202.
 have H31206 := branch choices phase te s (31206%num) (22049%num) (31207%num) (31202%num) (Some (Store.acc (31207%num) s)) e31202 old E31206 H31207 H31202.
 pose e31205 := choose s (22008%num) e31206 e31202.
 have H31205 := branch choices phase te s (31205%num) (22008%num) (31206%num) (31202%num) e31206 e31202 old E31205 H31206 H31202.
 pose e31204 := choose s (22003%num) e31205 e31202.
 have H31204 := branch choices phase te s (31204%num) (22003%num) (31205%num) (31202%num) e31205 e31202 old E31204 H31205 H31202.
 pose e31203 := choose s (21965%num) e31204 e31202.
 have H31203 := branch choices phase te s (31203%num) (21965%num) (31204%num) (31202%num) e31204 e31202 old E31203 H31204 H31202.
 pose e31196 := choose s (21887%num) e31203 e31202.
 have H31196 := branch choices phase te s (31196%num) (21887%num) (31203%num) (31202%num) e31203 e31202 old E31196 H31203 H31202.
 pose e31200 := choose s (19717%num) (Some (Store.acc (31201%num) s)) e31196.
 have H31200 := branch choices phase te s (31200%num) (19717%num) (31201%num) (31196%num) (Some (Store.acc (31201%num) s)) e31196 old E31200 H31201 H31196.
 pose e31199 := choose s (19676%num) e31200 e31196.
 have H31199 := branch choices phase te s (31199%num) (19676%num) (31200%num) (31196%num) e31200 e31196 old E31199 H31200 H31196.
 pose e31198 := choose s (19670%num) e31199 e31196.
 have H31198 := branch choices phase te s (31198%num) (19670%num) (31199%num) (31196%num) e31199 e31196 old E31198 H31199 H31196.
 pose e31197 := choose s (19631%num) e31198 e31196.
 have H31197 := branch choices phase te s (31197%num) (19631%num) (31198%num) (31196%num) e31198 e31196 old E31197 H31198 H31196.
 pose e31195 := choose s (19553%num) e31197 e31196.
 have H31195 := branch choices phase te s (31195%num) (19553%num) (31197%num) (31196%num) e31197 e31196 old E31195 H31197 H31196.
 pose e31194 := choose s (11610%num) e31195 None.
 have H31194 := branch choices phase te s (31194%num) (11610%num) (31195%num) (21044%num) e31195 None old E31194 H31195 H21044.
 change (wire te s (31194%num) (resolve (sscratch_write s) old)) in H31194.
 rewrite -Match in H31194.
 have H13542 := alias choices phase te s (13542%num) (31194%num) _ E13542 H31194.
 have H12160 := connect choices phase te s (12160%num) (13542%num) _ E12160 T12160 H13542.
 have H10490 := connect choices phase te s (10490%num) (12160%num) _ E10490 T10490 H12160.
 have H9976 := compare choices phase te s (9976%num) (9676%num) (10490%num) _ _ E9976 H9676 H10490 Logic.eq_refl.
 have H13042 : wire te s (13042%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13042%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13042 Logic.eq_refl.
 have H13041 := alias choices phase te s (13041%num) (13042%num) _ E13041 H13042.
 have H11627 := alias choices phase te s (11627%num) (13041%num) _ E11627 H13041.
 have H10166 := connect choices phase te s (10166%num) (9676%num) _ E10166 T10166 H9676.
 have H11626 := select choices phase te s (11626%num) (10430%num) (10166%num) (12160%num) _ _ E11626 H10166 H12160.
 have H79201 := leaf choices phase te s (79201%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79204%num)) (@Eref VarOrder.T (79203%num))) E79201 T79201.
 have H76653 := select choices phase te s (76653%num) (79202%num) (79201%num) (76555%num) _ _ E76653 H79201 H76555.
 split; first exact H9976. split; first exact H11627. split; last exact H76653.
 destruct H11626 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition pmpcfg0_write (s : Store.t) : option bits :=
 let e37351 := choose s (37317%num) (Some (Store.acc (37379%num) s)) None in
 let e37350 := choose s (30706%num) e37351 None in
 let e37349 := choose s (30666%num) e37350 None in
 let e37343 := choose s (30588%num) e37349 None in
 let e37347 := choose s (29034%num) (Some (Store.acc (37348%num) s)) e37343 in
 let e37346 := choose s (28545%num) e37347 e37343 in
 let e37345 := choose s (28538%num) e37346 e37343 in
 let e37344 := choose s (28500%num) e37345 e37343 in
 let e37337 := choose s (28418%num) e37344 e37343 in
 let e37341 := choose s (26864%num) (Some (Store.acc (37342%num) s)) e37337 in
 let e37340 := choose s (26375%num) e37341 e37337 in
 let e37339 := choose s (26368%num) e37340 e37337 in
 let e37338 := choose s (26329%num) e37339 e37337 in
 let e37332 := choose s (26247%num) e37338 e37337 in
 let e37335 := choose s (24659%num) (Some (Store.acc (37336%num) s)) e37332 in
 let e37334 := choose s (24168%num) e37335 e37332 in
 let e37333 := choose s (24129%num) e37334 e37332 in
 let e37326 := choose s (24051%num) e37333 e37332 in
 let e37330 := choose s (22497%num) (Some (Store.acc (37331%num) s)) e37326 in
 let e37329 := choose s (22008%num) e37330 e37326 in
 let e37328 := choose s (22003%num) e37329 e37326 in
 let e37327 := choose s (21965%num) e37328 e37326 in
 let e37320 := choose s (21887%num) e37327 e37326 in
 let e37324 := choose s (20165%num) (Some (Store.acc (37325%num) s)) e37320 in
 let e37323 := choose s (19676%num) e37324 e37320 in
 let e37322 := choose s (19670%num) e37323 e37320 in
 let e37321 := choose s (19631%num) e37322 e37320 in
 let e37319 := choose s (19553%num) e37321 e37320 in
 let e37318 := choose s (11610%num) e37319 None in
 e37318.
Lemma pmpcfg0_paths choices phase te s prior recent :
 equations choices phase te s pmpcfg0_slice -> widths te pmpcfg0_widths ->
 TE.vtyp (76551%num) te = Fuint 64 -> TE.vtyp (76552%num) te = Fuint 64 ->
 TE.vtyp (11487%num) te = Fuint 64 ->
 related prior recent s (76551%num) (76552%num) (11487%num) (79009%num) (79008%num) ->
 aligns prior s (79009%num) (79008%num) (pmpcfg0_write s) ->
 Store.acc (9972%num) s = [::true] /\
 wire te s (12037%num) (zeros 64) /\
 wire te s (12036%num) (Store.acc (76552%num) s) /\
 wire te s (76666%num) (choose s (79009%num) (Store.acc (79008%num) s) (Store.acc (76551%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76551 : wire te s (76551%num) (Store.acc (76551%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76552 : wire te s (76552%num) (resolve (pending prior (79009%num) (79008%num)) old) := conj Td Delay.
 have H11487 : wire te s (11487%num) old := conj Tr Ref.
 destruct T as [T9881 T].
 destruct T as [T9490 T].
 destruct T as [T8124 T].
 destruct T as [T8829 T].
 destruct T as [T76323 T].
 destruct T as [T10484 T].
 destruct T as [T12560 T].
 destruct T as [T37325 T].
 destruct T as [T37331 T].
 destruct T as [T37336 T].
 destruct T as [T37342 T].
 destruct T as [T37348 T].
 destruct T as [T37379 T].
 destruct T as [T11488 T].
 destruct T as [T10371 T].
 destruct T as [T79008 T].
 destruct E as [E76894 E].
 destruct E as [E76323 E].
 destruct E as [E8829 E].
 destruct E as [E8123 E].
 destruct E as [E8124 E].
 destruct E as [E9489 E].
 destruct E as [E9490 E].
 destruct E as [E9881 E].
 destruct E as [E37325 E].
 destruct E as [E37331 E].
 destruct E as [E37336 E].
 destruct E as [E37342 E].
 destruct E as [E37348 E].
 destruct E as [E37379 E].
 destruct E as [E11488 E].
 destruct E as [E21313 E].
 destruct E as [E37351 E].
 destruct E as [E37350 E].
 destruct E as [E37349 E].
 destruct E as [E37343 E].
 destruct E as [E37347 E].
 destruct E as [E37346 E].
 destruct E as [E37345 E].
 destruct E as [E37344 E].
 destruct E as [E37337 E].
 destruct E as [E37341 E].
 destruct E as [E37340 E].
 destruct E as [E37339 E].
 destruct E as [E37338 E].
 destruct E as [E37332 E].
 destruct E as [E37335 E].
 destruct E as [E37334 E].
 destruct E as [E37333 E].
 destruct E as [E37326 E].
 destruct E as [E37330 E].
 destruct E as [E37329 E].
 destruct E as [E37328 E].
 destruct E as [E37327 E].
 destruct E as [E37320 E].
 destruct E as [E37324 E].
 destruct E as [E37323 E].
 destruct E as [E37322 E].
 destruct E as [E37321 E].
 destruct E as [E37319 E].
 destruct E as [E37318 E].
 destruct E as [E13747 E].
 destruct E as [E12560 E].
 destruct E as [E10484 E].
 destruct E as [E9972 E].
 destruct E as [E13452 E].
 destruct E as [E13451 E].
 destruct E as [E12037 E].
 destruct E as [E10371 E].
 destruct E as [E12036 E].
 destruct E as [E79008 E].
 destruct E as [E76666 E].
 have H76894 := alias choices phase te s (76894%num) (76552%num) _ E76894 H76552.
 have H76323 := connect choices phase te s (76323%num) (76894%num) _ E76323 T76323 H76894.
 have H8829 := connect choices phase te s (8829%num) (76323%num) _ E8829 T8829 H76323.
 have H8123 := alias choices phase te s (8123%num) (8829%num) _ E8123 H8829.
 have H8124 := connect choices phase te s (8124%num) (8123%num) _ E8124 T8124 H8123.
 have H9489 := alias choices phase te s (9489%num) (8124%num) _ E9489 H8124.
 have H9490 := connect choices phase te s (9490%num) (9489%num) _ E9490 T9490 H9489.
 have H9881 := connect choices phase te s (9881%num) (9490%num) _ E9881 T9881 H9490.
 have H37325 := leaf choices phase te s (37325%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37373%num)) (@Eref VarOrder.T (37372%num))) E37325 T37325.
 have H37331 := leaf choices phase te s (37331%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37368%num)) (@Eref VarOrder.T (37367%num))) E37331 T37331.
 have H37336 := leaf choices phase te s (37336%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37363%num)) (@Eref VarOrder.T (37362%num))) E37336 T37336.
 have H37342 := leaf choices phase te s (37342%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37358%num)) (@Eref VarOrder.T (37357%num))) E37342 T37342.
 have H37348 := leaf choices phase te s (37348%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37353%num)) (@Eref VarOrder.T (37352%num))) E37348 T37348.
 have H37379 := leaf choices phase te s (37379%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37381%num)) (@Eref VarOrder.T (37380%num))) E37379 T37379.
 have H11488 := connect choices phase te s (11488%num) (11487%num) _ E11488 T11488 H11487.
 have H21313 := alias choices phase te s (21313%num) (11488%num) _ E21313 H11488.
 pose e37351 := choose s (37317%num) (Some (Store.acc (37379%num) s)) None.
 have H37351 := branch choices phase te s (37351%num) (37317%num) (37379%num) (21313%num) (Some (Store.acc (37379%num) s)) None old E37351 H37379 H21313.
 pose e37350 := choose s (30706%num) e37351 None.
 have H37350 := branch choices phase te s (37350%num) (30706%num) (37351%num) (21313%num) e37351 None old E37350 H37351 H21313.
 pose e37349 := choose s (30666%num) e37350 None.
 have H37349 := branch choices phase te s (37349%num) (30666%num) (37350%num) (21313%num) e37350 None old E37349 H37350 H21313.
 pose e37343 := choose s (30588%num) e37349 None.
 have H37343 := branch choices phase te s (37343%num) (30588%num) (37349%num) (21313%num) e37349 None old E37343 H37349 H21313.
 pose e37347 := choose s (29034%num) (Some (Store.acc (37348%num) s)) e37343.
 have H37347 := branch choices phase te s (37347%num) (29034%num) (37348%num) (37343%num) (Some (Store.acc (37348%num) s)) e37343 old E37347 H37348 H37343.
 pose e37346 := choose s (28545%num) e37347 e37343.
 have H37346 := branch choices phase te s (37346%num) (28545%num) (37347%num) (37343%num) e37347 e37343 old E37346 H37347 H37343.
 pose e37345 := choose s (28538%num) e37346 e37343.
 have H37345 := branch choices phase te s (37345%num) (28538%num) (37346%num) (37343%num) e37346 e37343 old E37345 H37346 H37343.
 pose e37344 := choose s (28500%num) e37345 e37343.
 have H37344 := branch choices phase te s (37344%num) (28500%num) (37345%num) (37343%num) e37345 e37343 old E37344 H37345 H37343.
 pose e37337 := choose s (28418%num) e37344 e37343.
 have H37337 := branch choices phase te s (37337%num) (28418%num) (37344%num) (37343%num) e37344 e37343 old E37337 H37344 H37343.
 pose e37341 := choose s (26864%num) (Some (Store.acc (37342%num) s)) e37337.
 have H37341 := branch choices phase te s (37341%num) (26864%num) (37342%num) (37337%num) (Some (Store.acc (37342%num) s)) e37337 old E37341 H37342 H37337.
 pose e37340 := choose s (26375%num) e37341 e37337.
 have H37340 := branch choices phase te s (37340%num) (26375%num) (37341%num) (37337%num) e37341 e37337 old E37340 H37341 H37337.
 pose e37339 := choose s (26368%num) e37340 e37337.
 have H37339 := branch choices phase te s (37339%num) (26368%num) (37340%num) (37337%num) e37340 e37337 old E37339 H37340 H37337.
 pose e37338 := choose s (26329%num) e37339 e37337.
 have H37338 := branch choices phase te s (37338%num) (26329%num) (37339%num) (37337%num) e37339 e37337 old E37338 H37339 H37337.
 pose e37332 := choose s (26247%num) e37338 e37337.
 have H37332 := branch choices phase te s (37332%num) (26247%num) (37338%num) (37337%num) e37338 e37337 old E37332 H37338 H37337.
 pose e37335 := choose s (24659%num) (Some (Store.acc (37336%num) s)) e37332.
 have H37335 := branch choices phase te s (37335%num) (24659%num) (37336%num) (37332%num) (Some (Store.acc (37336%num) s)) e37332 old E37335 H37336 H37332.
 pose e37334 := choose s (24168%num) e37335 e37332.
 have H37334 := branch choices phase te s (37334%num) (24168%num) (37335%num) (37332%num) e37335 e37332 old E37334 H37335 H37332.
 pose e37333 := choose s (24129%num) e37334 e37332.
 have H37333 := branch choices phase te s (37333%num) (24129%num) (37334%num) (37332%num) e37334 e37332 old E37333 H37334 H37332.
 pose e37326 := choose s (24051%num) e37333 e37332.
 have H37326 := branch choices phase te s (37326%num) (24051%num) (37333%num) (37332%num) e37333 e37332 old E37326 H37333 H37332.
 pose e37330 := choose s (22497%num) (Some (Store.acc (37331%num) s)) e37326.
 have H37330 := branch choices phase te s (37330%num) (22497%num) (37331%num) (37326%num) (Some (Store.acc (37331%num) s)) e37326 old E37330 H37331 H37326.
 pose e37329 := choose s (22008%num) e37330 e37326.
 have H37329 := branch choices phase te s (37329%num) (22008%num) (37330%num) (37326%num) e37330 e37326 old E37329 H37330 H37326.
 pose e37328 := choose s (22003%num) e37329 e37326.
 have H37328 := branch choices phase te s (37328%num) (22003%num) (37329%num) (37326%num) e37329 e37326 old E37328 H37329 H37326.
 pose e37327 := choose s (21965%num) e37328 e37326.
 have H37327 := branch choices phase te s (37327%num) (21965%num) (37328%num) (37326%num) e37328 e37326 old E37327 H37328 H37326.
 pose e37320 := choose s (21887%num) e37327 e37326.
 have H37320 := branch choices phase te s (37320%num) (21887%num) (37327%num) (37326%num) e37327 e37326 old E37320 H37327 H37326.
 pose e37324 := choose s (20165%num) (Some (Store.acc (37325%num) s)) e37320.
 have H37324 := branch choices phase te s (37324%num) (20165%num) (37325%num) (37320%num) (Some (Store.acc (37325%num) s)) e37320 old E37324 H37325 H37320.
 pose e37323 := choose s (19676%num) e37324 e37320.
 have H37323 := branch choices phase te s (37323%num) (19676%num) (37324%num) (37320%num) e37324 e37320 old E37323 H37324 H37320.
 pose e37322 := choose s (19670%num) e37323 e37320.
 have H37322 := branch choices phase te s (37322%num) (19670%num) (37323%num) (37320%num) e37323 e37320 old E37322 H37323 H37320.
 pose e37321 := choose s (19631%num) e37322 e37320.
 have H37321 := branch choices phase te s (37321%num) (19631%num) (37322%num) (37320%num) e37322 e37320 old E37321 H37322 H37320.
 pose e37319 := choose s (19553%num) e37321 e37320.
 have H37319 := branch choices phase te s (37319%num) (19553%num) (37321%num) (37320%num) e37321 e37320 old E37319 H37321 H37320.
 pose e37318 := choose s (11610%num) e37319 None.
 have H37318 := branch choices phase te s (37318%num) (11610%num) (37319%num) (21313%num) e37319 None old E37318 H37319 H21313.
 change (wire te s (37318%num) (resolve (pmpcfg0_write s) old)) in H37318.
 rewrite -Match in H37318.
 have H13747 := alias choices phase te s (13747%num) (37318%num) _ E13747 H37318.
 have H12560 := connect choices phase te s (12560%num) (13747%num) _ E12560 T12560 H13747.
 have H10484 := connect choices phase te s (10484%num) (12560%num) _ E10484 T10484 H12560.
 have H9972 := compare choices phase te s (9972%num) (9881%num) (10484%num) _ _ E9972 H9881 H10484 Logic.eq_refl.
 have H13452 : wire te s (13452%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13452%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13452 Logic.eq_refl.
 have H13451 := alias choices phase te s (13451%num) (13452%num) _ E13451 H13452.
 have H12037 := alias choices phase te s (12037%num) (13451%num) _ E12037 H13451.
 have H10371 := connect choices phase te s (10371%num) (9881%num) _ E10371 T10371 H9881.
 have H12036 := select choices phase te s (12036%num) (10430%num) (10371%num) (12560%num) _ _ E12036 H10371 H12560.
 have H79008 := leaf choices phase te s (79008%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79011%num)) (@Eref VarOrder.T (79010%num))) E79008 T79008.
 have H76666 := select choices phase te s (76666%num) (79009%num) (79008%num) (76551%num) _ _ E76666 H79008 H76551.
 split; first exact H9972. split; first exact H12037. split; last exact H76666.
 destruct H12036 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition pmpcfg1_write (s : Store.t) : option bits :=
 let e37280 := choose s (37246%num) (Some (Store.acc (37308%num) s)) None in
 let e37279 := choose s (30706%num) e37280 None in
 let e37278 := choose s (30666%num) e37279 None in
 let e37272 := choose s (30588%num) e37278 None in
 let e37276 := choose s (29029%num) (Some (Store.acc (37277%num) s)) e37272 in
 let e37275 := choose s (28545%num) e37276 e37272 in
 let e37274 := choose s (28538%num) e37275 e37272 in
 let e37273 := choose s (28500%num) e37274 e37272 in
 let e37266 := choose s (28418%num) e37273 e37272 in
 let e37270 := choose s (26859%num) (Some (Store.acc (37271%num) s)) e37266 in
 let e37269 := choose s (26375%num) e37270 e37266 in
 let e37268 := choose s (26368%num) e37269 e37266 in
 let e37267 := choose s (26329%num) e37268 e37266 in
 let e37261 := choose s (26247%num) e37267 e37266 in
 let e37264 := choose s (24654%num) (Some (Store.acc (37265%num) s)) e37261 in
 let e37263 := choose s (24168%num) e37264 e37261 in
 let e37262 := choose s (24129%num) e37263 e37261 in
 let e37255 := choose s (24051%num) e37262 e37261 in
 let e37259 := choose s (22492%num) (Some (Store.acc (37260%num) s)) e37255 in
 let e37258 := choose s (22008%num) e37259 e37255 in
 let e37257 := choose s (22003%num) e37258 e37255 in
 let e37256 := choose s (21965%num) e37257 e37255 in
 let e37249 := choose s (21887%num) e37256 e37255 in
 let e37253 := choose s (20160%num) (Some (Store.acc (37254%num) s)) e37249 in
 let e37252 := choose s (19676%num) e37253 e37249 in
 let e37251 := choose s (19670%num) e37252 e37249 in
 let e37250 := choose s (19631%num) e37251 e37249 in
 let e37248 := choose s (19553%num) e37250 e37249 in
 let e37247 := choose s (11610%num) e37248 None in
 e37247.
Lemma pmpcfg1_paths choices phase te s prior recent :
 equations choices phase te s pmpcfg1_slice -> widths te pmpcfg1_widths ->
 TE.vtyp (76549%num) te = Fuint 64 -> TE.vtyp (76550%num) te = Fuint 64 ->
 TE.vtyp (11485%num) te = Fuint 64 ->
 related prior recent s (76549%num) (76550%num) (11485%num) (79044%num) (79043%num) ->
 aligns prior s (79044%num) (79043%num) (pmpcfg1_write s) ->
 Store.acc (9970%num) s = [::true] /\
 wire te s (12035%num) (zeros 64) /\
 wire te s (12034%num) (Store.acc (76550%num) s) /\
 wire te s (76665%num) (choose s (79044%num) (Store.acc (79043%num) s) (Store.acc (76549%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76549 : wire te s (76549%num) (Store.acc (76549%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76550 : wire te s (76550%num) (resolve (pending prior (79044%num) (79043%num)) old) := conj Td Delay.
 have H11485 : wire te s (11485%num) old := conj Tr Ref.
 destruct T as [T9880 T].
 destruct T as [T9488 T].
 destruct T as [T8122 T].
 destruct T as [T8828 T].
 destruct T as [T76322 T].
 destruct T as [T10481 T].
 destruct T as [T12559 T].
 destruct T as [T37254 T].
 destruct T as [T37260 T].
 destruct T as [T37265 T].
 destruct T as [T37271 T].
 destruct T as [T37277 T].
 destruct T as [T37308 T].
 destruct T as [T11486 T].
 destruct T as [T10370 T].
 destruct T as [T79043 T].
 destruct E as [E76893 E].
 destruct E as [E76322 E].
 destruct E as [E8828 E].
 destruct E as [E8121 E].
 destruct E as [E8122 E].
 destruct E as [E9487 E].
 destruct E as [E9488 E].
 destruct E as [E9880 E].
 destruct E as [E37254 E].
 destruct E as [E37260 E].
 destruct E as [E37265 E].
 destruct E as [E37271 E].
 destruct E as [E37277 E].
 destruct E as [E37308 E].
 destruct E as [E11486 E].
 destruct E as [E21310 E].
 destruct E as [E37280 E].
 destruct E as [E37279 E].
 destruct E as [E37278 E].
 destruct E as [E37272 E].
 destruct E as [E37276 E].
 destruct E as [E37275 E].
 destruct E as [E37274 E].
 destruct E as [E37273 E].
 destruct E as [E37266 E].
 destruct E as [E37270 E].
 destruct E as [E37269 E].
 destruct E as [E37268 E].
 destruct E as [E37267 E].
 destruct E as [E37261 E].
 destruct E as [E37264 E].
 destruct E as [E37263 E].
 destruct E as [E37262 E].
 destruct E as [E37255 E].
 destruct E as [E37259 E].
 destruct E as [E37258 E].
 destruct E as [E37257 E].
 destruct E as [E37256 E].
 destruct E as [E37249 E].
 destruct E as [E37253 E].
 destruct E as [E37252 E].
 destruct E as [E37251 E].
 destruct E as [E37250 E].
 destruct E as [E37248 E].
 destruct E as [E37247 E].
 destruct E as [E13746 E].
 destruct E as [E12559 E].
 destruct E as [E10481 E].
 destruct E as [E9970 E].
 destruct E as [E13450 E].
 destruct E as [E13449 E].
 destruct E as [E12035 E].
 destruct E as [E10370 E].
 destruct E as [E12034 E].
 destruct E as [E79043 E].
 destruct E as [E76665 E].
 have H76893 := alias choices phase te s (76893%num) (76550%num) _ E76893 H76550.
 have H76322 := connect choices phase te s (76322%num) (76893%num) _ E76322 T76322 H76893.
 have H8828 := connect choices phase te s (8828%num) (76322%num) _ E8828 T8828 H76322.
 have H8121 := alias choices phase te s (8121%num) (8828%num) _ E8121 H8828.
 have H8122 := connect choices phase te s (8122%num) (8121%num) _ E8122 T8122 H8121.
 have H9487 := alias choices phase te s (9487%num) (8122%num) _ E9487 H8122.
 have H9488 := connect choices phase te s (9488%num) (9487%num) _ E9488 T9488 H9487.
 have H9880 := connect choices phase te s (9880%num) (9488%num) _ E9880 T9880 H9488.
 have H37254 := leaf choices phase te s (37254%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37302%num)) (@Eref VarOrder.T (37301%num))) E37254 T37254.
 have H37260 := leaf choices phase te s (37260%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37297%num)) (@Eref VarOrder.T (37296%num))) E37260 T37260.
 have H37265 := leaf choices phase te s (37265%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37292%num)) (@Eref VarOrder.T (37291%num))) E37265 T37265.
 have H37271 := leaf choices phase te s (37271%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37287%num)) (@Eref VarOrder.T (37286%num))) E37271 T37271.
 have H37277 := leaf choices phase te s (37277%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37282%num)) (@Eref VarOrder.T (37281%num))) E37277 T37277.
 have H37308 := leaf choices phase te s (37308%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37310%num)) (@Eref VarOrder.T (37309%num))) E37308 T37308.
 have H11486 := connect choices phase te s (11486%num) (11485%num) _ E11486 T11486 H11485.
 have H21310 := alias choices phase te s (21310%num) (11486%num) _ E21310 H11486.
 pose e37280 := choose s (37246%num) (Some (Store.acc (37308%num) s)) None.
 have H37280 := branch choices phase te s (37280%num) (37246%num) (37308%num) (21310%num) (Some (Store.acc (37308%num) s)) None old E37280 H37308 H21310.
 pose e37279 := choose s (30706%num) e37280 None.
 have H37279 := branch choices phase te s (37279%num) (30706%num) (37280%num) (21310%num) e37280 None old E37279 H37280 H21310.
 pose e37278 := choose s (30666%num) e37279 None.
 have H37278 := branch choices phase te s (37278%num) (30666%num) (37279%num) (21310%num) e37279 None old E37278 H37279 H21310.
 pose e37272 := choose s (30588%num) e37278 None.
 have H37272 := branch choices phase te s (37272%num) (30588%num) (37278%num) (21310%num) e37278 None old E37272 H37278 H21310.
 pose e37276 := choose s (29029%num) (Some (Store.acc (37277%num) s)) e37272.
 have H37276 := branch choices phase te s (37276%num) (29029%num) (37277%num) (37272%num) (Some (Store.acc (37277%num) s)) e37272 old E37276 H37277 H37272.
 pose e37275 := choose s (28545%num) e37276 e37272.
 have H37275 := branch choices phase te s (37275%num) (28545%num) (37276%num) (37272%num) e37276 e37272 old E37275 H37276 H37272.
 pose e37274 := choose s (28538%num) e37275 e37272.
 have H37274 := branch choices phase te s (37274%num) (28538%num) (37275%num) (37272%num) e37275 e37272 old E37274 H37275 H37272.
 pose e37273 := choose s (28500%num) e37274 e37272.
 have H37273 := branch choices phase te s (37273%num) (28500%num) (37274%num) (37272%num) e37274 e37272 old E37273 H37274 H37272.
 pose e37266 := choose s (28418%num) e37273 e37272.
 have H37266 := branch choices phase te s (37266%num) (28418%num) (37273%num) (37272%num) e37273 e37272 old E37266 H37273 H37272.
 pose e37270 := choose s (26859%num) (Some (Store.acc (37271%num) s)) e37266.
 have H37270 := branch choices phase te s (37270%num) (26859%num) (37271%num) (37266%num) (Some (Store.acc (37271%num) s)) e37266 old E37270 H37271 H37266.
 pose e37269 := choose s (26375%num) e37270 e37266.
 have H37269 := branch choices phase te s (37269%num) (26375%num) (37270%num) (37266%num) e37270 e37266 old E37269 H37270 H37266.
 pose e37268 := choose s (26368%num) e37269 e37266.
 have H37268 := branch choices phase te s (37268%num) (26368%num) (37269%num) (37266%num) e37269 e37266 old E37268 H37269 H37266.
 pose e37267 := choose s (26329%num) e37268 e37266.
 have H37267 := branch choices phase te s (37267%num) (26329%num) (37268%num) (37266%num) e37268 e37266 old E37267 H37268 H37266.
 pose e37261 := choose s (26247%num) e37267 e37266.
 have H37261 := branch choices phase te s (37261%num) (26247%num) (37267%num) (37266%num) e37267 e37266 old E37261 H37267 H37266.
 pose e37264 := choose s (24654%num) (Some (Store.acc (37265%num) s)) e37261.
 have H37264 := branch choices phase te s (37264%num) (24654%num) (37265%num) (37261%num) (Some (Store.acc (37265%num) s)) e37261 old E37264 H37265 H37261.
 pose e37263 := choose s (24168%num) e37264 e37261.
 have H37263 := branch choices phase te s (37263%num) (24168%num) (37264%num) (37261%num) e37264 e37261 old E37263 H37264 H37261.
 pose e37262 := choose s (24129%num) e37263 e37261.
 have H37262 := branch choices phase te s (37262%num) (24129%num) (37263%num) (37261%num) e37263 e37261 old E37262 H37263 H37261.
 pose e37255 := choose s (24051%num) e37262 e37261.
 have H37255 := branch choices phase te s (37255%num) (24051%num) (37262%num) (37261%num) e37262 e37261 old E37255 H37262 H37261.
 pose e37259 := choose s (22492%num) (Some (Store.acc (37260%num) s)) e37255.
 have H37259 := branch choices phase te s (37259%num) (22492%num) (37260%num) (37255%num) (Some (Store.acc (37260%num) s)) e37255 old E37259 H37260 H37255.
 pose e37258 := choose s (22008%num) e37259 e37255.
 have H37258 := branch choices phase te s (37258%num) (22008%num) (37259%num) (37255%num) e37259 e37255 old E37258 H37259 H37255.
 pose e37257 := choose s (22003%num) e37258 e37255.
 have H37257 := branch choices phase te s (37257%num) (22003%num) (37258%num) (37255%num) e37258 e37255 old E37257 H37258 H37255.
 pose e37256 := choose s (21965%num) e37257 e37255.
 have H37256 := branch choices phase te s (37256%num) (21965%num) (37257%num) (37255%num) e37257 e37255 old E37256 H37257 H37255.
 pose e37249 := choose s (21887%num) e37256 e37255.
 have H37249 := branch choices phase te s (37249%num) (21887%num) (37256%num) (37255%num) e37256 e37255 old E37249 H37256 H37255.
 pose e37253 := choose s (20160%num) (Some (Store.acc (37254%num) s)) e37249.
 have H37253 := branch choices phase te s (37253%num) (20160%num) (37254%num) (37249%num) (Some (Store.acc (37254%num) s)) e37249 old E37253 H37254 H37249.
 pose e37252 := choose s (19676%num) e37253 e37249.
 have H37252 := branch choices phase te s (37252%num) (19676%num) (37253%num) (37249%num) e37253 e37249 old E37252 H37253 H37249.
 pose e37251 := choose s (19670%num) e37252 e37249.
 have H37251 := branch choices phase te s (37251%num) (19670%num) (37252%num) (37249%num) e37252 e37249 old E37251 H37252 H37249.
 pose e37250 := choose s (19631%num) e37251 e37249.
 have H37250 := branch choices phase te s (37250%num) (19631%num) (37251%num) (37249%num) e37251 e37249 old E37250 H37251 H37249.
 pose e37248 := choose s (19553%num) e37250 e37249.
 have H37248 := branch choices phase te s (37248%num) (19553%num) (37250%num) (37249%num) e37250 e37249 old E37248 H37250 H37249.
 pose e37247 := choose s (11610%num) e37248 None.
 have H37247 := branch choices phase te s (37247%num) (11610%num) (37248%num) (21310%num) e37248 None old E37247 H37248 H21310.
 change (wire te s (37247%num) (resolve (pmpcfg1_write s) old)) in H37247.
 rewrite -Match in H37247.
 have H13746 := alias choices phase te s (13746%num) (37247%num) _ E13746 H37247.
 have H12559 := connect choices phase te s (12559%num) (13746%num) _ E12559 T12559 H13746.
 have H10481 := connect choices phase te s (10481%num) (12559%num) _ E10481 T10481 H12559.
 have H9970 := compare choices phase te s (9970%num) (9880%num) (10481%num) _ _ E9970 H9880 H10481 Logic.eq_refl.
 have H13450 : wire te s (13450%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13450%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13450 Logic.eq_refl.
 have H13449 := alias choices phase te s (13449%num) (13450%num) _ E13449 H13450.
 have H12035 := alias choices phase te s (12035%num) (13449%num) _ E12035 H13449.
 have H10370 := connect choices phase te s (10370%num) (9880%num) _ E10370 T10370 H9880.
 have H12034 := select choices phase te s (12034%num) (10430%num) (10370%num) (12559%num) _ _ E12034 H10370 H12559.
 have H79043 := leaf choices phase te s (79043%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79046%num)) (@Eref VarOrder.T (79045%num))) E79043 T79043.
 have H76665 := select choices phase te s (76665%num) (79044%num) (79043%num) (76549%num) _ _ E76665 H79043 H76549.
 split; first exact H9970. split; first exact H12035. split; last exact H76665.
 destruct H12034 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

End CSRPortWrites.
