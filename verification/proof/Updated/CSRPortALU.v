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
Module CSRPortALU.


(* The six slots correspond to CSRRW, CSRRS, CSRRC, CSRRWI, CSRRSI, CSRRCI.
   They carry source operands, including read data only for RMW operations. *)
Inductive operation :=
 | Inactive
 | Replace (source:bits)
 | SetBits (old source:bits)
 | ClearBits (old source:bits).
Inductive request :=
 | Slots (rw rs rc rwi rsi rci:operation).
Definition evaluate op :=
 match op with
 | Inactive => zeros 64
 | Replace x => norm x
 | SetBits a x => norm (union a x)
 | ClearBits a x => norm (inter a (invert x))
 end.
Definition data req :=
 match req with Slots a b c d e f =>
 norm (union (union (union (union (union (evaluate a) (evaluate b)) (evaluate c))
  (evaluate d)) (evaluate e)) (evaluate f))
 end.
Definition enabled (b:bool) op := if b then op else Inactive.
Lemma selected b op : evaluate (enabled b op) = if b then evaluate op else zeros 64.
Proof. by case: b. Qed.
Definition ex_request (s : Store.t) :=
 let func := Store.acc (76025%num) s in
 let src := Store.acc (76027%num) s in
 let old := Store.acc (76932%num) s in
 let imm := expand (immediate (Store.acc (76023%num) s)) in
 Slots
  (enabled (testL 7 1 (from_nat 1 1) func) (Replace src))
  (enabled (testL 7 2 (from_nat 2 2) func) (SetBits old src))
  (enabled (testL 7 2 (from_nat 2 3) func) (ClearBits old src))
  (enabled (testL 7 3 (from_nat 3 5) func) (Replace imm))
  (enabled (testL 7 3 (from_nat 3 6) func) (SetBits old imm))
  (enabled (testL 7 3 (from_nat 3 7) func) (ClearBits old imm)).

Definition op0 (s:Store.t) := Slots (Replace (Store.acc (30773%num) s)) Inactive Inactive Inactive Inactive Inactive.
Definition op1 (s:Store.t) := Slots Inactive (SetBits (Store.acc (45407%num) s) (Store.acc (30773%num) s)) Inactive Inactive Inactive Inactive.
Definition op2 (s:Store.t) := Slots Inactive Inactive (ClearBits (Store.acc (46612%num) s) (Store.acc (30773%num) s)) Inactive Inactive Inactive.
Definition op3 (s:Store.t) := Slots Inactive Inactive Inactive (Replace (expand (Store.acc (26367%num) s))) Inactive Inactive.
Definition op4 (s:Store.t) := Slots Inactive Inactive Inactive Inactive (SetBits (Store.acc (47823%num) s) (expand (Store.acc (26367%num) s))) Inactive.
Definition op5 (s:Store.t) := Slots Inactive Inactive Inactive Inactive Inactive (ClearBits (Store.acc (49028%num) s) (expand (Store.acc (26367%num) s))).
Definition operands (s:Store.t) :=
 (Store.acc (78909%num) s) = data (ex_request s) /\
 (Store.acc (30773%num) s) = data (op0 s) /\
 (Store.acc (30749%num) s) = data (op1 s) /\
 (Store.acc (30753%num) s) = data (op2 s) /\
 (Store.acc (30757%num) s) = data (op3 s) /\
 (Store.acc (30761%num) s) = data (op4 s) /\
 (Store.acc (30765%num) s) = data (op5 s) /\
 (Store.acc (19553%num) s) = (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s))) /\
 (Store.acc (21887%num) s) = (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s))) /\
 (Store.acc (24051%num) s) = (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s))) /\
 (Store.acc (26247%num) s) = (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s))) /\
 (Store.acc (28418%num) s) = (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s))) /\
 (Store.acc (30588%num) s) = (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s))).
Lemma extracted choices phase te s :
 equations choices phase te s mscratch_slice -> widths te mscratch_widths ->
 operands s.
Proof.
 move=> E T.
 destruct E as [E79278 E].
 destruct E as [E79267 E].
 destruct E as [E79277 E].
 destruct E as [E79276 E].
 destruct E as [E79266 E].
 destruct E as [E79265 E].
 destruct E as [E79275 E].
 destruct E as [E79280 E].
 destruct E as [E79274 E].
 destruct E as [E79264 E].
 destruct E as [E79263 E].
 destruct E as [E79273 E].
 destruct E as [E79466 E].
 destruct E as [E79272 E].
 destruct E as [E79262 E].
 destruct E as [E79261 E].
 destruct E as [E79271 E].
 destruct E as [E79270 E].
 destruct E as [E79260 E].
 destruct E as [E79259 E].
 destruct E as [E79269 E].
 destruct E as [E79279 E].
 destruct E as [E79268 E].
 destruct E as [E79258 E].
 destruct E as [E79257 E].
 destruct E as [E78909 E].
 destruct E as [E49029 E].
 destruct E as [E49027 E].
 destruct E as [E30765 E].
 destruct E as [E47822 E].
 destruct E as [E30761 E].
 destruct E as [E30757 E].
 destruct E as [E46613 E].
 destruct E as [E46611 E].
 destruct E as [E30753 E].
 destruct E as [E45406 E].
 destruct E as [E30749 E].
 destruct E as [E75634 E].
 destruct E as [E19553 E].
 destruct E as [E75633 E].
 destruct E as [E21887 E].
 destruct E as [E75632 E].
 destruct E as [E24051 E].
 destruct E as [E75631 E].
 destruct E as [E26247 E].
 destruct E as [E75630 E].
 destruct E as [E28418 E].
 destruct E as [E75629 E].
 destruct E as [E30588 E].
 destruct E as [E41477 E].
 destruct E as [E41479 E].
 destruct E as [E41478 E].
 destruct E as [E41476 E].
 destruct E as [E41475 E].
 destruct E as [E41428 E].
 destruct E as [_ E].
 destruct E as [E41472 E].
 destruct E as [E41474 E].
 destruct E as [E41473 E].
 destruct E as [E41471 E].
 destruct E as [E41470 E].
 destruct E as [E41434 E].
 destruct E as [_ E].
 destruct E as [E41467 E].
 destruct E as [E41469 E].
 destruct E as [E41468 E].
 destruct E as [E41466 E].
 destruct E as [E41465 E].
 destruct E as [E41439 E].
 destruct E as [_ E].
 destruct E as [E41462 E].
 destruct E as [E41464 E].
 destruct E as [E41463 E].
 destruct E as [E41461 E].
 destruct E as [E41460 E].
 destruct E as [E41445 E].
 destruct E as [_ E].
 destruct E as [E41457 E].
 destruct E as [E41459 E].
 destruct E as [E41458 E].
 destruct E as [E41456 E].
 destruct E as [E41455 E].
 destruct E as [E41451 E].
 destruct E as [_ E].
 destruct E as [E41485 E].
 destruct E as [E41488 E].
 destruct E as [E41487 E].
 destruct E as [E41484 E].
 destruct E as [E41483 E].
 destruct E as [E41482 E].
 destruct E as [E41486 E].
 destruct E as [E30773 E].
 destruct E as [E79041 E].
 destruct E as [E79040 E].
 destruct E as [E79038 E].
 destruct E as [E79039 E].
 destruct E as [E79036 E].
 destruct E as [_ E].
 destruct E as [E79037 E].
 destruct E as [E79042 E].
 destruct E as [E20442 E].
 destruct E as [E22774 E].
 destruct E as [E24936 E].
 destruct E as [E27141 E].
 destruct E as [E29311 E].
 destruct E as [E41420 E].
 destruct T as [T76027 T].
 destruct T as [T76023 T].
 destruct T as [T76932 T].
 destruct T as [T30773 T].
 destruct T as [T49028 T].
 destruct T as [T47823 T].
 destruct T as [T46612 T].
 destruct T as [T45407 T].
 destruct T as [T76025 T].
 destruct T as [T78886 T].
 destruct T as [T19671 T].
 destruct T as [T26367 T].
 destruct T as [T19145 T].
 destruct T as [T79007 T].
 destruct T as [T76585 T].
 destruct T as [T21510 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T41486 T].
 destruct T as [T78909 T].
 clear T E.
 have H76027 : word te s (76027%num) (Store.acc (76027%num) s) := conj T76027 Logic.eq_refl.
 have H76932 : word te s (76932%num) (Store.acc (76932%num) s) := conj T76932 Logic.eq_refl.
 have H30773 : word te s (30773%num) (Store.acc (30773%num) s) := conj T30773 Logic.eq_refl.
 have H49028 : word te s (49028%num) (Store.acc (49028%num) s) := conj T49028 Logic.eq_refl.
 have H47823 : word te s (47823%num) (Store.acc (47823%num) s) := conj T47823 Logic.eq_refl.
 have H46612 : word te s (46612%num) (Store.acc (46612%num) s) := conj T46612 Logic.eq_refl.
 have H45407 : word te s (45407%num) (Store.acc (45407%num) s) := conj T45407 Logic.eq_refl.
 have C79278 := CSRPortDecode.CSRPortDecode.left choices phase te s (79278%num) (76025%num) 7 1 (from_nat 1 1) (Bcomp Beq) E79278 T76025.
 have H79267 := masked choices phase te s (79267%num) (79278%num) (76027%num) _ E79267 H76027.
 have C79277 := CSRPortDecode.CSRPortDecode.left choices phase te s (79277%num) (76025%num) 7 2 (from_nat 2 2) (Bcomp Beq) E79277 T76025.
 have H79276 := join choices phase te s (79276%num) (76932%num) (76027%num) _ _ E79276 H76932 H76027.
 have H79266 := masked choices phase te s (79266%num) (79277%num) (79276%num) _ E79266 H79276.
 have H79265 := join choices phase te s (79265%num) (79267%num) (79266%num) _ _ E79265 H79267 H79266.
 have C79275 := CSRPortDecode.CSRPortDecode.left choices phase te s (79275%num) (76025%num) 7 2 (from_nat 2 3) (Bcomp Beq) E79275 T76025.
 have H79280 := inverse choices phase te s (79280%num) (76027%num) _ E79280 H76027.
 have H79274 := meet choices phase te s (79274%num) (76932%num) (79280%num) _ _ E79274 H76932 H79280.
 have H79264 := masked choices phase te s (79264%num) (79275%num) (79274%num) _ E79264 H79274.
 have H79263 := join choices phase te s (79263%num) (79265%num) (79264%num) _ _ E79263 H79265 H79264.
 have C79273 := CSRPortDecode.CSRPortDecode.left choices phase te s (79273%num) (76025%num) 7 3 (from_nat 3 5) (Bcomp Beq) E79273 T76025.
 have [T79466 J] := CSRZero.CSRZero.node choices phase [::] te s (79466%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (@Eref VarOrder.T (76023%num))) E79466 Logic.eq_refl.
 change (TE.vtyp (79466%num) te = Fuint 5) in T79466.
 change ((Store.acc (79466%num) s) = immediate (Store.acc (76023%num) s)) in J.
 have H79272 : word te s (79272%num) (expand (immediate (Store.acc (76023%num) s))).
 { have [T A] := CSRZero.CSRZero.node choices phase [::] te s (79272%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 59) (zeros 59)) (@Eref VarOrder.T (79466%num))) E79272 Logic.eq_refl.
   cbn [LoFirrtl.type_of_fexpr] in T. rewrite T79466 in T.
   have U := CSRPortDecode.CSRPortDecode.left choices phase te s (79272%num) (79466%num) 5 59 (zeros 59) Bcat E79272 T79466.
   rewrite J in U. exact (conj T U). }
 have H79262 := masked choices phase te s (79262%num) (79273%num) (79272%num) _ E79262 H79272.
 have H79261 := join choices phase te s (79261%num) (79263%num) (79262%num) _ _ E79261 H79263 H79262.
 have C79271 := CSRPortDecode.CSRPortDecode.left choices phase te s (79271%num) (76025%num) 7 3 (from_nat 3 6) (Bcomp Beq) E79271 T76025.
 have H79270 := join choices phase te s (79270%num) (76932%num) (79272%num) _ _ E79270 H76932 H79272.
 have H79260 := masked choices phase te s (79260%num) (79271%num) (79270%num) _ E79260 H79270.
 have H79259 := join choices phase te s (79259%num) (79261%num) (79260%num) _ _ E79259 H79261 H79260.
 have C79269 := CSRPortDecode.CSRPortDecode.left choices phase te s (79269%num) (76025%num) 7 3 (from_nat 3 7) (Bcomp Beq) E79269 T76025.
 have H79279 := inverse choices phase te s (79279%num) (79272%num) _ E79279 H79272.
 have H79268 := meet choices phase te s (79268%num) (76932%num) (79279%num) _ _ E79268 H76932 H79279.
 have H79258 := masked choices phase te s (79258%num) (79269%num) (79268%num) _ E79258 H79268.
 have H79257 := join choices phase te s (79257%num) (79259%num) (79258%num) _ _ E79257 H79259 H79258.
 have [Tn78909 A78909] := CSRZero.CSRZero.node choices phase [::] te s (78909%num) (@Eref VarOrder.T (79257%num)) E78909 Logic.eq_refl.
 change ((Store.acc (78909%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (79257%num) te) (Store.acc (79257%num) s)) in A78909.
 rewrite (proj1 H79257) (proj2 H79257) in A78909.
 have H49029 : word te s (49029%num) (expand (Store.acc (26367%num) s)).
 { have [T A] := CSRZero.CSRZero.node choices phase [::] te s (49029%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 59) (zeros 59)) (@Eref VarOrder.T (26367%num))) E49029 Logic.eq_refl.
   cbn [LoFirrtl.type_of_fexpr] in T. rewrite T26367 in T.
   have U := CSRPortDecode.CSRPortDecode.left choices phase te s (49029%num) (26367%num) 5 59 (zeros 59) Bcat E49029 T26367.
    exact (conj T U). }
 have H49027 := inverse choices phase te s (49027%num) (49029%num) _ E49027 H49029.
 have H30765 := meet choices phase te s (30765%num) (49028%num) (49027%num) _ _ E30765 H49028 H49027.
 have H47822 : word te s (47822%num) (expand (Store.acc (26367%num) s)).
 { have [T A] := CSRZero.CSRZero.node choices phase [::] te s (47822%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 59) (zeros 59)) (@Eref VarOrder.T (26367%num))) E47822 Logic.eq_refl.
   cbn [LoFirrtl.type_of_fexpr] in T. rewrite T26367 in T.
   have U := CSRPortDecode.CSRPortDecode.left choices phase te s (47822%num) (26367%num) 5 59 (zeros 59) Bcat E47822 T26367.
    exact (conj T U). }
 have H30761 := join choices phase te s (30761%num) (47823%num) (47822%num) _ _ E30761 H47823 H47822.
 have H30757 : word te s (30757%num) (expand (Store.acc (26367%num) s)).
 { have [T A] := CSRZero.CSRZero.node choices phase [::] te s (30757%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 59) (zeros 59)) (@Eref VarOrder.T (26367%num))) E30757 Logic.eq_refl.
   cbn [LoFirrtl.type_of_fexpr] in T. rewrite T26367 in T.
   have U := CSRPortDecode.CSRPortDecode.left choices phase te s (30757%num) (26367%num) 5 59 (zeros 59) Bcat E30757 T26367.
    exact (conj T U). }
 have [Tn46613 A46613] := CSRZero.CSRZero.node choices phase [::] te s (46613%num) (@Eref VarOrder.T (30773%num)) E46613 Logic.eq_refl.
 change ((Store.acc (46613%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in A46613.
 rewrite (proj1 H30773) in A46613.
 have W46613 := node_size choices phase te s (30773%num) _ E30773 T30773.
 rewrite (dut_fit_at_width _ _ W46613) in A46613.
 have H46613 : word te s (46613%num) (Store.acc (30773%num) s). split; [exact (eq_trans Tn46613 T30773)|exact A46613].
 have H46611 := inverse choices phase te s (46611%num) (46613%num) _ E46611 H46613.
 have H30753 := meet choices phase te s (30753%num) (46612%num) (46611%num) _ _ E30753 H46612 H46611.
 have [Tn45406 A45406] := CSRZero.CSRZero.node choices phase [::] te s (45406%num) (@Eref VarOrder.T (30773%num)) E45406 Logic.eq_refl.
 change ((Store.acc (45406%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in A45406.
 rewrite (proj1 H30773) in A45406.
 have W45406 := node_size choices phase te s (30773%num) _ E30773 T30773.
 rewrite (dut_fit_at_width _ _ W45406) in A45406.
 have H45406 : word te s (45406%num) (Store.acc (30773%num) s). split; [exact (eq_trans Tn45406 T30773)|exact A45406].
 have H30749 := join choices phase te s (30749%num) (45407%num) (45406%num) _ _ E30749 H45407 H45406.
 have [T75634 _] := CSRZero.CSRZero.node choices phase [::] te s (75634%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (19145%num)) (@Econst VarOrder.T (Fuint 15) (from_nat 15 28799))) E75634 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T75634. rewrite T19145 in T75634.
 have C75634 := CSRPortDecode.CSRPortDecode.right choices phase te s (75634%num) (19145%num) 32 15 (from_nat 15 28799) Band E75634 T19145.
 have C19553 := CSRPortDecode.CSRPortDecode.left choices phase te s (19553%num) (75634%num) 32 15 (from_nat 15 28787) (Bcomp Beq) E19553 T75634.
 rewrite C75634 in C19553.
 have [T75633 _] := CSRZero.CSRZero.node choices phase [::] te s (75633%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (19145%num)) (@Econst VarOrder.T (Fuint 15) (from_nat 15 28799))) E75633 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T75633. rewrite T19145 in T75633.
 have C75633 := CSRPortDecode.CSRPortDecode.right choices phase te s (75633%num) (19145%num) 32 15 (from_nat 15 28799) Band E75633 T19145.
 have C21887 := CSRPortDecode.CSRPortDecode.left choices phase te s (21887%num) (75633%num) 32 15 (from_nat 15 24691) (Bcomp Beq) E21887 T75633.
 rewrite C75633 in C21887.
 have [T75632 _] := CSRZero.CSRZero.node choices phase [::] te s (75632%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (19145%num)) (@Econst VarOrder.T (Fuint 15) (from_nat 15 28799))) E75632 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T75632. rewrite T19145 in T75632.
 have C75632 := CSRPortDecode.CSRPortDecode.right choices phase te s (75632%num) (19145%num) 32 15 (from_nat 15 28799) Band E75632 T19145.
 have C24051 := CSRPortDecode.CSRPortDecode.left choices phase te s (24051%num) (75632%num) 32 15 (from_nat 15 20595) (Bcomp Beq) E24051 T75632.
 rewrite C75632 in C24051.
 have [T75631 _] := CSRZero.CSRZero.node choices phase [::] te s (75631%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (19145%num)) (@Econst VarOrder.T (Fuint 15) (from_nat 15 28799))) E75631 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T75631. rewrite T19145 in T75631.
 have C75631 := CSRPortDecode.CSRPortDecode.right choices phase te s (75631%num) (19145%num) 32 15 (from_nat 15 28799) Band E75631 T19145.
 have C26247 := CSRPortDecode.CSRPortDecode.left choices phase te s (26247%num) (75631%num) 32 14 (from_nat 14 12403) (Bcomp Beq) E26247 T75631.
 rewrite C75631 in C26247.
 have [T75630 _] := CSRZero.CSRZero.node choices phase [::] te s (75630%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (19145%num)) (@Econst VarOrder.T (Fuint 15) (from_nat 15 28799))) E75630 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T75630. rewrite T19145 in T75630.
 have C75630 := CSRPortDecode.CSRPortDecode.right choices phase te s (75630%num) (19145%num) 32 15 (from_nat 15 28799) Band E75630 T19145.
 have C28418 := CSRPortDecode.CSRPortDecode.left choices phase te s (28418%num) (75630%num) 32 14 (from_nat 14 8307) (Bcomp Beq) E28418 T75630.
 rewrite C75630 in C28418.
 have [T75629 _] := CSRZero.CSRZero.node choices phase [::] te s (75629%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (19145%num)) (@Econst VarOrder.T (Fuint 15) (from_nat 15 28799))) E75629 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T75629. rewrite T19145 in T75629.
 have C75629 := CSRPortDecode.CSRPortDecode.right choices phase te s (75629%num) (19145%num) 32 15 (from_nat 15 28799) Band E75629 T19145.
 have C30588 := CSRPortDecode.CSRPortDecode.left choices phase te s (30588%num) (75629%num) 32 13 (from_nat 13 4211) (Bcomp Beq) E30588 T75629.
 rewrite C75629 in C30588.
 have DUT : (Store.acc (78909%num) s) = data (ex_request s).
 { unfold choose, active in A78909. rewrite C79278 C79277 C79275 C79273 C79271 C79269 in A78909.
   unfold ex_request, data. rewrite !selected. exact A78909. }
 have W30773 := node_size choices phase te s (30773%num) _ E30773 T30773.
 have R0 : (Store.acc (30773%num) s) = data (op0 s).
 { unfold op0, data. cbn [evaluate].
   rewrite ?both ?left_id ?right_id ?twice. unfold union, inter. rewrite ?twice.
   by rewrite /norm (dut_fit_at_width _ _ W30773). }
 have R1 : (Store.acc (30749%num) s) = data (op1 s).
 { unfold op1, data. cbn [evaluate].
   rewrite ?both ?left_id ?right_id ?twice. unfold union, inter. rewrite ?twice.
   exact (proj2 H30749). }
 have R2 : (Store.acc (30753%num) s) = data (op2 s).
 { unfold op2, data. cbn [evaluate].
   rewrite ?both ?left_id ?right_id ?twice. unfold union, inter. rewrite ?twice.
   exact (proj2 H30753). }
 have R3 : (Store.acc (30757%num) s) = data (op3 s).
 { unfold op3, data. cbn [evaluate].
   rewrite ?both ?left_id ?right_id ?twice. unfold union, inter. rewrite ?twice.
   exact (proj2 H30757). }
 have R4 : (Store.acc (30761%num) s) = data (op4 s).
 { unfold op4, data. cbn [evaluate].
   rewrite ?both ?left_id ?right_id ?twice. unfold union, inter. rewrite ?twice.
   exact (proj2 H30761). }
 have R5 : (Store.acc (30765%num) s) = data (op5 s).
 { unfold op5, data. cbn [evaluate].
   rewrite ?both ?left_id ?right_id ?twice. unfold union, inter. rewrite ?twice.
   exact (proj2 H30765). }
 exact (conj DUT (conj R0 (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C19553 (conj C21887 (conj C24051 (conj C26247 (conj C28418 C30588)))))))))))).
Qed.
Print Assumptions extracted.
End CSRPortALU.
