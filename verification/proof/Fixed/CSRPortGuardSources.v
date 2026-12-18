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
From NutFixed Require Import CSRPortLocal CSRPortReserved CSRPortGuardCones.
Import CSRPortReserved.CSRPortReserved.
Module CSRPortGuardMasks.
Import CSRPortGuardSourceCones CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.

Definition mepc_effects (s : Store.t) :=
 (Store.acc (45151%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (45157%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (45162%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (45168%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (45174%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (45178%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (79041%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20437%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833))) /\
 (Store.acc (22769%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833))) /\
 (Store.acc (24931%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833))) /\
 (Store.acc (27136%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833))) /\
 (Store.acc (29306%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833))) /\
 (Store.acc (41415%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833))) /\
 (Store.acc (79042%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 833))) /\
 (Store.acc (78009%num) s) = (run_binop Bcat 25 39 (Store.acc (78023%num) s) (Store.acc (76034%num) s)) /\
 size (Store.acc (20529%num) s) = 64.
Lemma mepc_masks choices phase te s :
 equations choices phase te s mepc_slice -> widths te mepc_widths ->
 mepc_effects s.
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
 destruct E as [E45207 E].
 destruct E as [E45209 E].
 destruct E as [E45208 E].
 destruct E as [E45206 E].
 destruct E as [E45205 E].
 destruct E as [E45151 E].
 destruct E as [_ E].
 destruct E as [E45202 E].
 destruct E as [E45204 E].
 destruct E as [E45203 E].
 destruct E as [E45201 E].
 destruct E as [E45200 E].
 destruct E as [E45157 E].
 destruct E as [_ E].
 destruct E as [E45197 E].
 destruct E as [E45199 E].
 destruct E as [E45198 E].
 destruct E as [E45196 E].
 destruct E as [E45195 E].
 destruct E as [E45162 E].
 destruct E as [_ E].
 destruct E as [E45192 E].
 destruct E as [E45194 E].
 destruct E as [E45193 E].
 destruct E as [E45191 E].
 destruct E as [E45190 E].
 destruct E as [E45168 E].
 destruct E as [_ E].
 destruct E as [E45187 E].
 destruct E as [E45189 E].
 destruct E as [E45188 E].
 destruct E as [E45186 E].
 destruct E as [E45185 E].
 destruct E as [E45174 E].
 destruct E as [_ E].
 destruct E as [E45181 E].
 destruct E as [E45184 E].
 destruct E as [E45183 E].
 destruct E as [E45180 E].
 destruct E as [E45179 E].
 destruct E as [E45178 E].
 destruct E as [E45182 E].
 destruct E as [E30773 E].
 destruct E as [E79034 E].
 destruct E as [E79033 E].
 destruct E as [E79031 E].
 destruct E as [E79032 E].
 destruct E as [E79029 E].
 destruct E as [_ E].
 destruct E as [E20529 E].
 destruct E as [E77997 E].
 destruct E as [E79030 E].
 destruct E as [E79035 E].
 destruct E as [E20437 E].
 destruct E as [E22769 E].
 destruct E as [E24931 E].
 destruct E as [E27136 E].
 destruct E as [E29306 E].
 destruct E as [E41415 E].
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
 destruct T as [T76571 T].
 destruct T as [T20529 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T45182 T].
 destruct T as [T78909 T].
 destruct T as [T78011 T].
 destruct T as [T76022 T].
 have H45207 : word te s (45207%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45207%num) _ E45207 Logic.eq_refl.
 have H45209 : word te s (45209%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45209%num) _ E45209 Logic.eq_refl.
 have H45208 := inverse choices phase te s (45208%num) (45209%num) _ E45208 H45209.
 have H45206 := meet choices phase te s (45206%num) (20529%num) (45208%num) _ _ E45206 (conj T20529 Logic.eq_refl) H45208.
 have H45205 := meet choices phase te s (45205%num) (30765%num) (45207%num) _ _ E45205 (conj T30765 Logic.eq_refl) H45207.
 have [_ V45151] := join choices phase te s (45151%num) (45206%num) (45205%num) _ _ E45151 H45206 H45205.
 change ((Store.acc (45151%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30765%num) s)) in V45151.
 have H45202 : word te s (45202%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45202%num) _ E45202 Logic.eq_refl.
 have H45204 : word te s (45204%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45204%num) _ E45204 Logic.eq_refl.
 have H45203 := inverse choices phase te s (45203%num) (45204%num) _ E45203 H45204.
 have H45201 := meet choices phase te s (45201%num) (20529%num) (45203%num) _ _ E45201 (conj T20529 Logic.eq_refl) H45203.
 have H45200 := meet choices phase te s (45200%num) (30761%num) (45202%num) _ _ E45200 (conj T30761 Logic.eq_refl) H45202.
 have [_ V45157] := join choices phase te s (45157%num) (45201%num) (45200%num) _ _ E45157 H45201 H45200.
 change ((Store.acc (45157%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30761%num) s)) in V45157.
 have H45197 : word te s (45197%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45197%num) _ E45197 Logic.eq_refl.
 have H45199 : word te s (45199%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45199%num) _ E45199 Logic.eq_refl.
 have H45198 := inverse choices phase te s (45198%num) (45199%num) _ E45198 H45199.
 have H45196 := meet choices phase te s (45196%num) (20529%num) (45198%num) _ _ E45196 (conj T20529 Logic.eq_refl) H45198.
 have H45195 := meet choices phase te s (45195%num) (30757%num) (45197%num) _ _ E45195 (conj T30757 Logic.eq_refl) H45197.
 have [_ V45162] := join choices phase te s (45162%num) (45196%num) (45195%num) _ _ E45162 H45196 H45195.
 change ((Store.acc (45162%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30757%num) s)) in V45162.
 have H45192 : word te s (45192%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45192%num) _ E45192 Logic.eq_refl.
 have H45194 : word te s (45194%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45194%num) _ E45194 Logic.eq_refl.
 have H45193 := inverse choices phase te s (45193%num) (45194%num) _ E45193 H45194.
 have H45191 := meet choices phase te s (45191%num) (20529%num) (45193%num) _ _ E45191 (conj T20529 Logic.eq_refl) H45193.
 have H45190 := meet choices phase te s (45190%num) (30753%num) (45192%num) _ _ E45190 (conj T30753 Logic.eq_refl) H45192.
 have [_ V45168] := join choices phase te s (45168%num) (45191%num) (45190%num) _ _ E45168 H45191 H45190.
 change ((Store.acc (45168%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30753%num) s)) in V45168.
 have H45187 : word te s (45187%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45187%num) _ E45187 Logic.eq_refl.
 have H45189 : word te s (45189%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45189%num) _ E45189 Logic.eq_refl.
 have H45188 := inverse choices phase te s (45188%num) (45189%num) _ E45188 H45189.
 have H45186 := meet choices phase te s (45186%num) (20529%num) (45188%num) _ _ E45186 (conj T20529 Logic.eq_refl) H45188.
 have H45185 := meet choices phase te s (45185%num) (30749%num) (45187%num) _ _ E45185 (conj T30749 Logic.eq_refl) H45187.
 have [_ V45174] := join choices phase te s (45174%num) (45186%num) (45185%num) _ _ E45174 H45186 H45185.
 change ((Store.acc (45174%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (30749%num) s)) in V45174.
 have H45181 : word te s (45181%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45181%num) _ E45181 Logic.eq_refl.
 have H45184 : word te s (45184%num) epc_mask := CSRZero.CSRZero.node choices phase [::] te s (45184%num) _ E45184 Logic.eq_refl.
 have H45183 := inverse choices phase te s (45183%num) (45184%num) _ E45183 H45184.
 have H45180 := meet choices phase te s (45180%num) (20529%num) (45183%num) _ _ E45180 (conj T20529 Logic.eq_refl) H45183.
 have H45179 := meet choices phase te s (45179%num) (45182%num) (45181%num) _ _ E45179 (conj T45182 Logic.eq_refl) H45181.
 have [_ V45178] := join choices phase te s (45178%num) (45180%num) (45179%num) _ _ E45178 H45180 H45179.
 change ((Store.acc (45178%num) s) = merge epc_mask (Store.acc (20529%num) s) (Store.acc (45182%num) s)) in V45178.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (45182%num) (@Eref VarOrder.T (30773%num)) E45182 Logic.eq_refl.
 change ((Store.acc (45182%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V45178.
 have H79034 := full choices phase te s (79046%num) E79034.
 have H79033 := inverse choices phase te s (79045%num) (79046%num) _ E79033 H79034.
 have H79031 := retained choices phase te s (79043%num) (76583%num) (79045%num) E79031 T76571 H79033.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79032 := applied choices phase te s (79044%num) (78921%num) (79046%num) E79032 T78909 W78909 H79034.
 have [_ V79029] := join choices phase te s (79041%num) (79044%num) (79043%num) _ _ E79029 H79032 H79031.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79029.
 change ((Store.acc (79041%num) s) = (Store.acc (78921%num) s)) in V79029.
 have A79035 := CSRPortDecode.CSRPortDecode.right choices phase te s (79047%num) (78898%num) 12 10 (from_nat 10 833) (Bcomp Beq) E79035 T78886.
 have A20437 := CSRPortDecode.CSRPortDecode.right choices phase te s (20437%num) (19671%num) 12 12 (from_nat 12 833) (Bcomp Beq) E20437 T19671.
 have A22769 := CSRPortDecode.CSRPortDecode.right choices phase te s (22769%num) (19671%num) 12 12 (from_nat 12 833) (Bcomp Beq) E22769 T19671.
 have A24931 := CSRPortDecode.CSRPortDecode.right choices phase te s (24931%num) (19671%num) 12 12 (from_nat 12 833) (Bcomp Beq) E24931 T19671.
 have A27136 := CSRPortDecode.CSRPortDecode.right choices phase te s (27136%num) (19671%num) 12 12 (from_nat 12 833) (Bcomp Beq) E27136 T19671.
 have A29306 := CSRPortDecode.CSRPortDecode.right choices phase te s (29306%num) (19671%num) 12 12 (from_nat 12 833) (Bcomp Beq) E29306 T19671.
 have A41415 := CSRPortDecode.CSRPortDecode.right choices phase te s (41415%num) (19671%num) 12 12 (from_nat 12 833) (Bcomp Beq) E41415 T19671.
 have T79035 : TE.vtyp (79047%num) te = Fuint 1 := proj1 E79035.
 have Gate := gate choices phase te s (79042%num) (79019%num) (79047%num) E79030 T79007 T79035.
 rewrite A79035 in Gate.
 have X77997 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78009%num) (78023%num) (76034%num) 25 39 Bcat E77997 T78011 T76022.
 exact (conj V45151 (conj V45157 (conj V45162 (conj V45168 (conj V45174 (conj V45178 (conj V79029 (conj A20437 (conj A22769 (conj A24931 (conj A27136 (conj A29306 (conj A41415 (conj Gate (conj X77997 (node_size choices phase te s (20529%num) _ E20529 T20529)))))))))))))))).
Qed.

Definition mtvec_effects (s : Store.t) :=
 (Store.acc (41499%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (41505%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (41510%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (41516%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (41522%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (41543%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (79153%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20447%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773))) /\
 (Store.acc (22779%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773))) /\
 (Store.acc (24941%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773))) /\
 (Store.acc (27146%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773))) /\
 (Store.acc (29316%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773))) /\
 (Store.acc (41491%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773))) /\
 (Store.acc (79154%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 773))) /\
 size (Store.acc (19340%num) s) = 64.
Lemma mtvec_masks choices phase te s :
 equations choices phase te s mtvec_slice -> widths te mtvec_widths ->
 mtvec_effects s.
Proof.
 move=> E T.
 destruct E as [E41540 E].
 destruct E as [E41539 E].
 destruct E as [E41538 E].
 destruct E as [E41499 E].
 destruct E as [E30765 E].
 destruct E as [E41537 E].
 destruct E as [E41536 E].
 destruct E as [E41535 E].
 destruct E as [E41505 E].
 destruct E as [E30761 E].
 destruct E as [E41534 E].
 destruct E as [E41533 E].
 destruct E as [E41532 E].
 destruct E as [E41510 E].
 destruct E as [E30757 E].
 destruct E as [E41531 E].
 destruct E as [E41530 E].
 destruct E as [E41529 E].
 destruct E as [E41516 E].
 destruct E as [E30753 E].
 destruct E as [E41528 E].
 destruct E as [E41527 E].
 destruct E as [E41526 E].
 destruct E as [E41522 E].
 destruct E as [E30749 E].
 destruct E as [E41547 E].
 destruct E as [E41545 E].
 destruct E as [E41544 E].
 destruct E as [E41543 E].
 destruct E as [E41546 E].
 destruct E as [E30773 E].
 destruct E as [E79146 E].
 destruct E as [E79145 E].
 destruct E as [E79143 E].
 destruct E as [E79144 E].
 destruct E as [E79141 E].
 destruct E as [E78909 E].
 destruct E as [E19340 E].
 destruct E as [E79142 E].
 destruct E as [E79147 E].
 destruct E as [E20447 E].
 destruct E as [E22779 E].
 destruct E as [E24941 E].
 destruct E as [E27146 E].
 destruct E as [E29316 E].
 destruct E as [E41491 E].
 destruct T as [T76583 T].
 destruct T as [T19340 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T41546 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H41538 := band_literal choices phase te s (41538%num) (30765%num) 64 _ E41538 T30765 Logic.eq_refl.
 have [T41540 V41540] := CSRZero.CSRZero.node choices phase [::] te s (41540%num) _ E41540 Logic.eq_refl.
 have H41539 := band_wire choices phase te s (41539%num) (19340%num) (41540%num) 64 _ E41539 T19340 T41540 V41540 Logic.eq_refl.
 have [_ V41499] := join choices phase te s (41499%num) (41539%num) (41538%num) _ _ E41499 H41539 H41538.
 change ((Store.acc (41499%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30765%num) s)) in V41499.
 have H41535 := band_literal choices phase te s (41535%num) (30761%num) 64 _ E41535 T30761 Logic.eq_refl.
 have [T41537 V41537] := CSRZero.CSRZero.node choices phase [::] te s (41537%num) _ E41537 Logic.eq_refl.
 have H41536 := band_wire choices phase te s (41536%num) (19340%num) (41537%num) 64 _ E41536 T19340 T41537 V41537 Logic.eq_refl.
 have [_ V41505] := join choices phase te s (41505%num) (41536%num) (41535%num) _ _ E41505 H41536 H41535.
 change ((Store.acc (41505%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30761%num) s)) in V41505.
 have H41532 := band_literal choices phase te s (41532%num) (30757%num) 64 _ E41532 T30757 Logic.eq_refl.
 have [T41534 V41534] := CSRZero.CSRZero.node choices phase [::] te s (41534%num) _ E41534 Logic.eq_refl.
 have H41533 := band_wire choices phase te s (41533%num) (19340%num) (41534%num) 64 _ E41533 T19340 T41534 V41534 Logic.eq_refl.
 have [_ V41510] := join choices phase te s (41510%num) (41533%num) (41532%num) _ _ E41510 H41533 H41532.
 change ((Store.acc (41510%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30757%num) s)) in V41510.
 have H41529 := band_literal choices phase te s (41529%num) (30753%num) 64 _ E41529 T30753 Logic.eq_refl.
 have [T41531 V41531] := CSRZero.CSRZero.node choices phase [::] te s (41531%num) _ E41531 Logic.eq_refl.
 have H41530 := band_wire choices phase te s (41530%num) (19340%num) (41531%num) 64 _ E41530 T19340 T41531 V41531 Logic.eq_refl.
 have [_ V41516] := join choices phase te s (41516%num) (41530%num) (41529%num) _ _ E41516 H41530 H41529.
 change ((Store.acc (41516%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30753%num) s)) in V41516.
 have H41526 := band_literal choices phase te s (41526%num) (30749%num) 64 _ E41526 T30749 Logic.eq_refl.
 have [T41528 V41528] := CSRZero.CSRZero.node choices phase [::] te s (41528%num) _ E41528 Logic.eq_refl.
 have H41527 := band_wire choices phase te s (41527%num) (19340%num) (41528%num) 64 _ E41527 T19340 T41528 V41528 Logic.eq_refl.
 have [_ V41522] := join choices phase te s (41522%num) (41527%num) (41526%num) _ _ E41522 H41527 H41526.
 change ((Store.acc (41522%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (30749%num) s)) in V41522.
 have H41544 := band_literal choices phase te s (41544%num) (41546%num) 64 _ E41544 T41546 Logic.eq_refl.
 have [T41547 V41547] := CSRZero.CSRZero.node choices phase [::] te s (41547%num) _ E41547 Logic.eq_refl.
 have H41545 := band_wire choices phase te s (41545%num) (19340%num) (41547%num) 64 _ E41545 T19340 T41547 V41547 Logic.eq_refl.
 have [_ V41543] := join choices phase te s (41543%num) (41545%num) (41544%num) _ _ E41543 H41545 H41544.
 change ((Store.acc (41543%num) s) = merge vec_mask (Store.acc (19340%num) s) (Store.acc (41546%num) s)) in V41543.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41546%num) (@Eref VarOrder.T (30773%num)) E41546 Logic.eq_refl.
 change ((Store.acc (41546%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41543.
 have H79146 := full choices phase te s (79158%num) E79146.
 have H79145 := inverse choices phase te s (79157%num) (79158%num) _ E79145 H79146.
 have H79143 := retained choices phase te s (79155%num) (76595%num) (79157%num) E79143 T76583 H79145.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79144 := applied choices phase te s (79156%num) (78921%num) (79158%num) E79144 T78909 W78909 H79146.
 have [_ V79141] := join choices phase te s (79153%num) (79156%num) (79155%num) _ _ E79141 H79144 H79143.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79141.
 change ((Store.acc (79153%num) s) = (Store.acc (78921%num) s)) in V79141.
 have A79147 := CSRPortDecode.CSRPortDecode.right choices phase te s (79159%num) (78898%num) 12 10 (from_nat 10 773) (Bcomp Beq) E79147 T78886.
 have A20447 := CSRPortDecode.CSRPortDecode.right choices phase te s (20447%num) (19671%num) 12 12 (from_nat 12 773) (Bcomp Beq) E20447 T19671.
 have A22779 := CSRPortDecode.CSRPortDecode.right choices phase te s (22779%num) (19671%num) 12 12 (from_nat 12 773) (Bcomp Beq) E22779 T19671.
 have A24941 := CSRPortDecode.CSRPortDecode.right choices phase te s (24941%num) (19671%num) 12 12 (from_nat 12 773) (Bcomp Beq) E24941 T19671.
 have A27146 := CSRPortDecode.CSRPortDecode.right choices phase te s (27146%num) (19671%num) 12 12 (from_nat 12 773) (Bcomp Beq) E27146 T19671.
 have A29316 := CSRPortDecode.CSRPortDecode.right choices phase te s (29316%num) (19671%num) 12 12 (from_nat 12 773) (Bcomp Beq) E29316 T19671.
 have A41491 := CSRPortDecode.CSRPortDecode.right choices phase te s (41491%num) (19671%num) 12 12 (from_nat 12 773) (Bcomp Beq) E41491 T19671.
 have T79147 : TE.vtyp (79159%num) te = Fuint 1 := proj1 E79147.
 have Gate := gate choices phase te s (79154%num) (79019%num) (79159%num) E79142 T79007 T79147.
 rewrite A79147 in Gate.
 exact (conj V41499 (conj V41505 (conj V41510 (conj V41516 (conj V41522 (conj V41543 (conj V79141 (conj A20447 (conj A22779 (conj A24941 (conj A27146 (conj A29316 (conj A41491 (conj Gate (node_size choices phase te s (19340%num) _ E19340 T19340))))))))))))))).
Qed.

Definition mideleg_effects (s : Store.t) :=
 (Store.acc (30720%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (30726%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (30731%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (30737%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (30743%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (30769%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (79069%num) s) = direct irq_mask irq_keep (Store.acc (76589%num) s) (Store.acc (78921%num) s) /\
 (Store.acc (19680%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771))) /\
 (Store.acc (22012%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771))) /\
 (Store.acc (24174%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771))) /\
 (Store.acc (26379%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771))) /\
 (Store.acc (28549%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771))) /\
 (Store.acc (30712%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771))) /\
 (Store.acc (79070%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 771))) /\
 size (Store.acc (21020%num) s) = 64.
Lemma mideleg_masks choices phase te s :
 equations choices phase te s mideleg_slice -> widths te mideleg_widths ->
 mideleg_effects s.
Proof.
 move=> E T.
 destruct E as [E30766 E].
 destruct E as [E30764 E].
 destruct E as [E30763 E].
 destruct E as [E30720 E].
 destruct E as [E30765 E].
 destruct E as [E30762 E].
 destruct E as [E30760 E].
 destruct E as [E30759 E].
 destruct E as [E30726 E].
 destruct E as [E30761 E].
 destruct E as [E30758 E].
 destruct E as [E30756 E].
 destruct E as [E30755 E].
 destruct E as [E30731 E].
 destruct E as [E30757 E].
 destruct E as [E30754 E].
 destruct E as [E30752 E].
 destruct E as [E30751 E].
 destruct E as [E30737 E].
 destruct E as [E30753 E].
 destruct E as [E30750 E].
 destruct E as [E30748 E].
 destruct E as [E30747 E].
 destruct E as [E30743 E].
 destruct E as [E30749 E].
 destruct E as [E30774 E].
 destruct E as [E30771 E].
 destruct E as [E30770 E].
 destruct E as [E30769 E].
 destruct E as [E30772 E].
 destruct E as [E30773 E].
 destruct E as [E79061 E].
 destruct E as [E79059 E].
 destruct E as [E79060 E].
 destruct E as [E79057 E].
 destruct E as [E78909 E].
 destruct E as [E21020 E].
 destruct E as [E79058 E].
 destruct E as [E79062 E].
 destruct E as [E19680 E].
 destruct E as [E22012 E].
 destruct E as [E24174 E].
 destruct E as [E26379 E].
 destruct E as [E28549 E].
 destruct E as [E30712 E].
 destruct T as [T76577 T].
 destruct T as [T21020 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T30772 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H30763 := band_literal choices phase te s (30763%num) (30765%num) 64 _ E30763 T30765 Logic.eq_refl.
 have [T30766 V30766] := CSRZero.CSRZero.node choices phase [::] te s (30766%num) _ E30766 Logic.eq_refl.
 have H30764 := band_wire choices phase te s (30764%num) (21020%num) (30766%num) 64 _ E30764 T21020 T30766 V30766 Logic.eq_refl.
 have [_ V30720] := join choices phase te s (30720%num) (30764%num) (30763%num) _ _ E30720 H30764 H30763.
 change ((Store.acc (30720%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30765%num) s)) in V30720.
 have H30759 := band_literal choices phase te s (30759%num) (30761%num) 64 _ E30759 T30761 Logic.eq_refl.
 have [T30762 V30762] := CSRZero.CSRZero.node choices phase [::] te s (30762%num) _ E30762 Logic.eq_refl.
 have H30760 := band_wire choices phase te s (30760%num) (21020%num) (30762%num) 64 _ E30760 T21020 T30762 V30762 Logic.eq_refl.
 have [_ V30726] := join choices phase te s (30726%num) (30760%num) (30759%num) _ _ E30726 H30760 H30759.
 change ((Store.acc (30726%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30761%num) s)) in V30726.
 have H30755 := band_literal choices phase te s (30755%num) (30757%num) 64 _ E30755 T30757 Logic.eq_refl.
 have [T30758 V30758] := CSRZero.CSRZero.node choices phase [::] te s (30758%num) _ E30758 Logic.eq_refl.
 have H30756 := band_wire choices phase te s (30756%num) (21020%num) (30758%num) 64 _ E30756 T21020 T30758 V30758 Logic.eq_refl.
 have [_ V30731] := join choices phase te s (30731%num) (30756%num) (30755%num) _ _ E30731 H30756 H30755.
 change ((Store.acc (30731%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30757%num) s)) in V30731.
 have H30751 := band_literal choices phase te s (30751%num) (30753%num) 64 _ E30751 T30753 Logic.eq_refl.
 have [T30754 V30754] := CSRZero.CSRZero.node choices phase [::] te s (30754%num) _ E30754 Logic.eq_refl.
 have H30752 := band_wire choices phase te s (30752%num) (21020%num) (30754%num) 64 _ E30752 T21020 T30754 V30754 Logic.eq_refl.
 have [_ V30737] := join choices phase te s (30737%num) (30752%num) (30751%num) _ _ E30737 H30752 H30751.
 change ((Store.acc (30737%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30753%num) s)) in V30737.
 have H30747 := band_literal choices phase te s (30747%num) (30749%num) 64 _ E30747 T30749 Logic.eq_refl.
 have [T30750 V30750] := CSRZero.CSRZero.node choices phase [::] te s (30750%num) _ E30750 Logic.eq_refl.
 have H30748 := band_wire choices phase te s (30748%num) (21020%num) (30750%num) 64 _ E30748 T21020 T30750 V30750 Logic.eq_refl.
 have [_ V30743] := join choices phase te s (30743%num) (30748%num) (30747%num) _ _ E30743 H30748 H30747.
 change ((Store.acc (30743%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30749%num) s)) in V30743.
 have H30770 := band_literal choices phase te s (30770%num) (30772%num) 64 _ E30770 T30772 Logic.eq_refl.
 have [T30774 V30774] := CSRZero.CSRZero.node choices phase [::] te s (30774%num) _ E30774 Logic.eq_refl.
 have H30771 := band_wire choices phase te s (30771%num) (21020%num) (30774%num) 64 _ E30771 T21020 T30774 V30774 Logic.eq_refl.
 have [_ V30769] := join choices phase te s (30769%num) (30771%num) (30770%num) _ _ E30769 H30771 H30770.
 change ((Store.acc (30769%num) s) = merge irq_mask (Store.acc (21020%num) s) (Store.acc (30772%num) s)) in V30769.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (30772%num) (@Eref VarOrder.T (30773%num)) E30772 Logic.eq_refl.
 change ((Store.acc (30772%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V30769.
 have H79060 := band_literal choices phase te s (79072%num) (78921%num) 10 _ E79060 T78909 Logic.eq_refl.
 have [T79061 V79061] := CSRZero.CSRZero.node choices phase [::] te s (79073%num) _ E79061 Logic.eq_refl.
 have H79059 := band_wire choices phase te s (79071%num) (76589%num) (79073%num) 10 _ E79059 T76577 T79061 V79061 Logic.eq_refl.
 have [_ V79057] := join choices phase te s (79069%num) (79072%num) (79071%num) _ _ E79057 H79060 H79059.
 change ((Store.acc (79069%num) s) = direct irq_mask irq_keep (Store.acc (76589%num) s) (Store.acc (78921%num) s)) in V79057.
 have A79062 := CSRPortDecode.CSRPortDecode.right choices phase te s (79074%num) (78898%num) 12 10 (from_nat 10 771) (Bcomp Beq) E79062 T78886.
 have A19680 := CSRPortDecode.CSRPortDecode.right choices phase te s (19680%num) (19671%num) 12 12 (from_nat 12 771) (Bcomp Beq) E19680 T19671.
 have A22012 := CSRPortDecode.CSRPortDecode.right choices phase te s (22012%num) (19671%num) 12 12 (from_nat 12 771) (Bcomp Beq) E22012 T19671.
 have A24174 := CSRPortDecode.CSRPortDecode.right choices phase te s (24174%num) (19671%num) 12 12 (from_nat 12 771) (Bcomp Beq) E24174 T19671.
 have A26379 := CSRPortDecode.CSRPortDecode.right choices phase te s (26379%num) (19671%num) 12 12 (from_nat 12 771) (Bcomp Beq) E26379 T19671.
 have A28549 := CSRPortDecode.CSRPortDecode.right choices phase te s (28549%num) (19671%num) 12 12 (from_nat 12 771) (Bcomp Beq) E28549 T19671.
 have A30712 := CSRPortDecode.CSRPortDecode.right choices phase te s (30712%num) (19671%num) 12 12 (from_nat 12 771) (Bcomp Beq) E30712 T19671.
 have T79062 : TE.vtyp (79074%num) te = Fuint 1 := proj1 E79062.
 have Gate := gate choices phase te s (79070%num) (79019%num) (79074%num) E79058 T79007 T79062.
 rewrite A79062 in Gate.
 exact (conj V30720 (conj V30726 (conj V30731 (conj V30737 (conj V30743 (conj V30769 (conj V79057 (conj A19680 (conj A22012 (conj A24174 (conj A26379 (conj A28549 (conj A30712 (conj Gate (node_size choices phase te s (21020%num) _ E21020 T21020))))))))))))))).
Qed.

Definition medeleg_effects (s : Store.t) :=
 (Store.acc (30784%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (30790%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (30795%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (30801%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (30807%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (30828%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (79207%num) s) = direct exc_mask exc_keep (Store.acc (76591%num) s) (Store.acc (78921%num) s) /\
 (Store.acc (19684%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770))) /\
 (Store.acc (22016%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770))) /\
 (Store.acc (24178%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770))) /\
 (Store.acc (26383%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770))) /\
 (Store.acc (28553%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770))) /\
 (Store.acc (30776%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770))) /\
 (Store.acc (79208%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 770))) /\
 size (Store.acc (21023%num) s) = 64.
Lemma medeleg_masks choices phase te s :
 equations choices phase te s medeleg_slice -> widths te medeleg_widths ->
 medeleg_effects s.
Proof.
 move=> E T.
 destruct E as [E30825 E].
 destruct E as [E30824 E].
 destruct E as [E30823 E].
 destruct E as [E30784 E].
 destruct E as [E30765 E].
 destruct E as [E30822 E].
 destruct E as [E30821 E].
 destruct E as [E30820 E].
 destruct E as [E30790 E].
 destruct E as [E30761 E].
 destruct E as [E30819 E].
 destruct E as [E30818 E].
 destruct E as [E30817 E].
 destruct E as [E30795 E].
 destruct E as [E30757 E].
 destruct E as [E30816 E].
 destruct E as [E30815 E].
 destruct E as [E30814 E].
 destruct E as [E30801 E].
 destruct E as [E30753 E].
 destruct E as [E30813 E].
 destruct E as [E30812 E].
 destruct E as [E30811 E].
 destruct E as [E30807 E].
 destruct E as [E30749 E].
 destruct E as [E30832 E].
 destruct E as [E30830 E].
 destruct E as [E30829 E].
 destruct E as [E30828 E].
 destruct E as [E30831 E].
 destruct E as [E30773 E].
 destruct E as [E79199 E].
 destruct E as [E79197 E].
 destruct E as [E79198 E].
 destruct E as [E79195 E].
 destruct E as [E78909 E].
 destruct E as [E21023 E].
 destruct E as [E79196 E].
 destruct E as [E79200 E].
 destruct E as [E19684 E].
 destruct E as [E22016 E].
 destruct E as [E24178 E].
 destruct E as [E26383 E].
 destruct E as [E28553 E].
 destruct E as [E30776 E].
 destruct T as [T76579 T].
 destruct T as [T21023 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T30831 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H30823 := band_literal choices phase te s (30823%num) (30765%num) 64 _ E30823 T30765 Logic.eq_refl.
 have [T30825 V30825] := CSRZero.CSRZero.node choices phase [::] te s (30825%num) _ E30825 Logic.eq_refl.
 have H30824 := band_wire choices phase te s (30824%num) (21023%num) (30825%num) 64 _ E30824 T21023 T30825 V30825 Logic.eq_refl.
 have [_ V30784] := join choices phase te s (30784%num) (30824%num) (30823%num) _ _ E30784 H30824 H30823.
 change ((Store.acc (30784%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30765%num) s)) in V30784.
 have H30820 := band_literal choices phase te s (30820%num) (30761%num) 64 _ E30820 T30761 Logic.eq_refl.
 have [T30822 V30822] := CSRZero.CSRZero.node choices phase [::] te s (30822%num) _ E30822 Logic.eq_refl.
 have H30821 := band_wire choices phase te s (30821%num) (21023%num) (30822%num) 64 _ E30821 T21023 T30822 V30822 Logic.eq_refl.
 have [_ V30790] := join choices phase te s (30790%num) (30821%num) (30820%num) _ _ E30790 H30821 H30820.
 change ((Store.acc (30790%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30761%num) s)) in V30790.
 have H30817 := band_literal choices phase te s (30817%num) (30757%num) 64 _ E30817 T30757 Logic.eq_refl.
 have [T30819 V30819] := CSRZero.CSRZero.node choices phase [::] te s (30819%num) _ E30819 Logic.eq_refl.
 have H30818 := band_wire choices phase te s (30818%num) (21023%num) (30819%num) 64 _ E30818 T21023 T30819 V30819 Logic.eq_refl.
 have [_ V30795] := join choices phase te s (30795%num) (30818%num) (30817%num) _ _ E30795 H30818 H30817.
 change ((Store.acc (30795%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30757%num) s)) in V30795.
 have H30814 := band_literal choices phase te s (30814%num) (30753%num) 64 _ E30814 T30753 Logic.eq_refl.
 have [T30816 V30816] := CSRZero.CSRZero.node choices phase [::] te s (30816%num) _ E30816 Logic.eq_refl.
 have H30815 := band_wire choices phase te s (30815%num) (21023%num) (30816%num) 64 _ E30815 T21023 T30816 V30816 Logic.eq_refl.
 have [_ V30801] := join choices phase te s (30801%num) (30815%num) (30814%num) _ _ E30801 H30815 H30814.
 change ((Store.acc (30801%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30753%num) s)) in V30801.
 have H30811 := band_literal choices phase te s (30811%num) (30749%num) 64 _ E30811 T30749 Logic.eq_refl.
 have [T30813 V30813] := CSRZero.CSRZero.node choices phase [::] te s (30813%num) _ E30813 Logic.eq_refl.
 have H30812 := band_wire choices phase te s (30812%num) (21023%num) (30813%num) 64 _ E30812 T21023 T30813 V30813 Logic.eq_refl.
 have [_ V30807] := join choices phase te s (30807%num) (30812%num) (30811%num) _ _ E30807 H30812 H30811.
 change ((Store.acc (30807%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30749%num) s)) in V30807.
 have H30829 := band_literal choices phase te s (30829%num) (30831%num) 64 _ E30829 T30831 Logic.eq_refl.
 have [T30832 V30832] := CSRZero.CSRZero.node choices phase [::] te s (30832%num) _ E30832 Logic.eq_refl.
 have H30830 := band_wire choices phase te s (30830%num) (21023%num) (30832%num) 64 _ E30830 T21023 T30832 V30832 Logic.eq_refl.
 have [_ V30828] := join choices phase te s (30828%num) (30830%num) (30829%num) _ _ E30828 H30830 H30829.
 change ((Store.acc (30828%num) s) = merge exc_mask (Store.acc (21023%num) s) (Store.acc (30831%num) s)) in V30828.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (30831%num) (@Eref VarOrder.T (30773%num)) E30831 Logic.eq_refl.
 change ((Store.acc (30831%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V30828.
 have H79198 := band_literal choices phase te s (79210%num) (78921%num) 16 _ E79198 T78909 Logic.eq_refl.
 have [T79199 V79199] := CSRZero.CSRZero.node choices phase [::] te s (79211%num) _ E79199 Logic.eq_refl.
 have H79197 := band_wire choices phase te s (79209%num) (76591%num) (79211%num) 16 _ E79197 T76579 T79199 V79199 Logic.eq_refl.
 have [_ V79195] := join choices phase te s (79207%num) (79210%num) (79209%num) _ _ E79195 H79198 H79197.
 change ((Store.acc (79207%num) s) = direct exc_mask exc_keep (Store.acc (76591%num) s) (Store.acc (78921%num) s)) in V79195.
 have A79200 := CSRPortDecode.CSRPortDecode.right choices phase te s (79212%num) (78898%num) 12 10 (from_nat 10 770) (Bcomp Beq) E79200 T78886.
 have A19684 := CSRPortDecode.CSRPortDecode.right choices phase te s (19684%num) (19671%num) 12 12 (from_nat 12 770) (Bcomp Beq) E19684 T19671.
 have A22016 := CSRPortDecode.CSRPortDecode.right choices phase te s (22016%num) (19671%num) 12 12 (from_nat 12 770) (Bcomp Beq) E22016 T19671.
 have A24178 := CSRPortDecode.CSRPortDecode.right choices phase te s (24178%num) (19671%num) 12 12 (from_nat 12 770) (Bcomp Beq) E24178 T19671.
 have A26383 := CSRPortDecode.CSRPortDecode.right choices phase te s (26383%num) (19671%num) 12 12 (from_nat 12 770) (Bcomp Beq) E26383 T19671.
 have A28553 := CSRPortDecode.CSRPortDecode.right choices phase te s (28553%num) (19671%num) 12 12 (from_nat 12 770) (Bcomp Beq) E28553 T19671.
 have A30776 := CSRPortDecode.CSRPortDecode.right choices phase te s (30776%num) (19671%num) 12 12 (from_nat 12 770) (Bcomp Beq) E30776 T19671.
 have T79200 : TE.vtyp (79212%num) te = Fuint 1 := proj1 E79200.
 have Gate := gate choices phase te s (79208%num) (79019%num) (79212%num) E79196 T79007 T79200.
 rewrite A79200 in Gate.
 exact (conj V30784 (conj V30790 (conj V30795 (conj V30801 (conj V30807 (conj V30828 (conj V79195 (conj A19684 (conj A22016 (conj A24178 (conj A26383 (conj A28553 (conj A30776 (conj Gate (node_size choices phase te s (21023%num) _ E21023 T21023))))))))))))))).
Qed.

End CSRPortGuardMasks.

Module CSRPortGuardLocal.
Import CSRPortReserved.CSRPortReserved.
Import CSRPortALU.CSRPortALU CSRPortGuardMasks.
Definition facts (s : Store.t) :=
 operands s /\ mepc_effects s /\ mtvec_effects s /\ mideleg_effects s /\ medeleg_effects s.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortGuardSourceCones.widths te (xs ++ ys) -> CSRPortGuardSourceCones.widths te xs /\ CSRPortGuardSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortGuardSourceEvaluation.view choices phase te start s -> operands s -> facts s.
Proof.
 move=> [_ [W [E0 [E1 [E2 E3]]]]] Common.
 have [Types Ws] := widths_cat te CSRPortGuardSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortGuardSourceCones.mepc_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortGuardSourceCones.mtvec_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortGuardSourceCones.mideleg_widths _ Last.

 exact (conj Common
  (conj (mepc_masks choices phase te s E0 W0)
  (conj (mtvec_masks choices phase te s E1 W1)
  (conj (mideleg_masks choices phase te s E2 W2)
        (medeleg_masks choices phase te s E3 W3))))).
Qed.
Definition good states :=
 match LoCircuit.LoCircuit.state_at [::] states with
 | Some state => facts (LoCircuit.LoCircuit.current_values state)
 | None => False
 end.
Lemma evaluation choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 good states.
Proof.
 move=> Eval. have Shared := CSRPortLocal.CSRPortLocal.evaluation choices phase previous sample resetting states Eval. move: Eval.
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>LoCircuit.LoCircuit.explicit (LoCircuit.LoCircuit.port_type p)) lo_module_0_ports && all LoCircuit.LoCircuit.supported lo_module_0_stmts &&
 uniq (map LoCircuit.LoCircuit.port_id lo_module_0_ports ++ flatten (map LoCircuit.LoCircuit.declared lo_module_0_stmts)) &&
 uniq (flatten (map LoCircuit.LoCircuit.drivers lo_module_0_stmts)) && LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample) in Run; last discriminate.
 have /andP[_ Valid] := Guard.
 set prev := (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) in Run.
 case Init:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev
 (LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
 (LoCircuit.LoCircuit.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 case Settle:(LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::lo_module_0]
 (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
 (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)
 (fun child path inputs => LoFormalCircuit.LoFormalCircuit.eval_module choices phase 0 [::lo_module_0] child path previous inputs resetting)
 (size (LoCircuit.LoCircuit.pending lo_module_0_stmts)) (LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) start
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id (filter (fun q=>~~ LoCircuit.LoCircuit.is_input q) lo_module_0_ports)) known) in Run; last discriminate.
 have View := CSRPortGuardSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - move: Run Shared => [<-] Shared. exact (settled choices phase te start s View (proj1 Shared)).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run Shared => [<-] Shared. exact (settled choices phase te start s View (proj1 Shared)).
Qed.
Print Assumptions evaluation.
End CSRPortGuardLocal.
