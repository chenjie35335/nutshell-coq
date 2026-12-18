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
Module CSRPortMasks.

Definition mscratch_effects (s : Store.t) :=
 (Store.acc (41428%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (41434%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (41439%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (41445%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (41451%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (41482%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79036%num) s) = (Store.acc (78909%num) s) /\
 (Store.acc (20442%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832))) /\
 (Store.acc (22774%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832))) /\
 (Store.acc (24936%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832))) /\
 (Store.acc (27141%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832))) /\
 (Store.acc (29311%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832))) /\
 (Store.acc (41420%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 832))) /\
 (Store.acc (79037%num) s) = run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 832))).
Lemma mscratch_masks choices phase te s :
 equations choices phase te s mscratch_slice -> widths te mscratch_widths ->
 mscratch_effects s.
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
 have H41477 := full choices phase te s (41477%num) E41477.
 have H41479 := full choices phase te s (41479%num) E41479.
 have H41478 := inverse choices phase te s (41478%num) (41479%num) _ E41478 H41479.
 have H41476 := retained choices phase te s (41476%num) (21510%num) (41478%num) E41476 T21510 H41478.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H41475 := applied choices phase te s (41475%num) (30765%num) (41477%num) E41475 T30765 W30765 H41477.
 have [_ V41428] := join choices phase te s (41428%num) (41476%num) (41475%num) _ _ E41428 H41476 H41475.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V41428.
 have H41472 := full choices phase te s (41472%num) E41472.
 have H41474 := full choices phase te s (41474%num) E41474.
 have H41473 := inverse choices phase te s (41473%num) (41474%num) _ E41473 H41474.
 have H41471 := retained choices phase te s (41471%num) (21510%num) (41473%num) E41471 T21510 H41473.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H41470 := applied choices phase te s (41470%num) (30761%num) (41472%num) E41470 T30761 W30761 H41472.
 have [_ V41434] := join choices phase te s (41434%num) (41471%num) (41470%num) _ _ E41434 H41471 H41470.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V41434.
 have H41467 := full choices phase te s (41467%num) E41467.
 have H41469 := full choices phase te s (41469%num) E41469.
 have H41468 := inverse choices phase te s (41468%num) (41469%num) _ E41468 H41469.
 have H41466 := retained choices phase te s (41466%num) (21510%num) (41468%num) E41466 T21510 H41468.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H41465 := applied choices phase te s (41465%num) (30757%num) (41467%num) E41465 T30757 W30757 H41467.
 have [_ V41439] := join choices phase te s (41439%num) (41466%num) (41465%num) _ _ E41439 H41466 H41465.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V41439.
 have H41462 := full choices phase te s (41462%num) E41462.
 have H41464 := full choices phase te s (41464%num) E41464.
 have H41463 := inverse choices phase te s (41463%num) (41464%num) _ E41463 H41464.
 have H41461 := retained choices phase te s (41461%num) (21510%num) (41463%num) E41461 T21510 H41463.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H41460 := applied choices phase te s (41460%num) (30753%num) (41462%num) E41460 T30753 W30753 H41462.
 have [_ V41445] := join choices phase te s (41445%num) (41461%num) (41460%num) _ _ E41445 H41461 H41460.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V41445.
 have H41457 := full choices phase te s (41457%num) E41457.
 have H41459 := full choices phase te s (41459%num) E41459.
 have H41458 := inverse choices phase te s (41458%num) (41459%num) _ E41458 H41459.
 have H41456 := retained choices phase te s (41456%num) (21510%num) (41458%num) E41456 T21510 H41458.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H41455 := applied choices phase te s (41455%num) (30749%num) (41457%num) E41455 T30749 W30749 H41457.
 have [_ V41451] := join choices phase te s (41451%num) (41456%num) (41455%num) _ _ E41451 H41456 H41455.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V41451.
 have H41485 := full choices phase te s (41485%num) E41485.
 have H41488 := full choices phase te s (41488%num) E41488.
 have H41487 := inverse choices phase te s (41487%num) (41488%num) _ E41487 H41488.
 have H41484 := retained choices phase te s (41484%num) (21510%num) (41487%num) E41484 T21510 H41487.
 have W41486 := node_size choices phase te s (41486%num) _ E41486 T41486.
 have H41483 := applied choices phase te s (41483%num) (41486%num) (41485%num) E41483 T41486 W41486 H41485.
 have [_ V41482] := join choices phase te s (41482%num) (41484%num) (41483%num) _ _ E41482 H41484 H41483.
 rewrite left_id /norm (dut_fit_at_width _ _ W41486) in V41482.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41486%num) (@Eref VarOrder.T (30773%num)) E41486 Logic.eq_refl.
 change ((Store.acc (41486%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41482.
 have H79041 := full choices phase te s (79041%num) E79041.
 have H79040 := inverse choices phase te s (79040%num) (79041%num) _ E79040 H79041.
 have H79038 := retained choices phase te s (79038%num) (76585%num) (79040%num) E79038 T76585 H79040.
 have W78909 := node_size choices phase te s (78909%num) _ E78909 T78909.
 have H79039 := applied choices phase te s (79039%num) (78909%num) (79041%num) E79039 T78909 W78909 H79041.
 have [_ V79036] := join choices phase te s (79036%num) (79039%num) (79038%num) _ _ E79036 H79039 H79038.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79036.
 have A79042 := CSRPortDecode.CSRPortDecode.right choices phase te s (79042%num) (78886%num) 12 10 (from_nat 10 832) (Bcomp Beq) E79042 T78886.
 have A20442 := CSRPortDecode.CSRPortDecode.right choices phase te s (20442%num) (19671%num) 12 12 (from_nat 12 832) (Bcomp Beq) E20442 T19671.
 have A22774 := CSRPortDecode.CSRPortDecode.right choices phase te s (22774%num) (19671%num) 12 12 (from_nat 12 832) (Bcomp Beq) E22774 T19671.
 have A24936 := CSRPortDecode.CSRPortDecode.right choices phase te s (24936%num) (19671%num) 12 12 (from_nat 12 832) (Bcomp Beq) E24936 T19671.
 have A27141 := CSRPortDecode.CSRPortDecode.right choices phase te s (27141%num) (19671%num) 12 12 (from_nat 12 832) (Bcomp Beq) E27141 T19671.
 have A29311 := CSRPortDecode.CSRPortDecode.right choices phase te s (29311%num) (19671%num) 12 12 (from_nat 12 832) (Bcomp Beq) E29311 T19671.
 have A41420 := CSRPortDecode.CSRPortDecode.right choices phase te s (41420%num) (19671%num) 12 12 (from_nat 12 832) (Bcomp Beq) E41420 T19671.
 have T79042 : TE.vtyp (79042%num) te = Fuint 1 := proj1 E79042.
 have Gate := gate choices phase te s (79037%num) (79007%num) (79042%num) E79037 T79007 T79042.
 rewrite A79042 in Gate.
 exact (conj V41428 (conj V41434 (conj V41439 (conj V41445 (conj V41451 (conj V41482 (conj V79036 (conj A20442 (conj A22774 (conj A24936 (conj A27141 (conj A29311 (conj A41420 Gate))))))))))))).
Qed.

Definition sscratch_effects (s : Store.t) :=
 (Store.acc (31201%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (31207%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (31212%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (31218%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (31224%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (31255%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79201%num) s) = (Store.acc (78909%num) s) /\
 (Store.acc (19717%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320))) /\
 (Store.acc (22049%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320))) /\
 (Store.acc (24211%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320))) /\
 (Store.acc (26416%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320))) /\
 (Store.acc (28586%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320))) /\
 (Store.acc (31193%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 320))) /\
 (Store.acc (79202%num) s) = run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78886%num) s) (literal 9 (from_nat 9 320))).
Lemma sscratch_masks choices phase te s :
 equations choices phase te s sscratch_slice -> widths te sscratch_widths ->
 sscratch_effects s.
Proof.
 move=> E T.
 destruct E as [E31250 E].
 destruct E as [E31252 E].
 destruct E as [E31251 E].
 destruct E as [E31249 E].
 destruct E as [E31248 E].
 destruct E as [E31201 E].
 destruct E as [E30765 E].
 destruct E as [E31245 E].
 destruct E as [E31247 E].
 destruct E as [E31246 E].
 destruct E as [E31244 E].
 destruct E as [E31243 E].
 destruct E as [E31207 E].
 destruct E as [E30761 E].
 destruct E as [E31240 E].
 destruct E as [E31242 E].
 destruct E as [E31241 E].
 destruct E as [E31239 E].
 destruct E as [E31238 E].
 destruct E as [E31212 E].
 destruct E as [E30757 E].
 destruct E as [E31235 E].
 destruct E as [E31237 E].
 destruct E as [E31236 E].
 destruct E as [E31234 E].
 destruct E as [E31233 E].
 destruct E as [E31218 E].
 destruct E as [E30753 E].
 destruct E as [E31230 E].
 destruct E as [E31232 E].
 destruct E as [E31231 E].
 destruct E as [E31229 E].
 destruct E as [E31228 E].
 destruct E as [E31224 E].
 destruct E as [E30749 E].
 destruct E as [E31258 E].
 destruct E as [E31261 E].
 destruct E as [E31260 E].
 destruct E as [E31257 E].
 destruct E as [E31256 E].
 destruct E as [E31255 E].
 destruct E as [E31259 E].
 destruct E as [E30773 E].
 destruct E as [E79206 E].
 destruct E as [E79205 E].
 destruct E as [E79203 E].
 destruct E as [E79204 E].
 destruct E as [E79201 E].
 destruct E as [E78909 E].
 destruct E as [E79202 E].
 destruct E as [E79207 E].
 destruct E as [E19717 E].
 destruct E as [E22049 E].
 destruct E as [E24211 E].
 destruct E as [E26416 E].
 destruct E as [E28586 E].
 destruct E as [E31193 E].
 destruct T as [T76555 T].
 destruct T as [T21044 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T31259 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H31250 := full choices phase te s (31250%num) E31250.
 have H31252 := full choices phase te s (31252%num) E31252.
 have H31251 := inverse choices phase te s (31251%num) (31252%num) _ E31251 H31252.
 have H31249 := retained choices phase te s (31249%num) (21044%num) (31251%num) E31249 T21044 H31251.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H31248 := applied choices phase te s (31248%num) (30765%num) (31250%num) E31248 T30765 W30765 H31250.
 have [_ V31201] := join choices phase te s (31201%num) (31249%num) (31248%num) _ _ E31201 H31249 H31248.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V31201.
 have H31245 := full choices phase te s (31245%num) E31245.
 have H31247 := full choices phase te s (31247%num) E31247.
 have H31246 := inverse choices phase te s (31246%num) (31247%num) _ E31246 H31247.
 have H31244 := retained choices phase te s (31244%num) (21044%num) (31246%num) E31244 T21044 H31246.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H31243 := applied choices phase te s (31243%num) (30761%num) (31245%num) E31243 T30761 W30761 H31245.
 have [_ V31207] := join choices phase te s (31207%num) (31244%num) (31243%num) _ _ E31207 H31244 H31243.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V31207.
 have H31240 := full choices phase te s (31240%num) E31240.
 have H31242 := full choices phase te s (31242%num) E31242.
 have H31241 := inverse choices phase te s (31241%num) (31242%num) _ E31241 H31242.
 have H31239 := retained choices phase te s (31239%num) (21044%num) (31241%num) E31239 T21044 H31241.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H31238 := applied choices phase te s (31238%num) (30757%num) (31240%num) E31238 T30757 W30757 H31240.
 have [_ V31212] := join choices phase te s (31212%num) (31239%num) (31238%num) _ _ E31212 H31239 H31238.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V31212.
 have H31235 := full choices phase te s (31235%num) E31235.
 have H31237 := full choices phase te s (31237%num) E31237.
 have H31236 := inverse choices phase te s (31236%num) (31237%num) _ E31236 H31237.
 have H31234 := retained choices phase te s (31234%num) (21044%num) (31236%num) E31234 T21044 H31236.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H31233 := applied choices phase te s (31233%num) (30753%num) (31235%num) E31233 T30753 W30753 H31235.
 have [_ V31218] := join choices phase te s (31218%num) (31234%num) (31233%num) _ _ E31218 H31234 H31233.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V31218.
 have H31230 := full choices phase te s (31230%num) E31230.
 have H31232 := full choices phase te s (31232%num) E31232.
 have H31231 := inverse choices phase te s (31231%num) (31232%num) _ E31231 H31232.
 have H31229 := retained choices phase te s (31229%num) (21044%num) (31231%num) E31229 T21044 H31231.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H31228 := applied choices phase te s (31228%num) (30749%num) (31230%num) E31228 T30749 W30749 H31230.
 have [_ V31224] := join choices phase te s (31224%num) (31229%num) (31228%num) _ _ E31224 H31229 H31228.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V31224.
 have H31258 := full choices phase te s (31258%num) E31258.
 have H31261 := full choices phase te s (31261%num) E31261.
 have H31260 := inverse choices phase te s (31260%num) (31261%num) _ E31260 H31261.
 have H31257 := retained choices phase te s (31257%num) (21044%num) (31260%num) E31257 T21044 H31260.
 have W31259 := node_size choices phase te s (31259%num) _ E31259 T31259.
 have H31256 := applied choices phase te s (31256%num) (31259%num) (31258%num) E31256 T31259 W31259 H31258.
 have [_ V31255] := join choices phase te s (31255%num) (31257%num) (31256%num) _ _ E31255 H31257 H31256.
 rewrite left_id /norm (dut_fit_at_width _ _ W31259) in V31255.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (31259%num) (@Eref VarOrder.T (30773%num)) E31259 Logic.eq_refl.
 change ((Store.acc (31259%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V31255.
 have H79206 := full choices phase te s (79206%num) E79206.
 have H79205 := inverse choices phase te s (79205%num) (79206%num) _ E79205 H79206.
 have H79203 := retained choices phase te s (79203%num) (76555%num) (79205%num) E79203 T76555 H79205.
 have W78909 := node_size choices phase te s (78909%num) _ E78909 T78909.
 have H79204 := applied choices phase te s (79204%num) (78909%num) (79206%num) E79204 T78909 W78909 H79206.
 have [_ V79201] := join choices phase te s (79201%num) (79204%num) (79203%num) _ _ E79201 H79204 H79203.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79201.
 have A79207 := CSRPortDecode.CSRPortDecode.right choices phase te s (79207%num) (78886%num) 12 9 (from_nat 9 320) (Bcomp Beq) E79207 T78886.
 have A19717 := CSRPortDecode.CSRPortDecode.right choices phase te s (19717%num) (19671%num) 12 12 (from_nat 12 320) (Bcomp Beq) E19717 T19671.
 have A22049 := CSRPortDecode.CSRPortDecode.right choices phase te s (22049%num) (19671%num) 12 12 (from_nat 12 320) (Bcomp Beq) E22049 T19671.
 have A24211 := CSRPortDecode.CSRPortDecode.right choices phase te s (24211%num) (19671%num) 12 12 (from_nat 12 320) (Bcomp Beq) E24211 T19671.
 have A26416 := CSRPortDecode.CSRPortDecode.right choices phase te s (26416%num) (19671%num) 12 12 (from_nat 12 320) (Bcomp Beq) E26416 T19671.
 have A28586 := CSRPortDecode.CSRPortDecode.right choices phase te s (28586%num) (19671%num) 12 12 (from_nat 12 320) (Bcomp Beq) E28586 T19671.
 have A31193 := CSRPortDecode.CSRPortDecode.right choices phase te s (31193%num) (19671%num) 12 12 (from_nat 12 320) (Bcomp Beq) E31193 T19671.
 have T79207 : TE.vtyp (79207%num) te = Fuint 1 := proj1 E79207.
 have Gate := gate choices phase te s (79202%num) (79007%num) (79207%num) E79202 T79007 T79207.
 rewrite A79207 in Gate.
 exact (conj V31201 (conj V31207 (conj V31212 (conj V31218 (conj V31224 (conj V31255 (conj V79201 (conj A19717 (conj A22049 (conj A24211 (conj A26416 (conj A28586 (conj A31193 Gate))))))))))))).
Qed.

Definition pmpcfg0_effects (s : Store.t) :=
 (Store.acc (37325%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (37331%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (37336%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (37342%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (37348%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (37379%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79008%num) s) = (Store.acc (78909%num) s) /\
 (Store.acc (20165%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928))) /\
 (Store.acc (22497%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928))) /\
 (Store.acc (24659%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928))) /\
 (Store.acc (26864%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928))) /\
 (Store.acc (29034%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928))) /\
 (Store.acc (37317%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 928))) /\
 (Store.acc (79009%num) s) = run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 928))).
Lemma pmpcfg0_masks choices phase te s :
 equations choices phase te s pmpcfg0_slice -> widths te pmpcfg0_widths ->
 pmpcfg0_effects s.
Proof.
 move=> E T.
 destruct E as [E37374 E].
 destruct E as [E37376 E].
 destruct E as [E37375 E].
 destruct E as [E37373 E].
 destruct E as [E37372 E].
 destruct E as [E37325 E].
 destruct E as [E30765 E].
 destruct E as [E37369 E].
 destruct E as [E37371 E].
 destruct E as [E37370 E].
 destruct E as [E37368 E].
 destruct E as [E37367 E].
 destruct E as [E37331 E].
 destruct E as [E30761 E].
 destruct E as [E37364 E].
 destruct E as [E37366 E].
 destruct E as [E37365 E].
 destruct E as [E37363 E].
 destruct E as [E37362 E].
 destruct E as [E37336 E].
 destruct E as [E30757 E].
 destruct E as [E37359 E].
 destruct E as [E37361 E].
 destruct E as [E37360 E].
 destruct E as [E37358 E].
 destruct E as [E37357 E].
 destruct E as [E37342 E].
 destruct E as [E30753 E].
 destruct E as [E37354 E].
 destruct E as [E37356 E].
 destruct E as [E37355 E].
 destruct E as [E37353 E].
 destruct E as [E37352 E].
 destruct E as [E37348 E].
 destruct E as [E30749 E].
 destruct E as [E37382 E].
 destruct E as [E37385 E].
 destruct E as [E37384 E].
 destruct E as [E37381 E].
 destruct E as [E37380 E].
 destruct E as [E37379 E].
 destruct E as [E37383 E].
 destruct E as [E30773 E].
 destruct E as [E79013 E].
 destruct E as [E79012 E].
 destruct E as [E79010 E].
 destruct E as [E79011 E].
 destruct E as [E79008 E].
 destruct E as [E78909 E].
 destruct E as [E79009 E].
 destruct E as [E79014 E].
 destruct E as [E20165 E].
 destruct E as [E22497 E].
 destruct E as [E24659 E].
 destruct E as [E26864 E].
 destruct E as [E29034 E].
 destruct E as [E37317 E].
 destruct T as [T76551 T].
 destruct T as [T21313 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T37383 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H37374 := full choices phase te s (37374%num) E37374.
 have H37376 := full choices phase te s (37376%num) E37376.
 have H37375 := inverse choices phase te s (37375%num) (37376%num) _ E37375 H37376.
 have H37373 := retained choices phase te s (37373%num) (21313%num) (37375%num) E37373 T21313 H37375.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H37372 := applied choices phase te s (37372%num) (30765%num) (37374%num) E37372 T30765 W30765 H37374.
 have [_ V37325] := join choices phase te s (37325%num) (37373%num) (37372%num) _ _ E37325 H37373 H37372.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V37325.
 have H37369 := full choices phase te s (37369%num) E37369.
 have H37371 := full choices phase te s (37371%num) E37371.
 have H37370 := inverse choices phase te s (37370%num) (37371%num) _ E37370 H37371.
 have H37368 := retained choices phase te s (37368%num) (21313%num) (37370%num) E37368 T21313 H37370.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H37367 := applied choices phase te s (37367%num) (30761%num) (37369%num) E37367 T30761 W30761 H37369.
 have [_ V37331] := join choices phase te s (37331%num) (37368%num) (37367%num) _ _ E37331 H37368 H37367.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V37331.
 have H37364 := full choices phase te s (37364%num) E37364.
 have H37366 := full choices phase te s (37366%num) E37366.
 have H37365 := inverse choices phase te s (37365%num) (37366%num) _ E37365 H37366.
 have H37363 := retained choices phase te s (37363%num) (21313%num) (37365%num) E37363 T21313 H37365.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H37362 := applied choices phase te s (37362%num) (30757%num) (37364%num) E37362 T30757 W30757 H37364.
 have [_ V37336] := join choices phase te s (37336%num) (37363%num) (37362%num) _ _ E37336 H37363 H37362.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V37336.
 have H37359 := full choices phase te s (37359%num) E37359.
 have H37361 := full choices phase te s (37361%num) E37361.
 have H37360 := inverse choices phase te s (37360%num) (37361%num) _ E37360 H37361.
 have H37358 := retained choices phase te s (37358%num) (21313%num) (37360%num) E37358 T21313 H37360.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H37357 := applied choices phase te s (37357%num) (30753%num) (37359%num) E37357 T30753 W30753 H37359.
 have [_ V37342] := join choices phase te s (37342%num) (37358%num) (37357%num) _ _ E37342 H37358 H37357.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V37342.
 have H37354 := full choices phase te s (37354%num) E37354.
 have H37356 := full choices phase te s (37356%num) E37356.
 have H37355 := inverse choices phase te s (37355%num) (37356%num) _ E37355 H37356.
 have H37353 := retained choices phase te s (37353%num) (21313%num) (37355%num) E37353 T21313 H37355.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H37352 := applied choices phase te s (37352%num) (30749%num) (37354%num) E37352 T30749 W30749 H37354.
 have [_ V37348] := join choices phase te s (37348%num) (37353%num) (37352%num) _ _ E37348 H37353 H37352.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V37348.
 have H37382 := full choices phase te s (37382%num) E37382.
 have H37385 := full choices phase te s (37385%num) E37385.
 have H37384 := inverse choices phase te s (37384%num) (37385%num) _ E37384 H37385.
 have H37381 := retained choices phase te s (37381%num) (21313%num) (37384%num) E37381 T21313 H37384.
 have W37383 := node_size choices phase te s (37383%num) _ E37383 T37383.
 have H37380 := applied choices phase te s (37380%num) (37383%num) (37382%num) E37380 T37383 W37383 H37382.
 have [_ V37379] := join choices phase te s (37379%num) (37381%num) (37380%num) _ _ E37379 H37381 H37380.
 rewrite left_id /norm (dut_fit_at_width _ _ W37383) in V37379.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (37383%num) (@Eref VarOrder.T (30773%num)) E37383 Logic.eq_refl.
 change ((Store.acc (37383%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V37379.
 have H79013 := full choices phase te s (79013%num) E79013.
 have H79012 := inverse choices phase te s (79012%num) (79013%num) _ E79012 H79013.
 have H79010 := retained choices phase te s (79010%num) (76551%num) (79012%num) E79010 T76551 H79012.
 have W78909 := node_size choices phase te s (78909%num) _ E78909 T78909.
 have H79011 := applied choices phase te s (79011%num) (78909%num) (79013%num) E79011 T78909 W78909 H79013.
 have [_ V79008] := join choices phase te s (79008%num) (79011%num) (79010%num) _ _ E79008 H79011 H79010.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79008.
 have A79014 := CSRPortDecode.CSRPortDecode.right choices phase te s (79014%num) (78886%num) 12 10 (from_nat 10 928) (Bcomp Beq) E79014 T78886.
 have A20165 := CSRPortDecode.CSRPortDecode.right choices phase te s (20165%num) (19671%num) 12 12 (from_nat 12 928) (Bcomp Beq) E20165 T19671.
 have A22497 := CSRPortDecode.CSRPortDecode.right choices phase te s (22497%num) (19671%num) 12 12 (from_nat 12 928) (Bcomp Beq) E22497 T19671.
 have A24659 := CSRPortDecode.CSRPortDecode.right choices phase te s (24659%num) (19671%num) 12 12 (from_nat 12 928) (Bcomp Beq) E24659 T19671.
 have A26864 := CSRPortDecode.CSRPortDecode.right choices phase te s (26864%num) (19671%num) 12 12 (from_nat 12 928) (Bcomp Beq) E26864 T19671.
 have A29034 := CSRPortDecode.CSRPortDecode.right choices phase te s (29034%num) (19671%num) 12 12 (from_nat 12 928) (Bcomp Beq) E29034 T19671.
 have A37317 := CSRPortDecode.CSRPortDecode.right choices phase te s (37317%num) (19671%num) 12 12 (from_nat 12 928) (Bcomp Beq) E37317 T19671.
 have T79014 : TE.vtyp (79014%num) te = Fuint 1 := proj1 E79014.
 have Gate := gate choices phase te s (79009%num) (79007%num) (79014%num) E79009 T79007 T79014.
 rewrite A79014 in Gate.
 exact (conj V37325 (conj V37331 (conj V37336 (conj V37342 (conj V37348 (conj V37379 (conj V79008 (conj A20165 (conj A22497 (conj A24659 (conj A26864 (conj A29034 (conj A37317 Gate))))))))))))).
Qed.

Definition pmpcfg1_effects (s : Store.t) :=
 (Store.acc (37254%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (37260%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (37265%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (37271%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (37277%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (37308%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79043%num) s) = (Store.acc (78909%num) s) /\
 (Store.acc (20160%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929))) /\
 (Store.acc (22492%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929))) /\
 (Store.acc (24654%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929))) /\
 (Store.acc (26859%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929))) /\
 (Store.acc (29029%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929))) /\
 (Store.acc (37246%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 929))) /\
 (Store.acc (79044%num) s) = run_binop Band 1 1 (Store.acc (79007%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78886%num) s) (literal 10 (from_nat 10 929))).
Lemma pmpcfg1_masks choices phase te s :
 equations choices phase te s pmpcfg1_slice -> widths te pmpcfg1_widths ->
 pmpcfg1_effects s.
Proof.
 move=> E T.
 destruct E as [E37303 E].
 destruct E as [E37305 E].
 destruct E as [E37304 E].
 destruct E as [E37302 E].
 destruct E as [E37301 E].
 destruct E as [E37254 E].
 destruct E as [E30765 E].
 destruct E as [E37298 E].
 destruct E as [E37300 E].
 destruct E as [E37299 E].
 destruct E as [E37297 E].
 destruct E as [E37296 E].
 destruct E as [E37260 E].
 destruct E as [E30761 E].
 destruct E as [E37293 E].
 destruct E as [E37295 E].
 destruct E as [E37294 E].
 destruct E as [E37292 E].
 destruct E as [E37291 E].
 destruct E as [E37265 E].
 destruct E as [E30757 E].
 destruct E as [E37288 E].
 destruct E as [E37290 E].
 destruct E as [E37289 E].
 destruct E as [E37287 E].
 destruct E as [E37286 E].
 destruct E as [E37271 E].
 destruct E as [E30753 E].
 destruct E as [E37283 E].
 destruct E as [E37285 E].
 destruct E as [E37284 E].
 destruct E as [E37282 E].
 destruct E as [E37281 E].
 destruct E as [E37277 E].
 destruct E as [E30749 E].
 destruct E as [E37311 E].
 destruct E as [E37314 E].
 destruct E as [E37313 E].
 destruct E as [E37310 E].
 destruct E as [E37309 E].
 destruct E as [E37308 E].
 destruct E as [E37312 E].
 destruct E as [E30773 E].
 destruct E as [E79048 E].
 destruct E as [E79047 E].
 destruct E as [E79045 E].
 destruct E as [E79046 E].
 destruct E as [E79043 E].
 destruct E as [E78909 E].
 destruct E as [E79044 E].
 destruct E as [E79049 E].
 destruct E as [E20160 E].
 destruct E as [E22492 E].
 destruct E as [E24654 E].
 destruct E as [E26859 E].
 destruct E as [E29029 E].
 destruct E as [E37246 E].
 destruct T as [T76549 T].
 destruct T as [T21310 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T37312 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H37303 := full choices phase te s (37303%num) E37303.
 have H37305 := full choices phase te s (37305%num) E37305.
 have H37304 := inverse choices phase te s (37304%num) (37305%num) _ E37304 H37305.
 have H37302 := retained choices phase te s (37302%num) (21310%num) (37304%num) E37302 T21310 H37304.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H37301 := applied choices phase te s (37301%num) (30765%num) (37303%num) E37301 T30765 W30765 H37303.
 have [_ V37254] := join choices phase te s (37254%num) (37302%num) (37301%num) _ _ E37254 H37302 H37301.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V37254.
 have H37298 := full choices phase te s (37298%num) E37298.
 have H37300 := full choices phase te s (37300%num) E37300.
 have H37299 := inverse choices phase te s (37299%num) (37300%num) _ E37299 H37300.
 have H37297 := retained choices phase te s (37297%num) (21310%num) (37299%num) E37297 T21310 H37299.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H37296 := applied choices phase te s (37296%num) (30761%num) (37298%num) E37296 T30761 W30761 H37298.
 have [_ V37260] := join choices phase te s (37260%num) (37297%num) (37296%num) _ _ E37260 H37297 H37296.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V37260.
 have H37293 := full choices phase te s (37293%num) E37293.
 have H37295 := full choices phase te s (37295%num) E37295.
 have H37294 := inverse choices phase te s (37294%num) (37295%num) _ E37294 H37295.
 have H37292 := retained choices phase te s (37292%num) (21310%num) (37294%num) E37292 T21310 H37294.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H37291 := applied choices phase te s (37291%num) (30757%num) (37293%num) E37291 T30757 W30757 H37293.
 have [_ V37265] := join choices phase te s (37265%num) (37292%num) (37291%num) _ _ E37265 H37292 H37291.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V37265.
 have H37288 := full choices phase te s (37288%num) E37288.
 have H37290 := full choices phase te s (37290%num) E37290.
 have H37289 := inverse choices phase te s (37289%num) (37290%num) _ E37289 H37290.
 have H37287 := retained choices phase te s (37287%num) (21310%num) (37289%num) E37287 T21310 H37289.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H37286 := applied choices phase te s (37286%num) (30753%num) (37288%num) E37286 T30753 W30753 H37288.
 have [_ V37271] := join choices phase te s (37271%num) (37287%num) (37286%num) _ _ E37271 H37287 H37286.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V37271.
 have H37283 := full choices phase te s (37283%num) E37283.
 have H37285 := full choices phase te s (37285%num) E37285.
 have H37284 := inverse choices phase te s (37284%num) (37285%num) _ E37284 H37285.
 have H37282 := retained choices phase te s (37282%num) (21310%num) (37284%num) E37282 T21310 H37284.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H37281 := applied choices phase te s (37281%num) (30749%num) (37283%num) E37281 T30749 W30749 H37283.
 have [_ V37277] := join choices phase te s (37277%num) (37282%num) (37281%num) _ _ E37277 H37282 H37281.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V37277.
 have H37311 := full choices phase te s (37311%num) E37311.
 have H37314 := full choices phase te s (37314%num) E37314.
 have H37313 := inverse choices phase te s (37313%num) (37314%num) _ E37313 H37314.
 have H37310 := retained choices phase te s (37310%num) (21310%num) (37313%num) E37310 T21310 H37313.
 have W37312 := node_size choices phase te s (37312%num) _ E37312 T37312.
 have H37309 := applied choices phase te s (37309%num) (37312%num) (37311%num) E37309 T37312 W37312 H37311.
 have [_ V37308] := join choices phase te s (37308%num) (37310%num) (37309%num) _ _ E37308 H37310 H37309.
 rewrite left_id /norm (dut_fit_at_width _ _ W37312) in V37308.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (37312%num) (@Eref VarOrder.T (30773%num)) E37312 Logic.eq_refl.
 change ((Store.acc (37312%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V37308.
 have H79048 := full choices phase te s (79048%num) E79048.
 have H79047 := inverse choices phase te s (79047%num) (79048%num) _ E79047 H79048.
 have H79045 := retained choices phase te s (79045%num) (76549%num) (79047%num) E79045 T76549 H79047.
 have W78909 := node_size choices phase te s (78909%num) _ E78909 T78909.
 have H79046 := applied choices phase te s (79046%num) (78909%num) (79048%num) E79046 T78909 W78909 H79048.
 have [_ V79043] := join choices phase te s (79043%num) (79046%num) (79045%num) _ _ E79043 H79046 H79045.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79043.
 have A79049 := CSRPortDecode.CSRPortDecode.right choices phase te s (79049%num) (78886%num) 12 10 (from_nat 10 929) (Bcomp Beq) E79049 T78886.
 have A20160 := CSRPortDecode.CSRPortDecode.right choices phase te s (20160%num) (19671%num) 12 12 (from_nat 12 929) (Bcomp Beq) E20160 T19671.
 have A22492 := CSRPortDecode.CSRPortDecode.right choices phase te s (22492%num) (19671%num) 12 12 (from_nat 12 929) (Bcomp Beq) E22492 T19671.
 have A24654 := CSRPortDecode.CSRPortDecode.right choices phase te s (24654%num) (19671%num) 12 12 (from_nat 12 929) (Bcomp Beq) E24654 T19671.
 have A26859 := CSRPortDecode.CSRPortDecode.right choices phase te s (26859%num) (19671%num) 12 12 (from_nat 12 929) (Bcomp Beq) E26859 T19671.
 have A29029 := CSRPortDecode.CSRPortDecode.right choices phase te s (29029%num) (19671%num) 12 12 (from_nat 12 929) (Bcomp Beq) E29029 T19671.
 have A37246 := CSRPortDecode.CSRPortDecode.right choices phase te s (37246%num) (19671%num) 12 12 (from_nat 12 929) (Bcomp Beq) E37246 T19671.
 have T79049 : TE.vtyp (79049%num) te = Fuint 1 := proj1 E79049.
 have Gate := gate choices phase te s (79044%num) (79007%num) (79049%num) E79044 T79007 T79049.
 rewrite A79049 in Gate.
 exact (conj V37254 (conj V37260 (conj V37265 (conj V37271 (conj V37277 (conj V37308 (conj V79043 (conj A20160 (conj A22492 (conj A24654 (conj A26859 (conj A29029 (conj A37246 Gate))))))))))))).
Qed.

End CSRPortMasks.
