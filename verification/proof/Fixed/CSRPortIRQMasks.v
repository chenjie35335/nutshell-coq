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
From NutFixed Require Import CSRPortLocal CSRPortReserved CSRPortIRQSources.
Import CSRPortReserved.CSRPortReserved.
Module CSRPortIRQMasks.
Import CSRPortIRQSourceCones CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Definition machine_mask := [::false;true;false;true;false;true;false;true;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
Definition pending_mask := [::true;true;true;true;true;true;true;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
Definition pending_keep := zext 53 (invB [::true;true;true;true;true;true;true;false;true;true;true]).


Definition satp_effects (s : Store.t) :=
 (Store.acc (30913%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (30919%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (30924%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (30930%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (30936%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (30967%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79234%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (19693%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384))) /\
 (Store.acc (22025%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384))) /\
 (Store.acc (24187%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384))) /\
 (Store.acc (26392%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384))) /\
 (Store.acc (28562%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384))) /\
 (Store.acc (30905%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384))) /\
 (Store.acc (79235%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 384))) /\
 size (Store.acc (21029%num) s) = 64.
Lemma satp_masks choices phase te s :
 equations choices phase te s satp_slice -> widths te satp_widths ->
 satp_effects s.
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
 destruct E as [E30962 E].
 destruct E as [E30964 E].
 destruct E as [E30963 E].
 destruct E as [E30961 E].
 destruct E as [E30960 E].
 destruct E as [E30913 E].
 destruct E as [_ E].
 destruct E as [E30957 E].
 destruct E as [E30959 E].
 destruct E as [E30958 E].
 destruct E as [E30956 E].
 destruct E as [E30955 E].
 destruct E as [E30919 E].
 destruct E as [_ E].
 destruct E as [E30952 E].
 destruct E as [E30954 E].
 destruct E as [E30953 E].
 destruct E as [E30951 E].
 destruct E as [E30950 E].
 destruct E as [E30924 E].
 destruct E as [_ E].
 destruct E as [E30947 E].
 destruct E as [E30949 E].
 destruct E as [E30948 E].
 destruct E as [E30946 E].
 destruct E as [E30945 E].
 destruct E as [E30930 E].
 destruct E as [_ E].
 destruct E as [E30942 E].
 destruct E as [E30944 E].
 destruct E as [E30943 E].
 destruct E as [E30941 E].
 destruct E as [E30940 E].
 destruct E as [E30936 E].
 destruct E as [_ E].
 destruct E as [E30970 E].
 destruct E as [E30973 E].
 destruct E as [E30972 E].
 destruct E as [E30969 E].
 destruct E as [E30968 E].
 destruct E as [E30967 E].
 destruct E as [E30971 E].
 destruct E as [E30773 E].
 destruct E as [E79227 E].
 destruct E as [E79226 E].
 destruct E as [E79224 E].
 destruct E as [E79225 E].
 destruct E as [E79222 E].
 destruct E as [_ E].
 destruct E as [E21029 E].
 destruct E as [E79223 E].
 destruct E as [E79228 E].
 destruct E as [E19693 E].
 destruct E as [E22025 E].
 destruct E as [E24187 E].
 destruct E as [E26392 E].
 destruct E as [E28562 E].
 destruct E as [E30905 E].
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
 destruct T as [T76553 T].
 destruct T as [T21029 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T30971 T].
 destruct T as [T78909 T].
 have H30962 := full choices phase te s (30962%num) E30962.
 have H30964 := full choices phase te s (30964%num) E30964.
 have H30963 := inverse choices phase te s (30963%num) (30964%num) _ E30963 H30964.
 have H30961 := retained choices phase te s (30961%num) (21029%num) (30963%num) E30961 T21029 H30963.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H30960 := applied choices phase te s (30960%num) (30765%num) (30962%num) E30960 T30765 W30765 H30962.
 have [_ V30913] := join choices phase te s (30913%num) (30961%num) (30960%num) _ _ E30913 H30961 H30960.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V30913.
 change ((Store.acc (30913%num) s) = (Store.acc (30765%num) s)) in V30913.
 have H30957 := full choices phase te s (30957%num) E30957.
 have H30959 := full choices phase te s (30959%num) E30959.
 have H30958 := inverse choices phase te s (30958%num) (30959%num) _ E30958 H30959.
 have H30956 := retained choices phase te s (30956%num) (21029%num) (30958%num) E30956 T21029 H30958.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H30955 := applied choices phase te s (30955%num) (30761%num) (30957%num) E30955 T30761 W30761 H30957.
 have [_ V30919] := join choices phase te s (30919%num) (30956%num) (30955%num) _ _ E30919 H30956 H30955.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V30919.
 change ((Store.acc (30919%num) s) = (Store.acc (30761%num) s)) in V30919.
 have H30952 := full choices phase te s (30952%num) E30952.
 have H30954 := full choices phase te s (30954%num) E30954.
 have H30953 := inverse choices phase te s (30953%num) (30954%num) _ E30953 H30954.
 have H30951 := retained choices phase te s (30951%num) (21029%num) (30953%num) E30951 T21029 H30953.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H30950 := applied choices phase te s (30950%num) (30757%num) (30952%num) E30950 T30757 W30757 H30952.
 have [_ V30924] := join choices phase te s (30924%num) (30951%num) (30950%num) _ _ E30924 H30951 H30950.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V30924.
 change ((Store.acc (30924%num) s) = (Store.acc (30757%num) s)) in V30924.
 have H30947 := full choices phase te s (30947%num) E30947.
 have H30949 := full choices phase te s (30949%num) E30949.
 have H30948 := inverse choices phase te s (30948%num) (30949%num) _ E30948 H30949.
 have H30946 := retained choices phase te s (30946%num) (21029%num) (30948%num) E30946 T21029 H30948.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H30945 := applied choices phase te s (30945%num) (30753%num) (30947%num) E30945 T30753 W30753 H30947.
 have [_ V30930] := join choices phase te s (30930%num) (30946%num) (30945%num) _ _ E30930 H30946 H30945.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V30930.
 change ((Store.acc (30930%num) s) = (Store.acc (30753%num) s)) in V30930.
 have H30942 := full choices phase te s (30942%num) E30942.
 have H30944 := full choices phase te s (30944%num) E30944.
 have H30943 := inverse choices phase te s (30943%num) (30944%num) _ E30943 H30944.
 have H30941 := retained choices phase te s (30941%num) (21029%num) (30943%num) E30941 T21029 H30943.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H30940 := applied choices phase te s (30940%num) (30749%num) (30942%num) E30940 T30749 W30749 H30942.
 have [_ V30936] := join choices phase te s (30936%num) (30941%num) (30940%num) _ _ E30936 H30941 H30940.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V30936.
 change ((Store.acc (30936%num) s) = (Store.acc (30749%num) s)) in V30936.
 have H30970 := full choices phase te s (30970%num) E30970.
 have H30973 := full choices phase te s (30973%num) E30973.
 have H30972 := inverse choices phase te s (30972%num) (30973%num) _ E30972 H30973.
 have H30969 := retained choices phase te s (30969%num) (21029%num) (30972%num) E30969 T21029 H30972.
 have W30971 := node_size choices phase te s (30971%num) _ E30971 T30971.
 have H30968 := applied choices phase te s (30968%num) (30971%num) (30970%num) E30968 T30971 W30971 H30970.
 have [_ V30967] := join choices phase te s (30967%num) (30969%num) (30968%num) _ _ E30967 H30969 H30968.
 rewrite left_id /norm (dut_fit_at_width _ _ W30971) in V30967.
 change ((Store.acc (30967%num) s) = (Store.acc (30971%num) s)) in V30967.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (30971%num) (@Eref VarOrder.T (30773%num)) E30971 Logic.eq_refl.
 change ((Store.acc (30971%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V30967.
 clear Alias.
 have H79227 := full choices phase te s (79239%num) E79227.
 have H79226 := inverse choices phase te s (79238%num) (79239%num) _ E79226 H79227.
 have H79224 := retained choices phase te s (79236%num) (76565%num) (79238%num) E79224 T76553 H79226.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79225 := applied choices phase te s (79237%num) (78921%num) (79239%num) E79225 T78909 W78909 H79227.
 have [_ V79222] := join choices phase te s (79234%num) (79237%num) (79236%num) _ _ E79222 H79225 H79224.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79222.
 change ((Store.acc (79234%num) s) = (Store.acc (78921%num) s)) in V79222.
 have A79228 := CSRPortDecode.CSRPortDecode.right choices phase te s (79240%num) (78898%num) 12 9 (from_nat 9 384) (Bcomp Beq) E79228 T78886.
 have A19693 := CSRPortDecode.CSRPortDecode.right choices phase te s (19693%num) (19671%num) 12 12 (from_nat 12 384) (Bcomp Beq) E19693 T19671.
 have A22025 := CSRPortDecode.CSRPortDecode.right choices phase te s (22025%num) (19671%num) 12 12 (from_nat 12 384) (Bcomp Beq) E22025 T19671.
 have A24187 := CSRPortDecode.CSRPortDecode.right choices phase te s (24187%num) (19671%num) 12 12 (from_nat 12 384) (Bcomp Beq) E24187 T19671.
 have A26392 := CSRPortDecode.CSRPortDecode.right choices phase te s (26392%num) (19671%num) 12 12 (from_nat 12 384) (Bcomp Beq) E26392 T19671.
 have A28562 := CSRPortDecode.CSRPortDecode.right choices phase te s (28562%num) (19671%num) 12 12 (from_nat 12 384) (Bcomp Beq) E28562 T19671.
 have A30905 := CSRPortDecode.CSRPortDecode.right choices phase te s (30905%num) (19671%num) 12 12 (from_nat 12 384) (Bcomp Beq) E30905 T19671.
 have T79228 : TE.vtyp (79240%num) te = Fuint 1 := proj1 E79228.
 have Gate79223 := gate choices phase te s (79235%num) (79019%num) (79240%num) E79223 T79007 T79228.
 rewrite A79228 in Gate79223.
 exact (conj V30913 (conj V30919 (conj V30924 (conj V30930 (conj V30936 (conj V30967 (conj V79222 (conj A19693 (conj A22025 (conj A24187 (conj A26392 (conj A28562 (conj A30905 (conj Gate79223 (node_size choices phase te s (21029%num) _ E21029 T21029))))))))))))))).
Qed.

Definition misa_effects (s : Store.t) :=
 (Store.acc (41659%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (41665%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (41670%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (41676%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (41682%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (41703%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (79117%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20456%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769))) /\
 (Store.acc (22788%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769))) /\
 (Store.acc (24950%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769))) /\
 (Store.acc (27155%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769))) /\
 (Store.acc (29325%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769))) /\
 (Store.acc (41651%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769))) /\
 (Store.acc (79118%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 769))) /\
 size (Store.acc (20533%num) s) = 64.
Lemma misa_masks choices phase te s :
 equations choices phase te s misa_slice -> widths te misa_widths ->
 misa_effects s.
Proof.
 move=> E T.
 destruct E as [E41700 E].
 destruct E as [E41699 E].
 destruct E as [E41698 E].
 destruct E as [E41659 E].
 destruct E as [E30765 E].
 destruct E as [E41697 E].
 destruct E as [E41696 E].
 destruct E as [E41695 E].
 destruct E as [E41665 E].
 destruct E as [E30761 E].
 destruct E as [E41694 E].
 destruct E as [E41693 E].
 destruct E as [E41692 E].
 destruct E as [E41670 E].
 destruct E as [E30757 E].
 destruct E as [E41691 E].
 destruct E as [E41690 E].
 destruct E as [E41689 E].
 destruct E as [E41676 E].
 destruct E as [E30753 E].
 destruct E as [E41688 E].
 destruct E as [E41687 E].
 destruct E as [E41686 E].
 destruct E as [E41682 E].
 destruct E as [E30749 E].
 destruct E as [E41707 E].
 destruct E as [E41705 E].
 destruct E as [E41704 E].
 destruct E as [E41703 E].
 destruct E as [E41706 E].
 destruct E as [E30773 E].
 destruct E as [E79110 E].
 destruct E as [E79109 E].
 destruct E as [E79107 E].
 destruct E as [E79108 E].
 destruct E as [E79105 E].
 destruct E as [E78909 E].
 destruct E as [E20533 E].
 destruct E as [E79106 E].
 destruct E as [E79111 E].
 destruct E as [E20456 E].
 destruct E as [E22788 E].
 destruct E as [E24950 E].
 destruct E as [E27155 E].
 destruct E as [E29325 E].
 destruct E as [E41651 E].
 destruct T as [T76597 T].
 destruct T as [T20533 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T41706 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H41698 := band_literal choices phase te s (41698%num) (30765%num) 64 _ E41698 T30765 Logic.eq_refl.
 have [T41700 V41700] := CSRZero.CSRZero.node choices phase [::] te s (41700%num) _ E41700 Logic.eq_refl.
 have H41699 := band_wire choices phase te s (41699%num) (20533%num) (41700%num) 64 _ E41699 T20533 T41700 V41700 Logic.eq_refl.
 have [_ V41659] := join choices phase te s (41659%num) (41699%num) (41698%num) _ _ E41659 H41699 H41698.
 change ((Store.acc (41659%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30765%num) s)) in V41659.
 have H41695 := band_literal choices phase te s (41695%num) (30761%num) 64 _ E41695 T30761 Logic.eq_refl.
 have [T41697 V41697] := CSRZero.CSRZero.node choices phase [::] te s (41697%num) _ E41697 Logic.eq_refl.
 have H41696 := band_wire choices phase te s (41696%num) (20533%num) (41697%num) 64 _ E41696 T20533 T41697 V41697 Logic.eq_refl.
 have [_ V41665] := join choices phase te s (41665%num) (41696%num) (41695%num) _ _ E41665 H41696 H41695.
 change ((Store.acc (41665%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30761%num) s)) in V41665.
 have H41692 := band_literal choices phase te s (41692%num) (30757%num) 64 _ E41692 T30757 Logic.eq_refl.
 have [T41694 V41694] := CSRZero.CSRZero.node choices phase [::] te s (41694%num) _ E41694 Logic.eq_refl.
 have H41693 := band_wire choices phase te s (41693%num) (20533%num) (41694%num) 64 _ E41693 T20533 T41694 V41694 Logic.eq_refl.
 have [_ V41670] := join choices phase te s (41670%num) (41693%num) (41692%num) _ _ E41670 H41693 H41692.
 change ((Store.acc (41670%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30757%num) s)) in V41670.
 have H41689 := band_literal choices phase te s (41689%num) (30753%num) 64 _ E41689 T30753 Logic.eq_refl.
 have [T41691 V41691] := CSRZero.CSRZero.node choices phase [::] te s (41691%num) _ E41691 Logic.eq_refl.
 have H41690 := band_wire choices phase te s (41690%num) (20533%num) (41691%num) 64 _ E41690 T20533 T41691 V41691 Logic.eq_refl.
 have [_ V41676] := join choices phase te s (41676%num) (41690%num) (41689%num) _ _ E41676 H41690 H41689.
 change ((Store.acc (41676%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30753%num) s)) in V41676.
 have H41686 := band_literal choices phase te s (41686%num) (30749%num) 64 _ E41686 T30749 Logic.eq_refl.
 have [T41688 V41688] := CSRZero.CSRZero.node choices phase [::] te s (41688%num) _ E41688 Logic.eq_refl.
 have H41687 := band_wire choices phase te s (41687%num) (20533%num) (41688%num) 64 _ E41687 T20533 T41688 V41688 Logic.eq_refl.
 have [_ V41682] := join choices phase te s (41682%num) (41687%num) (41686%num) _ _ E41682 H41687 H41686.
 change ((Store.acc (41682%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (30749%num) s)) in V41682.
 have H41704 := band_literal choices phase te s (41704%num) (41706%num) 64 _ E41704 T41706 Logic.eq_refl.
 have [T41707 V41707] := CSRZero.CSRZero.node choices phase [::] te s (41707%num) _ E41707 Logic.eq_refl.
 have H41705 := band_wire choices phase te s (41705%num) (20533%num) (41707%num) 64 _ E41705 T20533 T41707 V41707 Logic.eq_refl.
 have [_ V41703] := join choices phase te s (41703%num) (41705%num) (41704%num) _ _ E41703 H41705 H41704.
 change ((Store.acc (41703%num) s) = merge (zeros 64) (Store.acc (20533%num) s) (Store.acc (41706%num) s)) in V41703.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41706%num) (@Eref VarOrder.T (30773%num)) E41706 Logic.eq_refl.
 change ((Store.acc (41706%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41703.
 clear Alias.
 have H79110 := full choices phase te s (79122%num) E79110.
 have H79109 := inverse choices phase te s (79121%num) (79122%num) _ E79109 H79110.
 have H79107 := retained choices phase te s (79119%num) (76609%num) (79121%num) E79107 T76597 H79109.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79108 := applied choices phase te s (79120%num) (78921%num) (79122%num) E79108 T78909 W78909 H79110.
 have [_ V79105] := join choices phase te s (79117%num) (79120%num) (79119%num) _ _ E79105 H79108 H79107.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79105.
 change ((Store.acc (79117%num) s) = (Store.acc (78921%num) s)) in V79105.
 have A79111 := CSRPortDecode.CSRPortDecode.right choices phase te s (79123%num) (78898%num) 12 10 (from_nat 10 769) (Bcomp Beq) E79111 T78886.
 have A20456 := CSRPortDecode.CSRPortDecode.right choices phase te s (20456%num) (19671%num) 12 12 (from_nat 12 769) (Bcomp Beq) E20456 T19671.
 have A22788 := CSRPortDecode.CSRPortDecode.right choices phase te s (22788%num) (19671%num) 12 12 (from_nat 12 769) (Bcomp Beq) E22788 T19671.
 have A24950 := CSRPortDecode.CSRPortDecode.right choices phase te s (24950%num) (19671%num) 12 12 (from_nat 12 769) (Bcomp Beq) E24950 T19671.
 have A27155 := CSRPortDecode.CSRPortDecode.right choices phase te s (27155%num) (19671%num) 12 12 (from_nat 12 769) (Bcomp Beq) E27155 T19671.
 have A29325 := CSRPortDecode.CSRPortDecode.right choices phase te s (29325%num) (19671%num) 12 12 (from_nat 12 769) (Bcomp Beq) E29325 T19671.
 have A41651 := CSRPortDecode.CSRPortDecode.right choices phase te s (41651%num) (19671%num) 12 12 (from_nat 12 769) (Bcomp Beq) E41651 T19671.
 have T79111 : TE.vtyp (79123%num) te = Fuint 1 := proj1 E79111.
 have Gate79106 := gate choices phase te s (79118%num) (79019%num) (79123%num) E79106 T79007 T79111.
 rewrite A79111 in Gate79106.
 exact (conj V41659 (conj V41665 (conj V41670 (conj V41676 (conj V41682 (conj V41703 (conj V79105 (conj A20456 (conj A22788 (conj A24950 (conj A27155 (conj A29325 (conj A41651 (conj Gate79106 (node_size choices phase te s (20533%num) _ E20533 T20533))))))))))))))).
Qed.

Definition sie_effects (s : Store.t) :=
 (Store.acc (41558%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (41559%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (41566%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (41567%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (41573%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (41574%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (41581%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (41582%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (41589%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (41590%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (41595%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (41642%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (79146%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (79173%num) s) = direct irq_mask irq_keep (Store.acc (76585%num) s) (Store.acc (78921%num) s) /\
 (Store.acc (19742%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260))) /\
 (Store.acc (20451%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772))) /\
 (Store.acc (22074%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260))) /\
 (Store.acc (22783%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772))) /\
 (Store.acc (24236%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260))) /\
 (Store.acc (24945%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772))) /\
 (Store.acc (26441%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260))) /\
 (Store.acc (27150%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772))) /\
 (Store.acc (28611%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260))) /\
 (Store.acc (29320%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772))) /\
 (Store.acc (31548%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260))) /\
 (Store.acc (41549%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772))) /\
 (Store.acc (79147%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 772))) /\
 (Store.acc (79174%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 260))) /\
 size (Store.acc (21058%num) s) = 64.
Lemma sie_masks choices phase te s :
 equations choices phase te s sie_slice -> widths te sie_widths ->
 sie_effects s.
Proof.
 move=> E T.
 destruct E as [E41639 E].
 destruct E as [E41638 E].
 destruct E as [E41637 E].
 destruct E as [E41558 E].
 destruct E as [E30765 E].
 destruct E as [E41634 E].
 destruct E as [E41636 E].
 destruct E as [E41635 E].
 destruct E as [E41633 E].
 destruct E as [E41632 E].
 destruct E as [E41559 E].
 destruct E as [E41631 E].
 destruct E as [E41630 E].
 destruct E as [E41629 E].
 destruct E as [E41566 E].
 destruct E as [E30761 E].
 destruct E as [E41626 E].
 destruct E as [E41628 E].
 destruct E as [E41627 E].
 destruct E as [E41625 E].
 destruct E as [E41624 E].
 destruct E as [E41567 E].
 destruct E as [E41623 E].
 destruct E as [E41622 E].
 destruct E as [E41621 E].
 destruct E as [E41573 E].
 destruct E as [E30757 E].
 destruct E as [E41618 E].
 destruct E as [E41620 E].
 destruct E as [E41619 E].
 destruct E as [E41617 E].
 destruct E as [E41616 E].
 destruct E as [E41574 E].
 destruct E as [E41615 E].
 destruct E as [E41614 E].
 destruct E as [E41613 E].
 destruct E as [E41581 E].
 destruct E as [E30753 E].
 destruct E as [E41610 E].
 destruct E as [E41612 E].
 destruct E as [E41611 E].
 destruct E as [E41609 E].
 destruct E as [E41608 E].
 destruct E as [E41582 E].
 destruct E as [E41607 E].
 destruct E as [E41606 E].
 destruct E as [E41605 E].
 destruct E as [E41589 E].
 destruct E as [E30749 E].
 destruct E as [E41602 E].
 destruct E as [E41604 E].
 destruct E as [E41603 E].
 destruct E as [E41601 E].
 destruct E as [E41600 E].
 destruct E as [E41590 E].
 destruct E as [E41599 E].
 destruct E as [E41597 E].
 destruct E as [E41596 E].
 destruct E as [E41595 E].
 destruct E as [E41598 E].
 destruct E as [E30773 E].
 destruct E as [E41645 E].
 destruct E as [E41648 E].
 destruct E as [E41647 E].
 destruct E as [E41644 E].
 destruct E as [E41643 E].
 destruct E as [E41642 E].
 destruct E as [E41646 E].
 destruct E as [E79139 E].
 destruct E as [E79138 E].
 destruct E as [E79136 E].
 destruct E as [E79137 E].
 destruct E as [E79134 E].
 destruct E as [E78909 E].
 destruct E as [E79165 E].
 destruct E as [E79163 E].
 destruct E as [E79164 E].
 destruct E as [E79161 E].
 destruct E as [E21058 E].
 destruct E as [E79135 E].
 destruct E as [E79140 E].
 destruct E as [E79162 E].
 destruct E as [E79166 E].
 destruct E as [E19742 E].
 destruct E as [E20451 E].
 destruct E as [E22074 E].
 destruct E as [E22783 E].
 destruct E as [E24236 E].
 destruct E as [E24945 E].
 destruct E as [E26441 E].
 destruct E as [E27150 E].
 destruct E as [E28611 E].
 destruct E as [E29320 E].
 destruct E as [E31548 E].
 destruct E as [E41549 E].
 destruct T as [T76573 T].
 destruct T as [T21058 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T41598 T].
 destruct T as [T30773 T].
 destruct T as [T41646 T].
 destruct T as [T78909 T].
 have H41637 := band_literal choices phase te s (41637%num) (30765%num) 64 _ E41637 T30765 Logic.eq_refl.
 have [T41639 V41639] := CSRZero.CSRZero.node choices phase [::] te s (41639%num) _ E41639 Logic.eq_refl.
 have H41638 := band_wire choices phase te s (41638%num) (21058%num) (41639%num) 64 _ E41638 T21058 T41639 V41639 Logic.eq_refl.
 have [_ V41558] := join choices phase te s (41558%num) (41638%num) (41637%num) _ _ E41558 H41638 H41637.
 change ((Store.acc (41558%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30765%num) s)) in V41558.
 have H41634 : word te s (41634%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41634%num) _ E41634 Logic.eq_refl.
 have H41636 : word te s (41636%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41636%num) _ E41636 Logic.eq_refl.
 have H41635 := inverse choices phase te s (41635%num) (41636%num) _ E41635 H41636.
 have H41633 := meet choices phase te s (41633%num) (21058%num) (41635%num) _ _ E41633 (conj T21058 Logic.eq_refl) H41635.
 have H41632 := meet choices phase te s (41632%num) (30765%num) (41634%num) _ _ E41632 (conj T30765 Logic.eq_refl) H41634.
 have [_ V41559] := join choices phase te s (41559%num) (41633%num) (41632%num) _ _ E41559 H41633 H41632.
 change ((Store.acc (41559%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30765%num) s)) in V41559.
 have H41629 := band_literal choices phase te s (41629%num) (30761%num) 64 _ E41629 T30761 Logic.eq_refl.
 have [T41631 V41631] := CSRZero.CSRZero.node choices phase [::] te s (41631%num) _ E41631 Logic.eq_refl.
 have H41630 := band_wire choices phase te s (41630%num) (21058%num) (41631%num) 64 _ E41630 T21058 T41631 V41631 Logic.eq_refl.
 have [_ V41566] := join choices phase te s (41566%num) (41630%num) (41629%num) _ _ E41566 H41630 H41629.
 change ((Store.acc (41566%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30761%num) s)) in V41566.
 have H41626 : word te s (41626%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41626%num) _ E41626 Logic.eq_refl.
 have H41628 : word te s (41628%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41628%num) _ E41628 Logic.eq_refl.
 have H41627 := inverse choices phase te s (41627%num) (41628%num) _ E41627 H41628.
 have H41625 := meet choices phase te s (41625%num) (21058%num) (41627%num) _ _ E41625 (conj T21058 Logic.eq_refl) H41627.
 have H41624 := meet choices phase te s (41624%num) (30761%num) (41626%num) _ _ E41624 (conj T30761 Logic.eq_refl) H41626.
 have [_ V41567] := join choices phase te s (41567%num) (41625%num) (41624%num) _ _ E41567 H41625 H41624.
 change ((Store.acc (41567%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30761%num) s)) in V41567.
 have H41621 := band_literal choices phase te s (41621%num) (30757%num) 64 _ E41621 T30757 Logic.eq_refl.
 have [T41623 V41623] := CSRZero.CSRZero.node choices phase [::] te s (41623%num) _ E41623 Logic.eq_refl.
 have H41622 := band_wire choices phase te s (41622%num) (21058%num) (41623%num) 64 _ E41622 T21058 T41623 V41623 Logic.eq_refl.
 have [_ V41573] := join choices phase te s (41573%num) (41622%num) (41621%num) _ _ E41573 H41622 H41621.
 change ((Store.acc (41573%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30757%num) s)) in V41573.
 have H41618 : word te s (41618%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41618%num) _ E41618 Logic.eq_refl.
 have H41620 : word te s (41620%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41620%num) _ E41620 Logic.eq_refl.
 have H41619 := inverse choices phase te s (41619%num) (41620%num) _ E41619 H41620.
 have H41617 := meet choices phase te s (41617%num) (21058%num) (41619%num) _ _ E41617 (conj T21058 Logic.eq_refl) H41619.
 have H41616 := meet choices phase te s (41616%num) (30757%num) (41618%num) _ _ E41616 (conj T30757 Logic.eq_refl) H41618.
 have [_ V41574] := join choices phase te s (41574%num) (41617%num) (41616%num) _ _ E41574 H41617 H41616.
 change ((Store.acc (41574%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30757%num) s)) in V41574.
 have H41613 := band_literal choices phase te s (41613%num) (30753%num) 64 _ E41613 T30753 Logic.eq_refl.
 have [T41615 V41615] := CSRZero.CSRZero.node choices phase [::] te s (41615%num) _ E41615 Logic.eq_refl.
 have H41614 := band_wire choices phase te s (41614%num) (21058%num) (41615%num) 64 _ E41614 T21058 T41615 V41615 Logic.eq_refl.
 have [_ V41581] := join choices phase te s (41581%num) (41614%num) (41613%num) _ _ E41581 H41614 H41613.
 change ((Store.acc (41581%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30753%num) s)) in V41581.
 have H41610 : word te s (41610%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41610%num) _ E41610 Logic.eq_refl.
 have H41612 : word te s (41612%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41612%num) _ E41612 Logic.eq_refl.
 have H41611 := inverse choices phase te s (41611%num) (41612%num) _ E41611 H41612.
 have H41609 := meet choices phase te s (41609%num) (21058%num) (41611%num) _ _ E41609 (conj T21058 Logic.eq_refl) H41611.
 have H41608 := meet choices phase te s (41608%num) (30753%num) (41610%num) _ _ E41608 (conj T30753 Logic.eq_refl) H41610.
 have [_ V41582] := join choices phase te s (41582%num) (41609%num) (41608%num) _ _ E41582 H41609 H41608.
 change ((Store.acc (41582%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30753%num) s)) in V41582.
 have H41605 := band_literal choices phase te s (41605%num) (30749%num) 64 _ E41605 T30749 Logic.eq_refl.
 have [T41607 V41607] := CSRZero.CSRZero.node choices phase [::] te s (41607%num) _ E41607 Logic.eq_refl.
 have H41606 := band_wire choices phase te s (41606%num) (21058%num) (41607%num) 64 _ E41606 T21058 T41607 V41607 Logic.eq_refl.
 have [_ V41589] := join choices phase te s (41589%num) (41606%num) (41605%num) _ _ E41589 H41606 H41605.
 change ((Store.acc (41589%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (30749%num) s)) in V41589.
 have H41602 : word te s (41602%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41602%num) _ E41602 Logic.eq_refl.
 have H41604 : word te s (41604%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41604%num) _ E41604 Logic.eq_refl.
 have H41603 := inverse choices phase te s (41603%num) (41604%num) _ E41603 H41604.
 have H41601 := meet choices phase te s (41601%num) (21058%num) (41603%num) _ _ E41601 (conj T21058 Logic.eq_refl) H41603.
 have H41600 := meet choices phase te s (41600%num) (30749%num) (41602%num) _ _ E41600 (conj T30749 Logic.eq_refl) H41602.
 have [_ V41590] := join choices phase te s (41590%num) (41601%num) (41600%num) _ _ E41590 H41601 H41600.
 change ((Store.acc (41590%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (30749%num) s)) in V41590.
 have H41596 := band_literal choices phase te s (41596%num) (41598%num) 64 _ E41596 T41598 Logic.eq_refl.
 have [T41599 V41599] := CSRZero.CSRZero.node choices phase [::] te s (41599%num) _ E41599 Logic.eq_refl.
 have H41597 := band_wire choices phase te s (41597%num) (21058%num) (41599%num) 64 _ E41597 T21058 T41599 V41599 Logic.eq_refl.
 have [_ V41595] := join choices phase te s (41595%num) (41597%num) (41596%num) _ _ E41595 H41597 H41596.
 change ((Store.acc (41595%num) s) = merge irq_mask (Store.acc (21058%num) s) (Store.acc (41598%num) s)) in V41595.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41598%num) (@Eref VarOrder.T (30773%num)) E41598 Logic.eq_refl.
 change ((Store.acc (41598%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41595.
 clear Alias.
 have H41645 : word te s (41645%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41645%num) _ E41645 Logic.eq_refl.
 have H41648 : word te s (41648%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41648%num) _ E41648 Logic.eq_refl.
 have H41647 := inverse choices phase te s (41647%num) (41648%num) _ E41647 H41648.
 have H41644 := meet choices phase te s (41644%num) (21058%num) (41647%num) _ _ E41644 (conj T21058 Logic.eq_refl) H41647.
 have H41643 := meet choices phase te s (41643%num) (41646%num) (41645%num) _ _ E41643 (conj T41646 Logic.eq_refl) H41645.
 have [_ V41642] := join choices phase te s (41642%num) (41644%num) (41643%num) _ _ E41642 H41644 H41643.
 change ((Store.acc (41642%num) s) = merge machine_mask (Store.acc (21058%num) s) (Store.acc (41646%num) s)) in V41642.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41646%num) (@Eref VarOrder.T (30773%num)) E41646 Logic.eq_refl.
 change ((Store.acc (41646%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41642.
 clear Alias.
 have H79139 := full choices phase te s (79151%num) E79139.
 have H79138 := inverse choices phase te s (79150%num) (79151%num) _ E79138 H79139.
 have H79136 := retained choices phase te s (79148%num) (76585%num) (79150%num) E79136 T76573 H79138.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79137 := applied choices phase te s (79149%num) (78921%num) (79151%num) E79137 T78909 W78909 H79139.
 have [_ V79134] := join choices phase te s (79146%num) (79149%num) (79148%num) _ _ E79134 H79137 H79136.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79134.
 change ((Store.acc (79146%num) s) = (Store.acc (78921%num) s)) in V79134.
 have H79164 := band_literal choices phase te s (79176%num) (78921%num) 10 _ E79164 T78909 Logic.eq_refl.
 have [T79165 V79165] := CSRZero.CSRZero.node choices phase [::] te s (79177%num) _ E79165 Logic.eq_refl.
 have H79163 := band_wire choices phase te s (79175%num) (76585%num) (79177%num) 10 _ E79163 T76573 T79165 V79165 Logic.eq_refl.
 have [_ V79161] := join choices phase te s (79173%num) (79176%num) (79175%num) _ _ E79161 H79164 H79163.
 change ((Store.acc (79173%num) s) = direct irq_mask irq_keep (Store.acc (76585%num) s) (Store.acc (78921%num) s)) in V79161.
 have A79140 := CSRPortDecode.CSRPortDecode.right choices phase te s (79152%num) (78898%num) 12 10 (from_nat 10 772) (Bcomp Beq) E79140 T78886.
 have A79166 := CSRPortDecode.CSRPortDecode.right choices phase te s (79178%num) (78898%num) 12 9 (from_nat 9 260) (Bcomp Beq) E79166 T78886.
 have A19742 := CSRPortDecode.CSRPortDecode.right choices phase te s (19742%num) (19671%num) 12 12 (from_nat 12 260) (Bcomp Beq) E19742 T19671.
 have A20451 := CSRPortDecode.CSRPortDecode.right choices phase te s (20451%num) (19671%num) 12 12 (from_nat 12 772) (Bcomp Beq) E20451 T19671.
 have A22074 := CSRPortDecode.CSRPortDecode.right choices phase te s (22074%num) (19671%num) 12 12 (from_nat 12 260) (Bcomp Beq) E22074 T19671.
 have A22783 := CSRPortDecode.CSRPortDecode.right choices phase te s (22783%num) (19671%num) 12 12 (from_nat 12 772) (Bcomp Beq) E22783 T19671.
 have A24236 := CSRPortDecode.CSRPortDecode.right choices phase te s (24236%num) (19671%num) 12 12 (from_nat 12 260) (Bcomp Beq) E24236 T19671.
 have A24945 := CSRPortDecode.CSRPortDecode.right choices phase te s (24945%num) (19671%num) 12 12 (from_nat 12 772) (Bcomp Beq) E24945 T19671.
 have A26441 := CSRPortDecode.CSRPortDecode.right choices phase te s (26441%num) (19671%num) 12 12 (from_nat 12 260) (Bcomp Beq) E26441 T19671.
 have A27150 := CSRPortDecode.CSRPortDecode.right choices phase te s (27150%num) (19671%num) 12 12 (from_nat 12 772) (Bcomp Beq) E27150 T19671.
 have A28611 := CSRPortDecode.CSRPortDecode.right choices phase te s (28611%num) (19671%num) 12 12 (from_nat 12 260) (Bcomp Beq) E28611 T19671.
 have A29320 := CSRPortDecode.CSRPortDecode.right choices phase te s (29320%num) (19671%num) 12 12 (from_nat 12 772) (Bcomp Beq) E29320 T19671.
 have A31548 := CSRPortDecode.CSRPortDecode.right choices phase te s (31548%num) (19671%num) 12 12 (from_nat 12 260) (Bcomp Beq) E31548 T19671.
 have A41549 := CSRPortDecode.CSRPortDecode.right choices phase te s (41549%num) (19671%num) 12 12 (from_nat 12 772) (Bcomp Beq) E41549 T19671.
 have T79140 : TE.vtyp (79152%num) te = Fuint 1 := proj1 E79140.
 have Gate79135 := gate choices phase te s (79147%num) (79019%num) (79152%num) E79135 T79007 T79140.
 rewrite A79140 in Gate79135.
 have T79166 : TE.vtyp (79178%num) te = Fuint 1 := proj1 E79166.
 have Gate79162 := gate choices phase te s (79174%num) (79019%num) (79178%num) E79162 T79007 T79166.
 rewrite A79166 in Gate79162.
 exact (conj V41558 (conj V41559 (conj V41566 (conj V41567 (conj V41573 (conj V41574 (conj V41581 (conj V41582 (conj V41589 (conj V41590 (conj V41595 (conj V41642 (conj V79134 (conj V79161 (conj A19742 (conj A20451 (conj A22074 (conj A22783 (conj A24236 (conj A24945 (conj A26441 (conj A27150 (conj A28611 (conj A29320 (conj A31548 (conj A41549 (conj Gate79135 (conj Gate79162 (node_size choices phase te s (21058%num) _ E21058 T21058))))))))))))))))))))))))))))).
Qed.

Definition sip_effects (s : Store.t) :=
 (Store.acc (41243%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (41244%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30765%num) s) /\
 (Store.acc (41251%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (41252%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30761%num) s) /\
 (Store.acc (41258%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (41259%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30757%num) s) /\
 (Store.acc (41266%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (41267%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30753%num) s) /\
 (Store.acc (41274%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (41275%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30749%num) s) /\
 (Store.acc (41280%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (41327%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30773%num) s) /\
 (Store.acc (78916%num) s) = direct irq_mask irq_keep (Store.acc (76587%num) s) (Store.acc (78921%num) s) /\
 (Store.acc (78924%num) s) = direct pending_mask pending_keep (Store.acc (76587%num) s) (Store.acc (78921%num) s) /\
 (Store.acc (19698%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324))) /\
 (Store.acc (20427%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836))) /\
 (Store.acc (22030%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324))) /\
 (Store.acc (22759%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836))) /\
 (Store.acc (24192%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324))) /\
 (Store.acc (24921%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836))) /\
 (Store.acc (26397%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324))) /\
 (Store.acc (27126%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836))) /\
 (Store.acc (28567%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324))) /\
 (Store.acc (29296%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836))) /\
 (Store.acc (30976%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324))) /\
 (Store.acc (41234%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836))) /\
 (Store.acc (78917%num) s) = run_binop Band 1 1 (Store.acc (78923%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 324))) /\
 (Store.acc (78925%num) s) = run_binop Band 1 1 (Store.acc (78923%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 836))) /\
 size (Store.acc (21032%num) s) = 64.
Lemma sip_masks choices phase te s :
 equations choices phase te s sip_slice -> widths te sip_widths ->
 sip_effects s.
Proof.
 move=> E T.
 destruct E as [E41324 E].
 destruct E as [E41323 E].
 destruct E as [E41322 E].
 destruct E as [E41243 E].
 destruct E as [E30765 E].
 destruct E as [E41319 E].
 destruct E as [E41321 E].
 destruct E as [E41320 E].
 destruct E as [E41318 E].
 destruct E as [E41317 E].
 destruct E as [E41244 E].
 destruct E as [E41316 E].
 destruct E as [E41315 E].
 destruct E as [E41314 E].
 destruct E as [E41251 E].
 destruct E as [E30761 E].
 destruct E as [E41311 E].
 destruct E as [E41313 E].
 destruct E as [E41312 E].
 destruct E as [E41310 E].
 destruct E as [E41309 E].
 destruct E as [E41252 E].
 destruct E as [E41308 E].
 destruct E as [E41307 E].
 destruct E as [E41306 E].
 destruct E as [E41258 E].
 destruct E as [E30757 E].
 destruct E as [E41303 E].
 destruct E as [E41305 E].
 destruct E as [E41304 E].
 destruct E as [E41302 E].
 destruct E as [E41301 E].
 destruct E as [E41259 E].
 destruct E as [E41300 E].
 destruct E as [E41299 E].
 destruct E as [E41298 E].
 destruct E as [E41266 E].
 destruct E as [E30753 E].
 destruct E as [E41295 E].
 destruct E as [E41297 E].
 destruct E as [E41296 E].
 destruct E as [E41294 E].
 destruct E as [E41293 E].
 destruct E as [E41267 E].
 destruct E as [E41292 E].
 destruct E as [E41291 E].
 destruct E as [E41290 E].
 destruct E as [E41274 E].
 destruct E as [E30749 E].
 destruct E as [E41287 E].
 destruct E as [E41289 E].
 destruct E as [E41288 E].
 destruct E as [E41286 E].
 destruct E as [E41285 E].
 destruct E as [E41275 E].
 destruct E as [E41284 E].
 destruct E as [E41282 E].
 destruct E as [E41281 E].
 destruct E as [E41280 E].
 destruct E as [E41283 E].
 destruct E as [E30773 E].
 destruct E as [E41330 E].
 destruct E as [E41333 E].
 destruct E as [E41332 E].
 destruct E as [E41329 E].
 destruct E as [E41328 E].
 destruct E as [E41327 E].
 destruct E as [E41331 E].
 destruct E as [E78908 E].
 destruct E as [E78906 E].
 destruct E as [E78907 E].
 destruct E as [E78904 E].
 destruct E as [E78909 E].
 destruct E as [E78916 E].
 destruct E as [E78914 E].
 destruct E as [E78915 E].
 destruct E as [E78912 E].
 destruct E as [E21032 E].
 destruct E as [E78905 E].
 destruct E as [E78910 E].
 destruct E as [E78913 E].
 destruct E as [E78917 E].
 destruct E as [E19698 E].
 destruct E as [E20427 E].
 destruct E as [E22030 E].
 destruct E as [E22759 E].
 destruct E as [E24192 E].
 destruct E as [E24921 E].
 destruct E as [E26397 E].
 destruct E as [E27126 E].
 destruct E as [E28567 E].
 destruct E as [E29296 E].
 destruct E as [E30976 E].
 destruct E as [E41234 E].
 destruct T as [T76575 T].
 destruct T as [T21032 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T41283 T].
 destruct T as [T30773 T].
 destruct T as [T41331 T].
 destruct T as [T78909 T].
 destruct T as [T78911 T].
 have H41322 := band_literal choices phase te s (41322%num) (30765%num) 64 _ E41322 T30765 Logic.eq_refl.
 have [T41324 V41324] := CSRZero.CSRZero.node choices phase [::] te s (41324%num) _ E41324 Logic.eq_refl.
 have H41323 := band_wire choices phase te s (41323%num) (21032%num) (41324%num) 64 _ E41323 T21032 T41324 V41324 Logic.eq_refl.
 have [_ V41243] := join choices phase te s (41243%num) (41323%num) (41322%num) _ _ E41243 H41323 H41322.
 change ((Store.acc (41243%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30765%num) s)) in V41243.
 have H41319 : word te s (41319%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41319%num) _ E41319 Logic.eq_refl.
 have H41321 : word te s (41321%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41321%num) _ E41321 Logic.eq_refl.
 have H41320 := inverse choices phase te s (41320%num) (41321%num) _ E41320 H41321.
 have H41318 := meet choices phase te s (41318%num) (21032%num) (41320%num) _ _ E41318 (conj T21032 Logic.eq_refl) H41320.
 have H41317 := meet choices phase te s (41317%num) (30765%num) (41319%num) _ _ E41317 (conj T30765 Logic.eq_refl) H41319.
 have [_ V41244] := join choices phase te s (41244%num) (41318%num) (41317%num) _ _ E41244 H41318 H41317.
 change ((Store.acc (41244%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30765%num) s)) in V41244.
 have H41314 := band_literal choices phase te s (41314%num) (30761%num) 64 _ E41314 T30761 Logic.eq_refl.
 have [T41316 V41316] := CSRZero.CSRZero.node choices phase [::] te s (41316%num) _ E41316 Logic.eq_refl.
 have H41315 := band_wire choices phase te s (41315%num) (21032%num) (41316%num) 64 _ E41315 T21032 T41316 V41316 Logic.eq_refl.
 have [_ V41251] := join choices phase te s (41251%num) (41315%num) (41314%num) _ _ E41251 H41315 H41314.
 change ((Store.acc (41251%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30761%num) s)) in V41251.
 have H41311 : word te s (41311%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41311%num) _ E41311 Logic.eq_refl.
 have H41313 : word te s (41313%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41313%num) _ E41313 Logic.eq_refl.
 have H41312 := inverse choices phase te s (41312%num) (41313%num) _ E41312 H41313.
 have H41310 := meet choices phase te s (41310%num) (21032%num) (41312%num) _ _ E41310 (conj T21032 Logic.eq_refl) H41312.
 have H41309 := meet choices phase te s (41309%num) (30761%num) (41311%num) _ _ E41309 (conj T30761 Logic.eq_refl) H41311.
 have [_ V41252] := join choices phase te s (41252%num) (41310%num) (41309%num) _ _ E41252 H41310 H41309.
 change ((Store.acc (41252%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30761%num) s)) in V41252.
 have H41306 := band_literal choices phase te s (41306%num) (30757%num) 64 _ E41306 T30757 Logic.eq_refl.
 have [T41308 V41308] := CSRZero.CSRZero.node choices phase [::] te s (41308%num) _ E41308 Logic.eq_refl.
 have H41307 := band_wire choices phase te s (41307%num) (21032%num) (41308%num) 64 _ E41307 T21032 T41308 V41308 Logic.eq_refl.
 have [_ V41258] := join choices phase te s (41258%num) (41307%num) (41306%num) _ _ E41258 H41307 H41306.
 change ((Store.acc (41258%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30757%num) s)) in V41258.
 have H41303 : word te s (41303%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41303%num) _ E41303 Logic.eq_refl.
 have H41305 : word te s (41305%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41305%num) _ E41305 Logic.eq_refl.
 have H41304 := inverse choices phase te s (41304%num) (41305%num) _ E41304 H41305.
 have H41302 := meet choices phase te s (41302%num) (21032%num) (41304%num) _ _ E41302 (conj T21032 Logic.eq_refl) H41304.
 have H41301 := meet choices phase te s (41301%num) (30757%num) (41303%num) _ _ E41301 (conj T30757 Logic.eq_refl) H41303.
 have [_ V41259] := join choices phase te s (41259%num) (41302%num) (41301%num) _ _ E41259 H41302 H41301.
 change ((Store.acc (41259%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30757%num) s)) in V41259.
 have H41298 := band_literal choices phase te s (41298%num) (30753%num) 64 _ E41298 T30753 Logic.eq_refl.
 have [T41300 V41300] := CSRZero.CSRZero.node choices phase [::] te s (41300%num) _ E41300 Logic.eq_refl.
 have H41299 := band_wire choices phase te s (41299%num) (21032%num) (41300%num) 64 _ E41299 T21032 T41300 V41300 Logic.eq_refl.
 have [_ V41266] := join choices phase te s (41266%num) (41299%num) (41298%num) _ _ E41266 H41299 H41298.
 change ((Store.acc (41266%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30753%num) s)) in V41266.
 have H41295 : word te s (41295%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41295%num) _ E41295 Logic.eq_refl.
 have H41297 : word te s (41297%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41297%num) _ E41297 Logic.eq_refl.
 have H41296 := inverse choices phase te s (41296%num) (41297%num) _ E41296 H41297.
 have H41294 := meet choices phase te s (41294%num) (21032%num) (41296%num) _ _ E41294 (conj T21032 Logic.eq_refl) H41296.
 have H41293 := meet choices phase te s (41293%num) (30753%num) (41295%num) _ _ E41293 (conj T30753 Logic.eq_refl) H41295.
 have [_ V41267] := join choices phase te s (41267%num) (41294%num) (41293%num) _ _ E41267 H41294 H41293.
 change ((Store.acc (41267%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30753%num) s)) in V41267.
 have H41290 := band_literal choices phase te s (41290%num) (30749%num) 64 _ E41290 T30749 Logic.eq_refl.
 have [T41292 V41292] := CSRZero.CSRZero.node choices phase [::] te s (41292%num) _ E41292 Logic.eq_refl.
 have H41291 := band_wire choices phase te s (41291%num) (21032%num) (41292%num) 64 _ E41291 T21032 T41292 V41292 Logic.eq_refl.
 have [_ V41274] := join choices phase te s (41274%num) (41291%num) (41290%num) _ _ E41274 H41291 H41290.
 change ((Store.acc (41274%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (30749%num) s)) in V41274.
 have H41287 : word te s (41287%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41287%num) _ E41287 Logic.eq_refl.
 have H41289 : word te s (41289%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41289%num) _ E41289 Logic.eq_refl.
 have H41288 := inverse choices phase te s (41288%num) (41289%num) _ E41288 H41289.
 have H41286 := meet choices phase te s (41286%num) (21032%num) (41288%num) _ _ E41286 (conj T21032 Logic.eq_refl) H41288.
 have H41285 := meet choices phase te s (41285%num) (30749%num) (41287%num) _ _ E41285 (conj T30749 Logic.eq_refl) H41287.
 have [_ V41275] := join choices phase te s (41275%num) (41286%num) (41285%num) _ _ E41275 H41286 H41285.
 change ((Store.acc (41275%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (30749%num) s)) in V41275.
 have H41281 := band_literal choices phase te s (41281%num) (41283%num) 64 _ E41281 T41283 Logic.eq_refl.
 have [T41284 V41284] := CSRZero.CSRZero.node choices phase [::] te s (41284%num) _ E41284 Logic.eq_refl.
 have H41282 := band_wire choices phase te s (41282%num) (21032%num) (41284%num) 64 _ E41282 T21032 T41284 V41284 Logic.eq_refl.
 have [_ V41280] := join choices phase te s (41280%num) (41282%num) (41281%num) _ _ E41280 H41282 H41281.
 change ((Store.acc (41280%num) s) = merge irq_mask (Store.acc (21032%num) s) (Store.acc (41283%num) s)) in V41280.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41283%num) (@Eref VarOrder.T (30773%num)) E41283 Logic.eq_refl.
 change ((Store.acc (41283%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41280.
 clear Alias.
 have H41330 : word te s (41330%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41330%num) _ E41330 Logic.eq_refl.
 have H41333 : word te s (41333%num) machine_mask := CSRZero.CSRZero.node choices phase [::] te s (41333%num) _ E41333 Logic.eq_refl.
 have H41332 := inverse choices phase te s (41332%num) (41333%num) _ E41332 H41333.
 have H41329 := meet choices phase te s (41329%num) (21032%num) (41332%num) _ _ E41329 (conj T21032 Logic.eq_refl) H41332.
 have H41328 := meet choices phase te s (41328%num) (41331%num) (41330%num) _ _ E41328 (conj T41331 Logic.eq_refl) H41330.
 have [_ V41327] := join choices phase te s (41327%num) (41329%num) (41328%num) _ _ E41327 H41329 H41328.
 change ((Store.acc (41327%num) s) = merge machine_mask (Store.acc (21032%num) s) (Store.acc (41331%num) s)) in V41327.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41331%num) (@Eref VarOrder.T (30773%num)) E41331 Logic.eq_refl.
 change ((Store.acc (41331%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41327.
 clear Alias.
 have H78907 := band_literal choices phase te s (78919%num) (78921%num) 10 _ E78907 T78909 Logic.eq_refl.
 have [T78908 V78908] := CSRZero.CSRZero.node choices phase [::] te s (78920%num) _ E78908 Logic.eq_refl.
 have H78906 := band_wire choices phase te s (78918%num) (76587%num) (78920%num) 10 _ E78906 T76575 T78908 V78908 Logic.eq_refl.
 have [_ V78904] := join choices phase te s (78916%num) (78919%num) (78918%num) _ _ E78904 H78907 H78906.
 change ((Store.acc (78916%num) s) = direct irq_mask irq_keep (Store.acc (76587%num) s) (Store.acc (78921%num) s)) in V78904.
 have H78915 := band_literal choices phase te s (78927%num) (78921%num) 11 _ E78915 T78909 Logic.eq_refl.
 have [T78916 V78916] := CSRZero.CSRZero.node choices phase [::] te s (78928%num) _ E78916 Logic.eq_refl.
 have H78914 := band_wire choices phase te s (78926%num) (76587%num) (78928%num) 11 _ E78914 T76575 T78916 V78916 Logic.eq_refl.
 have [_ V78912] := join choices phase te s (78924%num) (78927%num) (78926%num) _ _ E78912 H78915 H78914.
 change ((Store.acc (78924%num) s) = direct pending_mask pending_keep (Store.acc (76587%num) s) (Store.acc (78921%num) s)) in V78912.
 have A78910 := CSRPortDecode.CSRPortDecode.right choices phase te s (78922%num) (78898%num) 12 9 (from_nat 9 324) (Bcomp Beq) E78910 T78886.
 have A78917 := CSRPortDecode.CSRPortDecode.right choices phase te s (78929%num) (78898%num) 12 10 (from_nat 10 836) (Bcomp Beq) E78917 T78886.
 have A19698 := CSRPortDecode.CSRPortDecode.right choices phase te s (19698%num) (19671%num) 12 12 (from_nat 12 324) (Bcomp Beq) E19698 T19671.
 have A20427 := CSRPortDecode.CSRPortDecode.right choices phase te s (20427%num) (19671%num) 12 12 (from_nat 12 836) (Bcomp Beq) E20427 T19671.
 have A22030 := CSRPortDecode.CSRPortDecode.right choices phase te s (22030%num) (19671%num) 12 12 (from_nat 12 324) (Bcomp Beq) E22030 T19671.
 have A22759 := CSRPortDecode.CSRPortDecode.right choices phase te s (22759%num) (19671%num) 12 12 (from_nat 12 836) (Bcomp Beq) E22759 T19671.
 have A24192 := CSRPortDecode.CSRPortDecode.right choices phase te s (24192%num) (19671%num) 12 12 (from_nat 12 324) (Bcomp Beq) E24192 T19671.
 have A24921 := CSRPortDecode.CSRPortDecode.right choices phase te s (24921%num) (19671%num) 12 12 (from_nat 12 836) (Bcomp Beq) E24921 T19671.
 have A26397 := CSRPortDecode.CSRPortDecode.right choices phase te s (26397%num) (19671%num) 12 12 (from_nat 12 324) (Bcomp Beq) E26397 T19671.
 have A27126 := CSRPortDecode.CSRPortDecode.right choices phase te s (27126%num) (19671%num) 12 12 (from_nat 12 836) (Bcomp Beq) E27126 T19671.
 have A28567 := CSRPortDecode.CSRPortDecode.right choices phase te s (28567%num) (19671%num) 12 12 (from_nat 12 324) (Bcomp Beq) E28567 T19671.
 have A29296 := CSRPortDecode.CSRPortDecode.right choices phase te s (29296%num) (19671%num) 12 12 (from_nat 12 836) (Bcomp Beq) E29296 T19671.
 have A30976 := CSRPortDecode.CSRPortDecode.right choices phase te s (30976%num) (19671%num) 12 12 (from_nat 12 324) (Bcomp Beq) E30976 T19671.
 have A41234 := CSRPortDecode.CSRPortDecode.right choices phase te s (41234%num) (19671%num) 12 12 (from_nat 12 836) (Bcomp Beq) E41234 T19671.
 have T78910 : TE.vtyp (78922%num) te = Fuint 1 := proj1 E78910.
 have Gate78905 := gate choices phase te s (78917%num) (78923%num) (78922%num) E78905 T78911 T78910.
 rewrite A78910 in Gate78905.
 have T78917 : TE.vtyp (78929%num) te = Fuint 1 := proj1 E78917.
 have Gate78913 := gate choices phase te s (78925%num) (78923%num) (78929%num) E78913 T78911 T78917.
 rewrite A78917 in Gate78913.
 exact (conj V41243 (conj V41244 (conj V41251 (conj V41252 (conj V41258 (conj V41259 (conj V41266 (conj V41267 (conj V41274 (conj V41275 (conj V41280 (conj V41327 (conj V78904 (conj V78912 (conj A19698 (conj A20427 (conj A22030 (conj A22759 (conj A24192 (conj A24921 (conj A26397 (conj A27126 (conj A28567 (conj A29296 (conj A30976 (conj A41234 (conj Gate78905 (conj Gate78913 (node_size choices phase te s (21032%num) _ E21032 T21032))))))))))))))))))))))))))))).
Qed.

End CSRPortIRQMasks.

Module CSRPortIRQLocal.
Import CSRPortALU.CSRPortALU CSRPortIRQMasks.
Definition facts (s : Store.t) :=
 operands s /\ satp_effects s /\ misa_effects s /\ sie_effects s /\ sip_effects s.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortIRQSourceCones.widths te (xs ++ ys) -> CSRPortIRQSourceCones.widths te xs /\ CSRPortIRQSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortIRQSourceEvaluation.view choices phase te start s -> operands s -> facts s.
Proof.
 move=> [_ [W [E0 [E1 [E2 E3]]]]] Common.
 have [Types Ws] := widths_cat te CSRPortIRQSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortIRQSourceCones.satp_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortIRQSourceCones.misa_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortIRQSourceCones.sie_widths _ Last.

 exact (conj Common
  (conj (satp_masks choices phase te s E0 W0)
  (conj (misa_masks choices phase te s E1 W1)
  (conj (sie_masks choices phase te s E2 W2)
        (sip_masks choices phase te s E3 W3))))).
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
 have View := CSRPortIRQSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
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
End CSRPortIRQLocal.
