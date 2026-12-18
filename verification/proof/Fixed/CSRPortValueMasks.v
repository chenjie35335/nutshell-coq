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
From NutFixed Require Import CSRPortLocal CSRPortValueSources PCRegisterCapture.
Module CSRPortValueMasks.
Import CSRPortValueSourceCones CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.

Definition stval_effects (s : Store.t) :=
 (Store.acc (31073%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31096%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (31076%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31092%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (31079%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31088%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (31047%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31070%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (31050%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31066%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (31053%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31062%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (30994%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (31000%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (31005%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (31011%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (31017%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (31100%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79124%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (78849%num) s) = (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))) /\
 (Store.acc (19702%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323))) /\
 (Store.acc (22034%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323))) /\
 (Store.acc (24196%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323))) /\
 (Store.acc (26401%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323))) /\
 (Store.acc (28571%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323))) /\
 (Store.acc (30980%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323))) /\
 (Store.acc (79125%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))) /\
 size (Store.acc (21035%num) s) = 64.
Lemma stval_masks choices phase te s :
 equations choices phase te s stval_slice -> widths te stval_widths ->
 stval_effects s.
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
 destruct E as [E31095 E].
 destruct E as [E31094 E].
 destruct E as [E31073 E].
 destruct E as [E31091 E].
 destruct E as [E31090 E].
 destruct E as [E31076 E].
 destruct E as [E31087 E].
 destruct E as [E31086 E].
 destruct E as [E31079 E].
 destruct E as [E31069 E].
 destruct E as [E31068 E].
 destruct E as [E31047 E].
 destruct E as [E31065 E].
 destruct E as [E31064 E].
 destruct E as [E31050 E].
 destruct E as [E31061 E].
 destruct E as [E31060 E].
 destruct E as [E31053 E].
 destruct E as [E31043 E].
 destruct E as [E31045 E].
 destruct E as [E31044 E].
 destruct E as [E31042 E].
 destruct E as [E31041 E].
 destruct E as [E30994 E].
 destruct E as [_ E].
 destruct E as [E31038 E].
 destruct E as [E31040 E].
 destruct E as [E31039 E].
 destruct E as [E31037 E].
 destruct E as [E31036 E].
 destruct E as [E31000 E].
 destruct E as [_ E].
 destruct E as [E31033 E].
 destruct E as [E31035 E].
 destruct E as [E31034 E].
 destruct E as [E31032 E].
 destruct E as [E31031 E].
 destruct E as [E31005 E].
 destruct E as [_ E].
 destruct E as [E31028 E].
 destruct E as [E31030 E].
 destruct E as [E31029 E].
 destruct E as [E31027 E].
 destruct E as [E31026 E].
 destruct E as [E31011 E].
 destruct E as [_ E].
 destruct E as [E31023 E].
 destruct E as [E31025 E].
 destruct E as [E31024 E].
 destruct E as [E31022 E].
 destruct E as [E31021 E].
 destruct E as [E31017 E].
 destruct E as [_ E].
 destruct E as [E31103 E].
 destruct E as [E31106 E].
 destruct E as [E31105 E].
 destruct E as [E31102 E].
 destruct E as [E31101 E].
 destruct E as [E31100 E].
 destruct E as [E31104 E].
 destruct E as [E30773 E].
 destruct E as [E79117 E].
 destruct E as [E79116 E].
 destruct E as [E79114 E].
 destruct E as [E79115 E].
 destruct E as [E79112 E].
 destruct E as [_ E].
 destruct E as [E78837 E].
 destruct E as [E78840 E].
 destruct E as [E78845 E].
 destruct E as [E78844 E].
 destruct E as [E78839 E].
 destruct E as [E21035 E].
 destruct E as [E79113 E].
 destruct E as [E79118 E].
 destruct E as [E19702 E].
 destruct E as [E22034 E].
 destruct E as [E24196 E].
 destruct E as [E26401 E].
 destruct E as [E28571 E].
 destruct E as [E30980 E].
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
 destruct T as [T76557 T].
 destruct T as [T21035 T].
 destruct T as [T31095 T].
 destruct T as [T31094 T].
 destruct T as [T31091 T].
 destruct T as [T31090 T].
 destruct T as [T31087 T].
 destruct T as [T31086 T].
 destruct T as [T31069 T].
 destruct T as [T31068 T].
 destruct T as [T31065 T].
 destruct T as [T31064 T].
 destruct T as [T31061 T].
 destruct T as [T31060 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T31104 T].
 destruct T as [T78909 T].
 destruct T as [T78840 T].
 destruct T as [T78845 T].
 destruct T as [T78844 T].
 destruct T as [T78839 T].
 destruct T as [T78851 T].
 destruct T as [T78850 T].
 destruct T as [T78847 T].
 destruct T as [T78846 T].
 destruct T as [T78841 T].
 destruct T as [T78831 T].
 have [_ X31095] := CSRZero.CSRZero.node choices phase [::] te s (31095%num) _ E31095 Logic.eq_refl.
 change ((Store.acc (31095%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X31095.
 have [_ X31094] := CSRZero.CSRZero.node choices phase [::] te s (31094%num) _ E31094 Logic.eq_refl.
 change ((Store.acc (31094%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X31094.
 have [_ X31073] := CSRZero.CSRZero.node choices phase [::] te s (31073%num) _ E31073 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X31073. cbn [LoFirrtl.type_of_fexpr] in X31073.
 rewrite T31095 T31094 !PCRegisterCapture.PCRegisterCapture.value_ref X31095 X31094 in X31073.
 cbn [Nat.max] in X31073. rewrite ?subnn ?zext0 in X31073.
 change ((Store.acc (31073%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31096%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X31073.
 have [_ X31091] := CSRZero.CSRZero.node choices phase [::] te s (31091%num) _ E31091 Logic.eq_refl.
 change ((Store.acc (31091%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X31091.
 have [_ X31090] := CSRZero.CSRZero.node choices phase [::] te s (31090%num) _ E31090 Logic.eq_refl.
 change ((Store.acc (31090%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X31090.
 have [_ X31076] := CSRZero.CSRZero.node choices phase [::] te s (31076%num) _ E31076 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X31076. cbn [LoFirrtl.type_of_fexpr] in X31076.
 rewrite T31091 T31090 !PCRegisterCapture.PCRegisterCapture.value_ref X31091 X31090 in X31076.
 cbn [Nat.max] in X31076. rewrite ?subnn ?zext0 in X31076.
 change ((Store.acc (31076%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31092%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X31076.
 have [_ X31087] := CSRZero.CSRZero.node choices phase [::] te s (31087%num) _ E31087 Logic.eq_refl.
 change ((Store.acc (31087%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X31087.
 have [_ X31086] := CSRZero.CSRZero.node choices phase [::] te s (31086%num) _ E31086 Logic.eq_refl.
 change ((Store.acc (31086%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X31086.
 have [_ X31079] := CSRZero.CSRZero.node choices phase [::] te s (31079%num) _ E31079 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X31079. cbn [LoFirrtl.type_of_fexpr] in X31079.
 rewrite T31087 T31086 !PCRegisterCapture.PCRegisterCapture.value_ref X31087 X31086 in X31079.
 cbn [Nat.max] in X31079. rewrite ?subnn ?zext0 in X31079.
 change ((Store.acc (31079%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31088%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X31079.
 have [_ X31069] := CSRZero.CSRZero.node choices phase [::] te s (31069%num) _ E31069 Logic.eq_refl.
 change ((Store.acc (31069%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X31069.
 have [_ X31068] := CSRZero.CSRZero.node choices phase [::] te s (31068%num) _ E31068 Logic.eq_refl.
 change ((Store.acc (31068%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X31068.
 have [_ X31047] := CSRZero.CSRZero.node choices phase [::] te s (31047%num) _ E31047 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X31047. cbn [LoFirrtl.type_of_fexpr] in X31047.
 rewrite T31069 T31068 !PCRegisterCapture.PCRegisterCapture.value_ref X31069 X31068 in X31047.
 cbn [Nat.max] in X31047. rewrite ?subnn ?zext0 in X31047.
 change ((Store.acc (31047%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31070%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X31047.
 have [_ X31065] := CSRZero.CSRZero.node choices phase [::] te s (31065%num) _ E31065 Logic.eq_refl.
 change ((Store.acc (31065%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X31065.
 have [_ X31064] := CSRZero.CSRZero.node choices phase [::] te s (31064%num) _ E31064 Logic.eq_refl.
 change ((Store.acc (31064%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X31064.
 have [_ X31050] := CSRZero.CSRZero.node choices phase [::] te s (31050%num) _ E31050 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X31050. cbn [LoFirrtl.type_of_fexpr] in X31050.
 rewrite T31065 T31064 !PCRegisterCapture.PCRegisterCapture.value_ref X31065 X31064 in X31050.
 cbn [Nat.max] in X31050. rewrite ?subnn ?zext0 in X31050.
 change ((Store.acc (31050%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31066%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X31050.
 have [_ X31061] := CSRZero.CSRZero.node choices phase [::] te s (31061%num) _ E31061 Logic.eq_refl.
 change ((Store.acc (31061%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X31061.
 have [_ X31060] := CSRZero.CSRZero.node choices phase [::] te s (31060%num) _ E31060 Logic.eq_refl.
 change ((Store.acc (31060%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X31060.
 have [_ X31053] := CSRZero.CSRZero.node choices phase [::] te s (31053%num) _ E31053 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X31053. cbn [LoFirrtl.type_of_fexpr] in X31053.
 rewrite T31061 T31060 !PCRegisterCapture.PCRegisterCapture.value_ref X31061 X31060 in X31053.
 cbn [Nat.max] in X31053. rewrite ?subnn ?zext0 in X31053.
 change ((Store.acc (31053%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31062%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X31053.
 have H31043 := full choices phase te s (31043%num) E31043.
 have H31045 := full choices phase te s (31045%num) E31045.
 have H31044 := inverse choices phase te s (31044%num) (31045%num) _ E31044 H31045.
 have H31042 := retained choices phase te s (31042%num) (21035%num) (31044%num) E31042 T21035 H31044.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H31041 := applied choices phase te s (31041%num) (30765%num) (31043%num) E31041 T30765 W30765 H31043.
 have [_ V30994] := join choices phase te s (30994%num) (31042%num) (31041%num) _ _ E30994 H31042 H31041.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V30994.
 change ((Store.acc (30994%num) s) = (Store.acc (30765%num) s)) in V30994.
 have H31038 := full choices phase te s (31038%num) E31038.
 have H31040 := full choices phase te s (31040%num) E31040.
 have H31039 := inverse choices phase te s (31039%num) (31040%num) _ E31039 H31040.
 have H31037 := retained choices phase te s (31037%num) (21035%num) (31039%num) E31037 T21035 H31039.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H31036 := applied choices phase te s (31036%num) (30761%num) (31038%num) E31036 T30761 W30761 H31038.
 have [_ V31000] := join choices phase te s (31000%num) (31037%num) (31036%num) _ _ E31000 H31037 H31036.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V31000.
 change ((Store.acc (31000%num) s) = (Store.acc (30761%num) s)) in V31000.
 have H31033 := full choices phase te s (31033%num) E31033.
 have H31035 := full choices phase te s (31035%num) E31035.
 have H31034 := inverse choices phase te s (31034%num) (31035%num) _ E31034 H31035.
 have H31032 := retained choices phase te s (31032%num) (21035%num) (31034%num) E31032 T21035 H31034.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H31031 := applied choices phase te s (31031%num) (30757%num) (31033%num) E31031 T30757 W30757 H31033.
 have [_ V31005] := join choices phase te s (31005%num) (31032%num) (31031%num) _ _ E31005 H31032 H31031.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V31005.
 change ((Store.acc (31005%num) s) = (Store.acc (30757%num) s)) in V31005.
 have H31028 := full choices phase te s (31028%num) E31028.
 have H31030 := full choices phase te s (31030%num) E31030.
 have H31029 := inverse choices phase te s (31029%num) (31030%num) _ E31029 H31030.
 have H31027 := retained choices phase te s (31027%num) (21035%num) (31029%num) E31027 T21035 H31029.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H31026 := applied choices phase te s (31026%num) (30753%num) (31028%num) E31026 T30753 W30753 H31028.
 have [_ V31011] := join choices phase te s (31011%num) (31027%num) (31026%num) _ _ E31011 H31027 H31026.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V31011.
 change ((Store.acc (31011%num) s) = (Store.acc (30753%num) s)) in V31011.
 have H31023 := full choices phase te s (31023%num) E31023.
 have H31025 := full choices phase te s (31025%num) E31025.
 have H31024 := inverse choices phase te s (31024%num) (31025%num) _ E31024 H31025.
 have H31022 := retained choices phase te s (31022%num) (21035%num) (31024%num) E31022 T21035 H31024.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H31021 := applied choices phase te s (31021%num) (30749%num) (31023%num) E31021 T30749 W30749 H31023.
 have [_ V31017] := join choices phase te s (31017%num) (31022%num) (31021%num) _ _ E31017 H31022 H31021.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V31017.
 change ((Store.acc (31017%num) s) = (Store.acc (30749%num) s)) in V31017.
 have H31103 := full choices phase te s (31103%num) E31103.
 have H31106 := full choices phase te s (31106%num) E31106.
 have H31105 := inverse choices phase te s (31105%num) (31106%num) _ E31105 H31106.
 have H31102 := retained choices phase te s (31102%num) (21035%num) (31105%num) E31102 T21035 H31105.
 have W31104 := node_size choices phase te s (31104%num) _ E31104 T31104.
 have H31101 := applied choices phase te s (31101%num) (31104%num) (31103%num) E31101 T31104 W31104 H31103.
 have [_ V31100] := join choices phase te s (31100%num) (31102%num) (31101%num) _ _ E31100 H31102 H31101.
 rewrite left_id /norm (dut_fit_at_width _ _ W31104) in V31100.
 change ((Store.acc (31100%num) s) = (Store.acc (31104%num) s)) in V31100.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (31104%num) (@Eref VarOrder.T (30773%num)) E31104 Logic.eq_refl.
 change ((Store.acc (31104%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V31100.
 have H79117 := full choices phase te s (79129%num) E79117.
 have H79116 := inverse choices phase te s (79128%num) (79129%num) _ E79116 H79117.
 have H79114 := retained choices phase te s (79126%num) (76569%num) (79128%num) E79114 T76557 H79116.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79115 := applied choices phase te s (79127%num) (78921%num) (79129%num) E79115 T78909 W78909 H79117.
 have [_ V79112] := join choices phase te s (79124%num) (79127%num) (79126%num) _ _ E79112 H79115 H79114.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79112.
 change ((Store.acc (79124%num) s) = (Store.acc (78921%num) s)) in V79112.
 have X78845 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78857%num) (78863%num) (78862%num) 25 39 Bcat E78845 T78851 T78850.
 have X78844 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78856%num) (78859%num) (78858%num) 25 39 Bcat E78844 T78847 T78846.
 have X78839 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78851%num) (78853%num) (78843%num) 25 39 Bcat E78839 T78841 T78831.
 have [_ X78840] := CSRZero.CSRZero.node choices phase [::] te s (78852%num) _ E78840 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X78840. cbn [LoFirrtl.type_of_fexpr] in X78840.
 rewrite T78845 T78844 !PCRegisterCapture.PCRegisterCapture.value_ref X78845 X78844 in X78840.
 cbn [Nat.max] in X78840. rewrite ?subnn ?zext0 in X78840.
 change ((Store.acc (78852%num) s) = (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s))))) in X78840.
 have [_ X78837] := CSRZero.CSRZero.node choices phase [::] te s (78849%num) _ E78837 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X78837. cbn [LoFirrtl.type_of_fexpr] in X78837.
 rewrite T78840 T78839 !PCRegisterCapture.PCRegisterCapture.value_ref X78840 X78839 in X78837.
 cbn [Nat.max] in X78837. rewrite ?subnn ?zext0 in X78837.
 change ((Store.acc (78849%num) s) = (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))) in X78837.
 have A79118 := CSRPortDecode.CSRPortDecode.right choices phase te s (79130%num) (78898%num) 12 9 (from_nat 9 323) (Bcomp Beq) E79118 T78886.
 have A19702 := CSRPortDecode.CSRPortDecode.right choices phase te s (19702%num) (19671%num) 12 12 (from_nat 12 323) (Bcomp Beq) E19702 T19671.
 have A22034 := CSRPortDecode.CSRPortDecode.right choices phase te s (22034%num) (19671%num) 12 12 (from_nat 12 323) (Bcomp Beq) E22034 T19671.
 have A24196 := CSRPortDecode.CSRPortDecode.right choices phase te s (24196%num) (19671%num) 12 12 (from_nat 12 323) (Bcomp Beq) E24196 T19671.
 have A26401 := CSRPortDecode.CSRPortDecode.right choices phase te s (26401%num) (19671%num) 12 12 (from_nat 12 323) (Bcomp Beq) E26401 T19671.
 have A28571 := CSRPortDecode.CSRPortDecode.right choices phase te s (28571%num) (19671%num) 12 12 (from_nat 12 323) (Bcomp Beq) E28571 T19671.
 have A30980 := CSRPortDecode.CSRPortDecode.right choices phase te s (30980%num) (19671%num) 12 12 (from_nat 12 323) (Bcomp Beq) E30980 T19671.
 have T79118 : TE.vtyp (79130%num) te = Fuint 1 := proj1 E79118.
 have Gate79113 := gate choices phase te s (79125%num) (79019%num) (79130%num) E79113 T79007 T79118.
 rewrite A79118 in Gate79113.
 exact (conj X31073 (conj X31076 (conj X31079 (conj X31047 (conj X31050 (conj X31053 (conj V30994 (conj V31000 (conj V31005 (conj V31011 (conj V31017 (conj V31100 (conj V79112 (conj X78837 (conj A19702 (conj A22034 (conj A24196 (conj A26401 (conj A28571 (conj A30980 (conj Gate79113 (node_size choices phase te s (21035%num) _ E21035 T21035)))))))))))))))))))))).
Qed.

Definition mtval_effects (s : Store.t) :=
 (Store.acc (41170%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (41176%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (41181%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (41187%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (41193%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (41225%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (65266%num) s) = (norm (low (size (Store.acc (70309%num) s) - 1) (Store.acc (70309%num) s))) /\
 (Store.acc (65117%num) s) = (run_binop Bcat 63 1 (Store.acc (70325%num) s) (literal 1 [::false])) /\
 (Store.acc (65033%num) s) = (norm (low (size (Store.acc (70344%num) s) - 1) (Store.acc (70344%num) s))) /\
 (Store.acc (65009%num) s) = (norm (low (size (Store.acc (70362%num) s) - 1) (Store.acc (70362%num) s))) /\
 (Store.acc (64983%num) s) = (norm (low (size (Store.acc (70380%num) s) - 1) (Store.acc (70380%num) s))) /\
 (Store.acc (64957%num) s) = (norm (low (size (Store.acc (70400%num) s) - 1) (Store.acc (70400%num) s))) /\
 (Store.acc (64931%num) s) = (norm (low (size (Store.acc (70420%num) s) - 1) (Store.acc (70420%num) s))) /\
 (Store.acc (64905%num) s) = (norm (low (size (Store.acc (70438%num) s) - 1) (Store.acc (70438%num) s))) /\
 (Store.acc (41148%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41163%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (41134%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41143%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s))))) /\
 (Store.acc (78812%num) s) = (run_binop Bcat 25 39 (Store.acc (78827%num) s) (Store.acc (78821%num) s)) /\
 (Store.acc (78849%num) s) = (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))) /\
 (Store.acc (79034%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20422%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835))) /\
 (Store.acc (22754%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835))) /\
 (Store.acc (24916%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835))) /\
 (Store.acc (27121%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835))) /\
 (Store.acc (29291%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835))) /\
 (Store.acc (41122%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835))) /\
 (Store.acc (79035%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))) /\
 size (Store.acc (21500%num) s) = 64.
Lemma mtval_masks choices phase te s :
 equations choices phase te s mtval_slice -> widths te mtval_widths ->
 mtval_effects s.
Proof.
 move=> E T.
 destruct E as [E41220 E].
 destruct E as [E41222 E].
 destruct E as [E41221 E].
 destruct E as [E41219 E].
 destruct E as [E41218 E].
 destruct E as [E41170 E].
 destruct E as [E30765 E].
 destruct E as [E41215 E].
 destruct E as [E41217 E].
 destruct E as [E41216 E].
 destruct E as [E41214 E].
 destruct E as [E41213 E].
 destruct E as [E41176 E].
 destruct E as [E30761 E].
 destruct E as [E41210 E].
 destruct E as [E41212 E].
 destruct E as [E41211 E].
 destruct E as [E41209 E].
 destruct E as [E41208 E].
 destruct E as [E41181 E].
 destruct E as [E30757 E].
 destruct E as [E41205 E].
 destruct E as [E41207 E].
 destruct E as [E41206 E].
 destruct E as [E41204 E].
 destruct E as [E41203 E].
 destruct E as [E41187 E].
 destruct E as [E30753 E].
 destruct E as [E41200 E].
 destruct E as [E41202 E].
 destruct E as [E41201 E].
 destruct E as [E41199 E].
 destruct E as [E41198 E].
 destruct E as [E41193 E].
 destruct E as [E30749 E].
 destruct E as [E41228 E].
 destruct E as [E41231 E].
 destruct E as [E41230 E].
 destruct E as [E41227 E].
 destruct E as [E41226 E].
 destruct E as [E41225 E].
 destruct E as [E41229 E].
 destruct E as [E30773 E].
 destruct E as [E65266 E].
 destruct E as [E65117 E].
 destruct E as [E65033 E].
 destruct E as [E65009 E].
 destruct E as [E64983 E].
 destruct E as [E64957 E].
 destruct E as [E64931 E].
 destruct E as [E64905 E].
 destruct E as [E41162 E].
 destruct E as [E41161 E].
 destruct E as [E41148 E].
 destruct E as [E41142 E].
 destruct E as [E41141 E].
 destruct E as [E41134 E].
 destruct E as [E78800 E].
 destruct E as [E78837 E].
 destruct E as [E78840 E].
 destruct E as [E78845 E].
 destruct E as [E78844 E].
 destruct E as [E78839 E].
 destruct E as [E79027 E].
 destruct E as [E79026 E].
 destruct E as [E79024 E].
 destruct E as [E79025 E].
 destruct E as [E79022 E].
 destruct E as [E78909 E].
 destruct E as [E21500 E].
 destruct E as [E79023 E].
 destruct E as [E79028 E].
 destruct E as [E20422 E].
 destruct E as [E22754 E].
 destruct E as [E24916 E].
 destruct E as [E27121 E].
 destruct E as [E29291 E].
 destruct E as [E41122 E].
 destruct T as [T76567 T].
 destruct T as [T21500 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T19145 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T41229 T].
 destruct T as [T30773 T].
 destruct T as [T70297 T].
 destruct T as [T70313 T].
 destruct T as [T70332 T].
 destruct T as [T70350 T].
 destruct T as [T70368 T].
 destruct T as [T70388 T].
 destruct T as [T70408 T].
 destruct T as [T70426 T].
 destruct T as [T41162 T].
 destruct T as [T41161 T].
 destruct T as [T41142 T].
 destruct T as [T41141 T].
 destruct T as [T78815 T].
 destruct T as [T78809 T].
 destruct T as [T78840 T].
 destruct T as [T78845 T].
 destruct T as [T78844 T].
 destruct T as [T78839 T].
 destruct T as [T78851 T].
 destruct T as [T78850 T].
 destruct T as [T78847 T].
 destruct T as [T78846 T].
 destruct T as [T78841 T].
 destruct T as [T78831 T].
 destruct T as [T78909 T].
 have H41220 := full choices phase te s (41220%num) E41220.
 have H41222 := full choices phase te s (41222%num) E41222.
 have H41221 := inverse choices phase te s (41221%num) (41222%num) _ E41221 H41222.
 have H41219 := retained choices phase te s (41219%num) (21500%num) (41221%num) E41219 T21500 H41221.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H41218 := applied choices phase te s (41218%num) (30765%num) (41220%num) E41218 T30765 W30765 H41220.
 have [_ V41170] := join choices phase te s (41170%num) (41219%num) (41218%num) _ _ E41170 H41219 H41218.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V41170.
 change ((Store.acc (41170%num) s) = (Store.acc (30765%num) s)) in V41170.
 have H41215 := full choices phase te s (41215%num) E41215.
 have H41217 := full choices phase te s (41217%num) E41217.
 have H41216 := inverse choices phase te s (41216%num) (41217%num) _ E41216 H41217.
 have H41214 := retained choices phase te s (41214%num) (21500%num) (41216%num) E41214 T21500 H41216.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H41213 := applied choices phase te s (41213%num) (30761%num) (41215%num) E41213 T30761 W30761 H41215.
 have [_ V41176] := join choices phase te s (41176%num) (41214%num) (41213%num) _ _ E41176 H41214 H41213.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V41176.
 change ((Store.acc (41176%num) s) = (Store.acc (30761%num) s)) in V41176.
 have H41210 := full choices phase te s (41210%num) E41210.
 have H41212 := full choices phase te s (41212%num) E41212.
 have H41211 := inverse choices phase te s (41211%num) (41212%num) _ E41211 H41212.
 have H41209 := retained choices phase te s (41209%num) (21500%num) (41211%num) E41209 T21500 H41211.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H41208 := applied choices phase te s (41208%num) (30757%num) (41210%num) E41208 T30757 W30757 H41210.
 have [_ V41181] := join choices phase te s (41181%num) (41209%num) (41208%num) _ _ E41181 H41209 H41208.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V41181.
 change ((Store.acc (41181%num) s) = (Store.acc (30757%num) s)) in V41181.
 have H41205 := full choices phase te s (41205%num) E41205.
 have H41207 := full choices phase te s (41207%num) E41207.
 have H41206 := inverse choices phase te s (41206%num) (41207%num) _ E41206 H41207.
 have H41204 := retained choices phase te s (41204%num) (21500%num) (41206%num) E41204 T21500 H41206.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H41203 := applied choices phase te s (41203%num) (30753%num) (41205%num) E41203 T30753 W30753 H41205.
 have [_ V41187] := join choices phase te s (41187%num) (41204%num) (41203%num) _ _ E41187 H41204 H41203.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V41187.
 change ((Store.acc (41187%num) s) = (Store.acc (30753%num) s)) in V41187.
 have H41200 := full choices phase te s (41200%num) E41200.
 have H41202 := full choices phase te s (41202%num) E41202.
 have H41201 := inverse choices phase te s (41201%num) (41202%num) _ E41201 H41202.
 have H41199 := retained choices phase te s (41199%num) (21500%num) (41201%num) E41199 T21500 H41201.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H41198 := applied choices phase te s (41198%num) (30749%num) (41200%num) E41198 T30749 W30749 H41200.
 have [_ V41193] := join choices phase te s (41193%num) (41199%num) (41198%num) _ _ E41193 H41199 H41198.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V41193.
 change ((Store.acc (41193%num) s) = (Store.acc (30749%num) s)) in V41193.
 have H41228 := full choices phase te s (41228%num) E41228.
 have H41231 := full choices phase te s (41231%num) E41231.
 have H41230 := inverse choices phase te s (41230%num) (41231%num) _ E41230 H41231.
 have H41227 := retained choices phase te s (41227%num) (21500%num) (41230%num) E41227 T21500 H41230.
 have W41229 := node_size choices phase te s (41229%num) _ E41229 T41229.
 have H41226 := applied choices phase te s (41226%num) (41229%num) (41228%num) E41226 T41229 W41229 H41228.
 have [_ V41225] := join choices phase te s (41225%num) (41227%num) (41226%num) _ _ E41225 H41227 H41226.
 rewrite left_id /norm (dut_fit_at_width _ _ W41229) in V41225.
 change ((Store.acc (41225%num) s) = (Store.acc (41229%num) s)) in V41225.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41229%num) (@Eref VarOrder.T (30773%num)) E41229 Logic.eq_refl.
 change ((Store.acc (41229%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41225.
 have [_ X65266] := CSRZero.CSRZero.node choices phase [::] te s (65266%num) _ E65266 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in X65266. rewrite T70297 in X65266.
 change ((Store.acc (65266%num) s) = (norm (low (size (Store.acc (70309%num) s) - 1) (Store.acc (70309%num) s)))) in X65266.
 have X65117 := CSRPortDecode.CSRPortDecode.right choices phase te s (65117%num) (70325%num) 63 1 [::false] Bcat E65117 T70313.
 have [_ X65033] := CSRZero.CSRZero.node choices phase [::] te s (65033%num) _ E65033 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in X65033. rewrite T70332 in X65033.
 change ((Store.acc (65033%num) s) = (norm (low (size (Store.acc (70344%num) s) - 1) (Store.acc (70344%num) s)))) in X65033.
 have [_ X65009] := CSRZero.CSRZero.node choices phase [::] te s (65009%num) _ E65009 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in X65009. rewrite T70350 in X65009.
 change ((Store.acc (65009%num) s) = (norm (low (size (Store.acc (70362%num) s) - 1) (Store.acc (70362%num) s)))) in X65009.
 have [_ X64983] := CSRZero.CSRZero.node choices phase [::] te s (64983%num) _ E64983 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in X64983. rewrite T70368 in X64983.
 change ((Store.acc (64983%num) s) = (norm (low (size (Store.acc (70380%num) s) - 1) (Store.acc (70380%num) s)))) in X64983.
 have [_ X64957] := CSRZero.CSRZero.node choices phase [::] te s (64957%num) _ E64957 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in X64957. rewrite T70388 in X64957.
 change ((Store.acc (64957%num) s) = (norm (low (size (Store.acc (70400%num) s) - 1) (Store.acc (70400%num) s)))) in X64957.
 have [_ X64931] := CSRZero.CSRZero.node choices phase [::] te s (64931%num) _ E64931 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in X64931. rewrite T70408 in X64931.
 change ((Store.acc (64931%num) s) = (norm (low (size (Store.acc (70420%num) s) - 1) (Store.acc (70420%num) s)))) in X64931.
 have [_ X64905] := CSRZero.CSRZero.node choices phase [::] te s (64905%num) _ E64905 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in X64905. rewrite T70426 in X64905.
 change ((Store.acc (64905%num) s) = (norm (low (size (Store.acc (70438%num) s) - 1) (Store.acc (70438%num) s)))) in X64905.
 have [_ X41162] := CSRZero.CSRZero.node choices phase [::] te s (41162%num) _ E41162 Logic.eq_refl.
 change ((Store.acc (41162%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X41162.
 have [_ X41161] := CSRZero.CSRZero.node choices phase [::] te s (41161%num) _ E41161 Logic.eq_refl.
 change ((Store.acc (41161%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X41161.
 have [_ X41148] := CSRZero.CSRZero.node choices phase [::] te s (41148%num) _ E41148 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X41148. cbn [LoFirrtl.type_of_fexpr] in X41148.
 rewrite T41162 T41161 !PCRegisterCapture.PCRegisterCapture.value_ref X41162 X41161 in X41148.
 cbn [Nat.max] in X41148. rewrite ?subnn ?zext0 in X41148.
 change ((Store.acc (41148%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41163%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X41148.
 have [_ X41142] := CSRZero.CSRZero.node choices phase [::] te s (41142%num) _ E41142 Logic.eq_refl.
 change ((Store.acc (41142%num) s) = (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) in X41142.
 have [_ X41141] := CSRZero.CSRZero.node choices phase [::] te s (41141%num) _ E41141 Logic.eq_refl.
 change ((Store.acc (41141%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))) in X41141.
 have [_ X41134] := CSRZero.CSRZero.node choices phase [::] te s (41134%num) _ E41134 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X41134. cbn [LoFirrtl.type_of_fexpr] in X41134.
 rewrite T41142 T41141 !PCRegisterCapture.PCRegisterCapture.value_ref X41142 X41141 in X41134.
 cbn [Nat.max] in X41134. rewrite ?subnn ?zext0 in X41134.
 change ((Store.acc (41134%num) s) = (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41143%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))) in X41134.
 have X78800 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78812%num) (78827%num) (78821%num) 25 39 Bcat E78800 T78815 T78809.
 have X78845 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78857%num) (78863%num) (78862%num) 25 39 Bcat E78845 T78851 T78850.
 have X78844 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78856%num) (78859%num) (78858%num) 25 39 Bcat E78844 T78847 T78846.
 have X78839 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78851%num) (78853%num) (78843%num) 25 39 Bcat E78839 T78841 T78831.
 have [_ X78840] := CSRZero.CSRZero.node choices phase [::] te s (78852%num) _ E78840 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X78840. cbn [LoFirrtl.type_of_fexpr] in X78840.
 rewrite T78845 T78844 !PCRegisterCapture.PCRegisterCapture.value_ref X78845 X78844 in X78840.
 cbn [Nat.max] in X78840. rewrite ?subnn ?zext0 in X78840.
 change ((Store.acc (78852%num) s) = (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s))))) in X78840.
 have [_ X78837] := CSRZero.CSRZero.node choices phase [::] te s (78849%num) _ E78837 Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in X78837. cbn [LoFirrtl.type_of_fexpr] in X78837.
 rewrite T78840 T78839 !PCRegisterCapture.PCRegisterCapture.value_ref X78840 X78839 in X78837.
 cbn [Nat.max] in X78837. rewrite ?subnn ?zext0 in X78837.
 change ((Store.acc (78849%num) s) = (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))) in X78837.
 have H79027 := full choices phase te s (79039%num) E79027.
 have H79026 := inverse choices phase te s (79038%num) (79039%num) _ E79026 H79027.
 have H79024 := retained choices phase te s (79036%num) (76579%num) (79038%num) E79024 T76567 H79026.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79025 := applied choices phase te s (79037%num) (78921%num) (79039%num) E79025 T78909 W78909 H79027.
 have [_ V79022] := join choices phase te s (79034%num) (79037%num) (79036%num) _ _ E79022 H79025 H79024.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79022.
 change ((Store.acc (79034%num) s) = (Store.acc (78921%num) s)) in V79022.
 have A79028 := CSRPortDecode.CSRPortDecode.right choices phase te s (79040%num) (78898%num) 12 10 (from_nat 10 835) (Bcomp Beq) E79028 T78886.
 have A20422 := CSRPortDecode.CSRPortDecode.right choices phase te s (20422%num) (19671%num) 12 12 (from_nat 12 835) (Bcomp Beq) E20422 T19671.
 have A22754 := CSRPortDecode.CSRPortDecode.right choices phase te s (22754%num) (19671%num) 12 12 (from_nat 12 835) (Bcomp Beq) E22754 T19671.
 have A24916 := CSRPortDecode.CSRPortDecode.right choices phase te s (24916%num) (19671%num) 12 12 (from_nat 12 835) (Bcomp Beq) E24916 T19671.
 have A27121 := CSRPortDecode.CSRPortDecode.right choices phase te s (27121%num) (19671%num) 12 12 (from_nat 12 835) (Bcomp Beq) E27121 T19671.
 have A29291 := CSRPortDecode.CSRPortDecode.right choices phase te s (29291%num) (19671%num) 12 12 (from_nat 12 835) (Bcomp Beq) E29291 T19671.
 have A41122 := CSRPortDecode.CSRPortDecode.right choices phase te s (41122%num) (19671%num) 12 12 (from_nat 12 835) (Bcomp Beq) E41122 T19671.
 have T79028 : TE.vtyp (79040%num) te = Fuint 1 := proj1 E79028.
 have Gate79023 := gate choices phase te s (79035%num) (79019%num) (79040%num) E79023 T79007 T79028.
 rewrite A79028 in Gate79023.
 exact (conj V41170 (conj V41176 (conj V41181 (conj V41187 (conj V41193 (conj V41225 (conj X65266 (conj X65117 (conj X65033 (conj X65009 (conj X64983 (conj X64957 (conj X64931 (conj X64905 (conj X41148 (conj X41134 (conj X78800 (conj X78837 (conj V79022 (conj A20422 (conj A22754 (conj A24916 (conj A27121 (conj A29291 (conj A41122 (conj Gate79023 (node_size choices phase te s (21500%num) _ E21500 T21500))))))))))))))))))))))))))).
Qed.

End CSRPortValueMasks.
Module CSRPortValueLocal.
Import CSRPortALU.CSRPortALU CSRPortValueMasks.
Definition facts (s : Store.t) :=
 operands s /\ stval_effects s /\ mtval_effects s.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortValueSourceCones.widths te (xs ++ ys) -> CSRPortValueSourceCones.widths te xs /\ CSRPortValueSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortValueSourceEvaluation.view choices phase te start s -> operands s -> facts s.
Proof.
 move=> [_ [W [E0 E1]]] Common.
 have [Types Ws] := widths_cat te CSRPortValueSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortValueSourceCones.stval_widths _ Ws.
 exact (conj Common (conj (stval_masks choices phase te s E0 W0) (mtval_masks choices phase te s E1 Rest))).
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
 have View := CSRPortValueSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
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
End CSRPortValueLocal.
