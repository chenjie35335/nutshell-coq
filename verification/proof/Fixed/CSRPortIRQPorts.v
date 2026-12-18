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
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortIRQCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
Module CSRPortIRQPorts.
Import CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortIRQWriteCones.
Lemma value_ref identifier store te : LoCircuit.LoCircuit.value (@Eref VarOrder.T identifier) store te = Store.acc identifier store.
Proof. reflexivity. Qed.
Definition misa_reset := [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true].
Definition status_reset := [::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
Definition satp_port (s:Store.t) : option bits := (choose s (79235%num) (Some (Store.acc (79234%num) s)) None).
Definition satp_write (s : Store.t) : option bits :=
 let e30939 := choose s (30905%num) (Some (Store.acc (30967%num) s)) None in
 let e30938 := choose s (30706%num) e30939 None in
 let e30937 := choose s (30666%num) e30938 None in
 let e30931 := choose s (30588%num) e30937 None in
 let e30935 := choose s (28562%num) (Some (Store.acc (30936%num) s)) e30931 in
 let e30934 := choose s (28545%num) e30935 e30931 in
 let e30933 := choose s (28538%num) e30934 e30931 in
 let e30932 := choose s (28500%num) e30933 e30931 in
 let e30925 := choose s (28418%num) e30932 e30931 in
 let e30929 := choose s (26392%num) (Some (Store.acc (30930%num) s)) e30925 in
 let e30928 := choose s (26375%num) e30929 e30925 in
 let e30927 := choose s (26368%num) e30928 e30925 in
 let e30926 := choose s (26329%num) e30927 e30925 in
 let e30920 := choose s (26247%num) e30926 e30925 in
 let e30923 := choose s (24187%num) (Some (Store.acc (30924%num) s)) e30920 in
 let e30922 := choose s (24168%num) e30923 e30920 in
 let e30921 := choose s (24129%num) e30922 e30920 in
 let e30914 := choose s (24051%num) e30921 e30920 in
 let e30918 := choose s (22025%num) (Some (Store.acc (30919%num) s)) e30914 in
 let e30917 := choose s (22008%num) e30918 e30914 in
 let e30916 := choose s (22003%num) e30917 e30914 in
 let e30915 := choose s (21965%num) e30916 e30914 in
 let e30908 := choose s (21887%num) e30915 e30914 in
 let e30912 := choose s (19693%num) (Some (Store.acc (30913%num) s)) e30908 in
 let e30911 := choose s (19676%num) e30912 e30908 in
 let e30910 := choose s (19670%num) e30911 e30908 in
 let e30909 := choose s (19631%num) e30910 e30908 in
 let e30907 := choose s (19553%num) e30909 e30908 in
 let e30906 := choose s (11610%num) e30907 None in
 e30906.
Lemma satp_paths choices phase te s prior recent :
 equations choices phase te s satp_slice -> widths te satp_widths ->
 TE.vtyp (76565%num) te = Fuint 64 -> TE.vtyp (76566%num) te = Fuint 64 ->
 TE.vtyp (11069%num) te = Fuint 64 -> control prior recent s ->
 linked prior recent s (76565%num) (76566%num) (11069%num) satp_port ->
 compatible prior (76565%num) satp_port (satp_write s) ->
 (cold recent = false -> (Store.acc (9974%num) s) = [::true]) /\
 wire te s (11619%num) (zeros 64) /\
 wire te s (11618%num) (resolve (satp_write s) (Store.acc (11069%num) s)) /\
 wire te s (76669%num) (resolve (satp_port s) (Store.acc (76565%num) s)).
Proof.
 move=> E T Tv Td Tr [_ [_ [_ [Sync Same]]]] L A.
 have Eff := effective _ _ _ _ _ _ _ _ L A.
 destruct L as [V [D [R [Warm _]]]].
 have H76553 : wire te s (76565%num) (Store.acc (76565%num) s).
 { split; first exact Tv. by rewrite V /apply_update twice. }
 have H76554 : wire te s (76566%num) (Store.acc (76566%num) s) := conj Td D.
 have H11069 : wire te s (11069%num) (Store.acc (11069%num) s) := conj Tr R.
 have Diff : cold recent = false -> (Store.acc (76566%num) s) = norm (resolve (satp_write s) (Store.acc (11069%num) s)).
 { move=> C. by rewrite (Warm C) -Eff. }
 destruct T as [T9672 T].
 destruct T as [T9072 T].
 destruct T as [T7706 T].
 destruct T as [T8620 T].
 destruct T as [T76114 T].
 destruct T as [T10487 T].
 destruct T as [T12156 T].
 destruct T as [T30913 T].
 destruct T as [T30919 T].
 destruct T as [T30924 T].
 destruct T as [T30930 T].
 destruct T as [T30936 T].
 destruct T as [T30967 T].
 destruct T as [T11070 T].
 destruct T as [T10162 T].
 destruct T as [T79222 T].
 destruct E as [E76685 E].
 destruct E as [E76114 E].
 destruct E as [E8620 E].
 destruct E as [E7705 E].
 destruct E as [E7706 E].
 destruct E as [E9071 E].
 destruct E as [E9072 E].
 destruct E as [E9672 E].
 destruct E as [E30913 E].
 destruct E as [E30919 E].
 destruct E as [E30924 E].
 destruct E as [E30930 E].
 destruct E as [E30936 E].
 destruct E as [E30967 E].
 destruct E as [E11070 E].
 destruct E as [E21029 E].
 destruct E as [E30939 E].
 destruct E as [E30938 E].
 destruct E as [E30937 E].
 destruct E as [E30931 E].
 destruct E as [E30935 E].
 destruct E as [E30934 E].
 destruct E as [E30933 E].
 destruct E as [E30932 E].
 destruct E as [E30925 E].
 destruct E as [E30929 E].
 destruct E as [E30928 E].
 destruct E as [E30927 E].
 destruct E as [E30926 E].
 destruct E as [E30920 E].
 destruct E as [E30923 E].
 destruct E as [E30922 E].
 destruct E as [E30921 E].
 destruct E as [E30914 E].
 destruct E as [E30918 E].
 destruct E as [E30917 E].
 destruct E as [E30916 E].
 destruct E as [E30915 E].
 destruct E as [E30908 E].
 destruct E as [E30912 E].
 destruct E as [E30911 E].
 destruct E as [E30910 E].
 destruct E as [E30909 E].
 destruct E as [E30907 E].
 destruct E as [E30906 E].
 destruct E as [E13538 E].
 destruct E as [E12156 E].
 destruct E as [E10487 E].
 destruct E as [E9974 E].
 destruct E as [E13034 E].
 destruct E as [E13033 E].
 destruct E as [E11619 E].
 destruct E as [E10162 E].
 destruct E as [E11618 E].
 destruct E as [E79222 E].
 destruct E as [E76657 E].
 have H76685 := alias choices phase te s (76697%num) (76566%num) _ E76685 H76554.
 have H76114 := connect choices phase te s (76126%num) (76697%num) _ E76114 T76114 H76685.
 have H8620 := connect choices phase te s (8620%num) (76126%num) _ E8620 T8620 H76114.
 have H7705 := alias choices phase te s (7705%num) (8620%num) _ E7705 H8620.
 have H7706 := connect choices phase te s (7706%num) (7705%num) _ E7706 T7706 H7705.
 have H9071 := alias choices phase te s (9071%num) (7706%num) _ E9071 H7706.
 have H9072 := connect choices phase te s (9072%num) (9071%num) _ E9072 T9072 H9071.
 have H9672 := connect choices phase te s (9672%num) (9072%num) _ E9672 T9672 H9072.
 have H30913 := leaf choices phase te s (30913%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30961%num)) (@Eref VarOrder.T (30960%num))) E30913 T30913.
 have H30919 := leaf choices phase te s (30919%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30956%num)) (@Eref VarOrder.T (30955%num))) E30919 T30919.
 have H30924 := leaf choices phase te s (30924%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30951%num)) (@Eref VarOrder.T (30950%num))) E30924 T30924.
 have H30930 := leaf choices phase te s (30930%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30946%num)) (@Eref VarOrder.T (30945%num))) E30930 T30930.
 have H30936 := leaf choices phase te s (30936%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30941%num)) (@Eref VarOrder.T (30940%num))) E30936 T30936.
 have H30967 := leaf choices phase te s (30967%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30969%num)) (@Eref VarOrder.T (30968%num))) E30967 T30967.
 have H11070 := connect choices phase te s (11070%num) (11069%num) _ E11070 T11070 H11069.
 have H21029 := alias choices phase te s (21029%num) (11070%num) _ E21029 H11070.
 pose e30939 := choose s (30905%num) (Some (Store.acc (30967%num) s)) None.
 have H30939 := branch choices phase te s (30939%num) (30905%num) (30967%num) (21029%num) (Some (Store.acc (30967%num) s)) None (Store.acc (11069%num) s) E30939 H30967 H21029.
 pose e30938 := choose s (30706%num) e30939 None.
 have H30938 := branch choices phase te s (30938%num) (30706%num) (30939%num) (21029%num) e30939 None (Store.acc (11069%num) s) E30938 H30939 H21029.
 pose e30937 := choose s (30666%num) e30938 None.
 have H30937 := branch choices phase te s (30937%num) (30666%num) (30938%num) (21029%num) e30938 None (Store.acc (11069%num) s) E30937 H30938 H21029.
 pose e30931 := choose s (30588%num) e30937 None.
 have H30931 := branch choices phase te s (30931%num) (30588%num) (30937%num) (21029%num) e30937 None (Store.acc (11069%num) s) E30931 H30937 H21029.
 pose e30935 := choose s (28562%num) (Some (Store.acc (30936%num) s)) e30931.
 have H30935 := branch choices phase te s (30935%num) (28562%num) (30936%num) (30931%num) (Some (Store.acc (30936%num) s)) e30931 (Store.acc (11069%num) s) E30935 H30936 H30931.
 pose e30934 := choose s (28545%num) e30935 e30931.
 have H30934 := branch choices phase te s (30934%num) (28545%num) (30935%num) (30931%num) e30935 e30931 (Store.acc (11069%num) s) E30934 H30935 H30931.
 pose e30933 := choose s (28538%num) e30934 e30931.
 have H30933 := branch choices phase te s (30933%num) (28538%num) (30934%num) (30931%num) e30934 e30931 (Store.acc (11069%num) s) E30933 H30934 H30931.
 pose e30932 := choose s (28500%num) e30933 e30931.
 have H30932 := branch choices phase te s (30932%num) (28500%num) (30933%num) (30931%num) e30933 e30931 (Store.acc (11069%num) s) E30932 H30933 H30931.
 pose e30925 := choose s (28418%num) e30932 e30931.
 have H30925 := branch choices phase te s (30925%num) (28418%num) (30932%num) (30931%num) e30932 e30931 (Store.acc (11069%num) s) E30925 H30932 H30931.
 pose e30929 := choose s (26392%num) (Some (Store.acc (30930%num) s)) e30925.
 have H30929 := branch choices phase te s (30929%num) (26392%num) (30930%num) (30925%num) (Some (Store.acc (30930%num) s)) e30925 (Store.acc (11069%num) s) E30929 H30930 H30925.
 pose e30928 := choose s (26375%num) e30929 e30925.
 have H30928 := branch choices phase te s (30928%num) (26375%num) (30929%num) (30925%num) e30929 e30925 (Store.acc (11069%num) s) E30928 H30929 H30925.
 pose e30927 := choose s (26368%num) e30928 e30925.
 have H30927 := branch choices phase te s (30927%num) (26368%num) (30928%num) (30925%num) e30928 e30925 (Store.acc (11069%num) s) E30927 H30928 H30925.
 pose e30926 := choose s (26329%num) e30927 e30925.
 have H30926 := branch choices phase te s (30926%num) (26329%num) (30927%num) (30925%num) e30927 e30925 (Store.acc (11069%num) s) E30926 H30927 H30925.
 pose e30920 := choose s (26247%num) e30926 e30925.
 have H30920 := branch choices phase te s (30920%num) (26247%num) (30926%num) (30925%num) e30926 e30925 (Store.acc (11069%num) s) E30920 H30926 H30925.
 pose e30923 := choose s (24187%num) (Some (Store.acc (30924%num) s)) e30920.
 have H30923 := branch choices phase te s (30923%num) (24187%num) (30924%num) (30920%num) (Some (Store.acc (30924%num) s)) e30920 (Store.acc (11069%num) s) E30923 H30924 H30920.
 pose e30922 := choose s (24168%num) e30923 e30920.
 have H30922 := branch choices phase te s (30922%num) (24168%num) (30923%num) (30920%num) e30923 e30920 (Store.acc (11069%num) s) E30922 H30923 H30920.
 pose e30921 := choose s (24129%num) e30922 e30920.
 have H30921 := branch choices phase te s (30921%num) (24129%num) (30922%num) (30920%num) e30922 e30920 (Store.acc (11069%num) s) E30921 H30922 H30920.
 pose e30914 := choose s (24051%num) e30921 e30920.
 have H30914 := branch choices phase te s (30914%num) (24051%num) (30921%num) (30920%num) e30921 e30920 (Store.acc (11069%num) s) E30914 H30921 H30920.
 pose e30918 := choose s (22025%num) (Some (Store.acc (30919%num) s)) e30914.
 have H30918 := branch choices phase te s (30918%num) (22025%num) (30919%num) (30914%num) (Some (Store.acc (30919%num) s)) e30914 (Store.acc (11069%num) s) E30918 H30919 H30914.
 pose e30917 := choose s (22008%num) e30918 e30914.
 have H30917 := branch choices phase te s (30917%num) (22008%num) (30918%num) (30914%num) e30918 e30914 (Store.acc (11069%num) s) E30917 H30918 H30914.
 pose e30916 := choose s (22003%num) e30917 e30914.
 have H30916 := branch choices phase te s (30916%num) (22003%num) (30917%num) (30914%num) e30917 e30914 (Store.acc (11069%num) s) E30916 H30917 H30914.
 pose e30915 := choose s (21965%num) e30916 e30914.
 have H30915 := branch choices phase te s (30915%num) (21965%num) (30916%num) (30914%num) e30916 e30914 (Store.acc (11069%num) s) E30915 H30916 H30914.
 pose e30908 := choose s (21887%num) e30915 e30914.
 have H30908 := branch choices phase te s (30908%num) (21887%num) (30915%num) (30914%num) e30915 e30914 (Store.acc (11069%num) s) E30908 H30915 H30914.
 pose e30912 := choose s (19693%num) (Some (Store.acc (30913%num) s)) e30908.
 have H30912 := branch choices phase te s (30912%num) (19693%num) (30913%num) (30908%num) (Some (Store.acc (30913%num) s)) e30908 (Store.acc (11069%num) s) E30912 H30913 H30908.
 pose e30911 := choose s (19676%num) e30912 e30908.
 have H30911 := branch choices phase te s (30911%num) (19676%num) (30912%num) (30908%num) e30912 e30908 (Store.acc (11069%num) s) E30911 H30912 H30908.
 pose e30910 := choose s (19670%num) e30911 e30908.
 have H30910 := branch choices phase te s (30910%num) (19670%num) (30911%num) (30908%num) e30911 e30908 (Store.acc (11069%num) s) E30910 H30911 H30908.
 pose e30909 := choose s (19631%num) e30910 e30908.
 have H30909 := branch choices phase te s (30909%num) (19631%num) (30910%num) (30908%num) e30910 e30908 (Store.acc (11069%num) s) E30909 H30910 H30908.
 pose e30907 := choose s (19553%num) e30909 e30908.
 have H30907 := branch choices phase te s (30907%num) (19553%num) (30909%num) (30908%num) e30909 e30908 (Store.acc (11069%num) s) E30907 H30909 H30908.
 pose e30906 := choose s (11610%num) e30907 None.
 have H30906 := branch choices phase te s (30906%num) (11610%num) (30907%num) (21029%num) e30907 None (Store.acc (11069%num) s) E30906 H30907 H21029.
 change (wire te s (30906%num) (resolve (satp_write s) (Store.acc (11069%num) s))) in H30906.
 have H13538 := alias choices phase te s (13538%num) (30906%num) _ E13538 H30906.
 have H12156 := connect choices phase te s (12156%num) (13538%num) _ E12156 T12156 H13538.
 have H10487 := connect choices phase te s (10487%num) (12156%num) _ E10487 T10487 H12156.
 have H13034 : wire te s (13034%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13034%num) _ E13034 Logic.eq_refl.
 have H13033 := alias choices phase te s (13033%num) (13034%num) _ E13033 H13034.
 have H11619 := alias choices phase te s (11619%num) (13033%num) _ E11619 H13033.
 have H10162 := connect choices phase te s (10162%num) (9672%num) _ E10162 T10162 H9672.
 have H11618 := select choices phase te s (11618%num) (10430%num) (10162%num) (12156%num) _ _ E11618 H10162 H12156.
 have H79222 := leaf choices phase te s (79234%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79237%num)) (@Eref VarOrder.T (79236%num))) E79222 T79222.
 have H76657 := select choices phase te s (76669%num) (79235%num) (79234%num) (76565%num) _ _ E76657 H79222 H76553.
 split.
 - move=> C. have Hd : wire te s (10487%num) (Store.acc (76566%num) s).
   { destruct H10487 as [Tb Val]. split; first exact Tb. by rewrite -D Val (Diff C). }
   exact (compare choices phase te s (9974%num) (9672%num) (10487%num) _ _ E9974 H9672 Hd Logic.eq_refl).
 split; first exact H11619. split.
 - destruct H11618 as [Ty Value]. split; first exact Ty.
   rewrite Value. unfold choose. case C: (active s (10430%num)); last reflexivity.
   by rewrite -D (Diff (Sync C)).
 - unfold satp_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76657.
Qed.
Definition misa_port (s:Store.t) : option bits := (choose s (79118%num) (Some (Store.acc (79117%num) s)) None).
Definition misa_write (s : Store.t) : option bits :=
 let e41685 := choose s (41651%num) (Some (Store.acc (41703%num) s)) None in
 let e41684 := choose s (30706%num) e41685 None in
 let e41683 := choose s (30666%num) e41684 None in
 let e41677 := choose s (30588%num) e41683 None in
 let e41681 := choose s (29325%num) (Some (Store.acc (41682%num) s)) e41677 in
 let e41680 := choose s (28545%num) e41681 e41677 in
 let e41679 := choose s (28538%num) e41680 e41677 in
 let e41678 := choose s (28500%num) e41679 e41677 in
 let e41671 := choose s (28418%num) e41678 e41677 in
 let e41675 := choose s (27155%num) (Some (Store.acc (41676%num) s)) e41671 in
 let e41674 := choose s (26375%num) e41675 e41671 in
 let e41673 := choose s (26368%num) e41674 e41671 in
 let e41672 := choose s (26329%num) e41673 e41671 in
 let e41666 := choose s (26247%num) e41672 e41671 in
 let e41669 := choose s (24950%num) (Some (Store.acc (41670%num) s)) e41666 in
 let e41668 := choose s (24168%num) e41669 e41666 in
 let e41667 := choose s (24129%num) e41668 e41666 in
 let e41660 := choose s (24051%num) e41667 e41666 in
 let e41664 := choose s (22788%num) (Some (Store.acc (41665%num) s)) e41660 in
 let e41663 := choose s (22008%num) e41664 e41660 in
 let e41662 := choose s (22003%num) e41663 e41660 in
 let e41661 := choose s (21965%num) e41662 e41660 in
 let e41654 := choose s (21887%num) e41661 e41660 in
 let e41658 := choose s (20456%num) (Some (Store.acc (41659%num) s)) e41654 in
 let e41657 := choose s (19676%num) e41658 e41654 in
 let e41656 := choose s (19670%num) e41657 e41654 in
 let e41655 := choose s (19631%num) e41656 e41654 in
 let e41653 := choose s (19553%num) e41655 e41654 in
 let e41652 := choose s (11610%num) e41653 None in
 e41652.
Lemma misa_paths choices phase te s prior recent :
 equations choices phase te s misa_slice -> widths te misa_widths ->
 TE.vtyp (76609%num) te = Fuint 64 -> TE.vtyp (76610%num) te = Fuint 64 ->
 TE.vtyp (11521%num) te = Fuint 64 -> control prior recent s ->
 linked prior recent s (76609%num) (76610%num) (11521%num) misa_port ->
 compatible prior (76609%num) misa_port (misa_write s) ->
 (cold recent = false -> (Store.acc (10024%num) s) = [::true]) /\
 wire te s (12071%num) misa_reset /\
 wire te s (12070%num) (resolve (misa_write s) (Store.acc (11521%num) s)) /\
 wire te s (76683%num) (resolve (misa_port s) (Store.acc (76609%num) s)) /\ wire te s (76684%num) misa_reset.
Proof.
 move=> E T Tv Td Tr [_ [_ [_ [Sync Same]]]] L A.
 have Eff := effective _ _ _ _ _ _ _ _ L A.
 destruct L as [V [D [R [Warm _]]]].
 have H76597 : wire te s (76609%num) (Store.acc (76609%num) s).
 { split; first exact Tv. by rewrite V /apply_update twice. }
 have H76598 : wire te s (76610%num) (Store.acc (76610%num) s) := conj Td D.
 have H11521 : wire te s (11521%num) (Store.acc (11521%num) s) := conj Tr R.
 have Diff : cold recent = false -> (Store.acc (76610%num) s) = norm (resolve (misa_write s) (Store.acc (11521%num) s)).
 { move=> C. by rewrite (Warm C) -Eff. }
 destruct T as [T9898 T].
 destruct T as [T9524 T].
 destruct T as [T8158 T].
 destruct T as [T8846 T].
 destruct T as [T76340 T].
 destruct T as [T10559 T].
 destruct T as [T12583 T].
 destruct T as [T41659 T].
 destruct T as [T41665 T].
 destruct T as [T41670 T].
 destruct T as [T41676 T].
 destruct T as [T41682 T].
 destruct T as [T41703 T].
 destruct T as [T11522 T].
 destruct T as [T10388 T].
 destruct T as [T79105 T].
 destruct E as [E76911 E].
 destruct E as [E76340 E].
 destruct E as [E8846 E].
 destruct E as [E8157 E].
 destruct E as [E8158 E].
 destruct E as [E9523 E].
 destruct E as [E9524 E].
 destruct E as [E9898 E].
 destruct E as [E41659 E].
 destruct E as [E41665 E].
 destruct E as [E41670 E].
 destruct E as [E41676 E].
 destruct E as [E41682 E].
 destruct E as [E41703 E].
 destruct E as [E11522 E].
 destruct E as [E20533 E].
 destruct E as [E41685 E].
 destruct E as [E41684 E].
 destruct E as [E41683 E].
 destruct E as [E41677 E].
 destruct E as [E41681 E].
 destruct E as [E41680 E].
 destruct E as [E41679 E].
 destruct E as [E41678 E].
 destruct E as [E41671 E].
 destruct E as [E41675 E].
 destruct E as [E41674 E].
 destruct E as [E41673 E].
 destruct E as [E41672 E].
 destruct E as [E41666 E].
 destruct E as [E41669 E].
 destruct E as [E41668 E].
 destruct E as [E41667 E].
 destruct E as [E41660 E].
 destruct E as [E41664 E].
 destruct E as [E41663 E].
 destruct E as [E41662 E].
 destruct E as [E41661 E].
 destruct E as [E41654 E].
 destruct E as [E41658 E].
 destruct E as [E41657 E].
 destruct E as [E41656 E].
 destruct E as [E41655 E].
 destruct E as [E41653 E].
 destruct E as [E41652 E].
 destruct E as [E13764 E].
 destruct E as [E12583 E].
 destruct E as [E10559 E].
 destruct E as [E10024 E].
 destruct E as [E13503 E].
 destruct E as [E13514 E].
 destruct E as [E13513 E].
 destruct E as [E13512 E].
 destruct E as [E13511 E].
 destruct E as [E13510 E].
 destruct E as [E13509 E].
 destruct E as [E13508 E].
 destruct E as [E13507 E].
 destruct E as [E13506 E].
 destruct E as [E13505 E].
 destruct E as [E13504 E].
 destruct E as [E13502 E].
 destruct E as [E13487 E].
 destruct E as [E13486 E].
 destruct E as [E13485 E].
 destruct E as [E12071 E].
 destruct E as [E10388 E].
 destruct E as [E12070 E].
 destruct E as [E79105 E].
 destruct E as [E76671 E].
 destruct E as [E79513 E].
 destruct E as [E79524 E].
 destruct E as [E79523 E].
 destruct E as [E79522 E].
 destruct E as [E79521 E].
 destruct E as [E79520 E].
 destruct E as [E79519 E].
 destruct E as [E79518 E].
 destruct E as [E79517 E].
 destruct E as [E79516 E].
 destruct E as [E79515 E].
 destruct E as [E79514 E].
 destruct E as [E79512 E].
 destruct E as [E76672 E].
 have H76911 := alias choices phase te s (76923%num) (76610%num) _ E76911 H76598.
 have H76340 := connect choices phase te s (76352%num) (76923%num) _ E76340 T76340 H76911.
 have H8846 := connect choices phase te s (8846%num) (76352%num) _ E8846 T8846 H76340.
 have H8157 := alias choices phase te s (8157%num) (8846%num) _ E8157 H8846.
 have H8158 := connect choices phase te s (8158%num) (8157%num) _ E8158 T8158 H8157.
 have H9523 := alias choices phase te s (9523%num) (8158%num) _ E9523 H8158.
 have H9524 := connect choices phase te s (9524%num) (9523%num) _ E9524 T9524 H9523.
 have H9898 := connect choices phase te s (9898%num) (9524%num) _ E9898 T9898 H9524.
 have H41659 := leaf choices phase te s (41659%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41699%num)) (@Eref VarOrder.T (41698%num))) E41659 T41659.
 have H41665 := leaf choices phase te s (41665%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41696%num)) (@Eref VarOrder.T (41695%num))) E41665 T41665.
 have H41670 := leaf choices phase te s (41670%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41693%num)) (@Eref VarOrder.T (41692%num))) E41670 T41670.
 have H41676 := leaf choices phase te s (41676%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41690%num)) (@Eref VarOrder.T (41689%num))) E41676 T41676.
 have H41682 := leaf choices phase te s (41682%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41687%num)) (@Eref VarOrder.T (41686%num))) E41682 T41682.
 have H41703 := leaf choices phase te s (41703%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41705%num)) (@Eref VarOrder.T (41704%num))) E41703 T41703.
 have H11522 := connect choices phase te s (11522%num) (11521%num) _ E11522 T11522 H11521.
 have H20533 := alias choices phase te s (20533%num) (11522%num) _ E20533 H11522.
 pose e41685 := choose s (41651%num) (Some (Store.acc (41703%num) s)) None.
 have H41685 := branch choices phase te s (41685%num) (41651%num) (41703%num) (20533%num) (Some (Store.acc (41703%num) s)) None (Store.acc (11521%num) s) E41685 H41703 H20533.
 pose e41684 := choose s (30706%num) e41685 None.
 have H41684 := branch choices phase te s (41684%num) (30706%num) (41685%num) (20533%num) e41685 None (Store.acc (11521%num) s) E41684 H41685 H20533.
 pose e41683 := choose s (30666%num) e41684 None.
 have H41683 := branch choices phase te s (41683%num) (30666%num) (41684%num) (20533%num) e41684 None (Store.acc (11521%num) s) E41683 H41684 H20533.
 pose e41677 := choose s (30588%num) e41683 None.
 have H41677 := branch choices phase te s (41677%num) (30588%num) (41683%num) (20533%num) e41683 None (Store.acc (11521%num) s) E41677 H41683 H20533.
 pose e41681 := choose s (29325%num) (Some (Store.acc (41682%num) s)) e41677.
 have H41681 := branch choices phase te s (41681%num) (29325%num) (41682%num) (41677%num) (Some (Store.acc (41682%num) s)) e41677 (Store.acc (11521%num) s) E41681 H41682 H41677.
 pose e41680 := choose s (28545%num) e41681 e41677.
 have H41680 := branch choices phase te s (41680%num) (28545%num) (41681%num) (41677%num) e41681 e41677 (Store.acc (11521%num) s) E41680 H41681 H41677.
 pose e41679 := choose s (28538%num) e41680 e41677.
 have H41679 := branch choices phase te s (41679%num) (28538%num) (41680%num) (41677%num) e41680 e41677 (Store.acc (11521%num) s) E41679 H41680 H41677.
 pose e41678 := choose s (28500%num) e41679 e41677.
 have H41678 := branch choices phase te s (41678%num) (28500%num) (41679%num) (41677%num) e41679 e41677 (Store.acc (11521%num) s) E41678 H41679 H41677.
 pose e41671 := choose s (28418%num) e41678 e41677.
 have H41671 := branch choices phase te s (41671%num) (28418%num) (41678%num) (41677%num) e41678 e41677 (Store.acc (11521%num) s) E41671 H41678 H41677.
 pose e41675 := choose s (27155%num) (Some (Store.acc (41676%num) s)) e41671.
 have H41675 := branch choices phase te s (41675%num) (27155%num) (41676%num) (41671%num) (Some (Store.acc (41676%num) s)) e41671 (Store.acc (11521%num) s) E41675 H41676 H41671.
 pose e41674 := choose s (26375%num) e41675 e41671.
 have H41674 := branch choices phase te s (41674%num) (26375%num) (41675%num) (41671%num) e41675 e41671 (Store.acc (11521%num) s) E41674 H41675 H41671.
 pose e41673 := choose s (26368%num) e41674 e41671.
 have H41673 := branch choices phase te s (41673%num) (26368%num) (41674%num) (41671%num) e41674 e41671 (Store.acc (11521%num) s) E41673 H41674 H41671.
 pose e41672 := choose s (26329%num) e41673 e41671.
 have H41672 := branch choices phase te s (41672%num) (26329%num) (41673%num) (41671%num) e41673 e41671 (Store.acc (11521%num) s) E41672 H41673 H41671.
 pose e41666 := choose s (26247%num) e41672 e41671.
 have H41666 := branch choices phase te s (41666%num) (26247%num) (41672%num) (41671%num) e41672 e41671 (Store.acc (11521%num) s) E41666 H41672 H41671.
 pose e41669 := choose s (24950%num) (Some (Store.acc (41670%num) s)) e41666.
 have H41669 := branch choices phase te s (41669%num) (24950%num) (41670%num) (41666%num) (Some (Store.acc (41670%num) s)) e41666 (Store.acc (11521%num) s) E41669 H41670 H41666.
 pose e41668 := choose s (24168%num) e41669 e41666.
 have H41668 := branch choices phase te s (41668%num) (24168%num) (41669%num) (41666%num) e41669 e41666 (Store.acc (11521%num) s) E41668 H41669 H41666.
 pose e41667 := choose s (24129%num) e41668 e41666.
 have H41667 := branch choices phase te s (41667%num) (24129%num) (41668%num) (41666%num) e41668 e41666 (Store.acc (11521%num) s) E41667 H41668 H41666.
 pose e41660 := choose s (24051%num) e41667 e41666.
 have H41660 := branch choices phase te s (41660%num) (24051%num) (41667%num) (41666%num) e41667 e41666 (Store.acc (11521%num) s) E41660 H41667 H41666.
 pose e41664 := choose s (22788%num) (Some (Store.acc (41665%num) s)) e41660.
 have H41664 := branch choices phase te s (41664%num) (22788%num) (41665%num) (41660%num) (Some (Store.acc (41665%num) s)) e41660 (Store.acc (11521%num) s) E41664 H41665 H41660.
 pose e41663 := choose s (22008%num) e41664 e41660.
 have H41663 := branch choices phase te s (41663%num) (22008%num) (41664%num) (41660%num) e41664 e41660 (Store.acc (11521%num) s) E41663 H41664 H41660.
 pose e41662 := choose s (22003%num) e41663 e41660.
 have H41662 := branch choices phase te s (41662%num) (22003%num) (41663%num) (41660%num) e41663 e41660 (Store.acc (11521%num) s) E41662 H41663 H41660.
 pose e41661 := choose s (21965%num) e41662 e41660.
 have H41661 := branch choices phase te s (41661%num) (21965%num) (41662%num) (41660%num) e41662 e41660 (Store.acc (11521%num) s) E41661 H41662 H41660.
 pose e41654 := choose s (21887%num) e41661 e41660.
 have H41654 := branch choices phase te s (41654%num) (21887%num) (41661%num) (41660%num) e41661 e41660 (Store.acc (11521%num) s) E41654 H41661 H41660.
 pose e41658 := choose s (20456%num) (Some (Store.acc (41659%num) s)) e41654.
 have H41658 := branch choices phase te s (41658%num) (20456%num) (41659%num) (41654%num) (Some (Store.acc (41659%num) s)) e41654 (Store.acc (11521%num) s) E41658 H41659 H41654.
 pose e41657 := choose s (19676%num) e41658 e41654.
 have H41657 := branch choices phase te s (41657%num) (19676%num) (41658%num) (41654%num) e41658 e41654 (Store.acc (11521%num) s) E41657 H41658 H41654.
 pose e41656 := choose s (19670%num) e41657 e41654.
 have H41656 := branch choices phase te s (41656%num) (19670%num) (41657%num) (41654%num) e41657 e41654 (Store.acc (11521%num) s) E41656 H41657 H41654.
 pose e41655 := choose s (19631%num) e41656 e41654.
 have H41655 := branch choices phase te s (41655%num) (19631%num) (41656%num) (41654%num) e41656 e41654 (Store.acc (11521%num) s) E41655 H41656 H41654.
 pose e41653 := choose s (19553%num) e41655 e41654.
 have H41653 := branch choices phase te s (41653%num) (19553%num) (41655%num) (41654%num) e41655 e41654 (Store.acc (11521%num) s) E41653 H41655 H41654.
 pose e41652 := choose s (11610%num) e41653 None.
 have H41652 := branch choices phase te s (41652%num) (11610%num) (41653%num) (20533%num) e41653 None (Store.acc (11521%num) s) E41652 H41653 H20533.
 change (wire te s (41652%num) (resolve (misa_write s) (Store.acc (11521%num) s))) in H41652.
 have H13764 := alias choices phase te s (13764%num) (41652%num) _ E13764 H41652.
 have H12583 := connect choices phase te s (12583%num) (13764%num) _ E12583 T12583 H13764.
 have H10559 := connect choices phase te s (10559%num) (12583%num) _ E10559 T10559 H12583.
 have [CT13503 CV13503] := CSRZero.CSRZero.node choices phase [::] te s (13503%num) _ E13503 Logic.eq_refl.
 change (TE.vtyp (13503%num) te = Fuint 64) in CT13503.
 change ((Store.acc (13503%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13503.
 have [CT13514 CV13514] := CSRZero.CSRZero.node choices phase [::] te s (13514%num) _ E13514 Logic.eq_refl.
 change (TE.vtyp (13514%num) te = Fuint 1) in CT13514.
 change ((Store.acc (13514%num) s) = [::true]) in CV13514.
 have [CT13513 CV13513] := CSRZero.CSRZero.node choices phase [::] te s (13513%num) _ E13513 Logic.eq_refl.
 rewrite value_binary in CV13513. cbn [LoFirrtl.type_of_fexpr] in CT13513,CV13513.
 rewrite CT13514 in CT13513,CV13513.
 rewrite !value_ref CV13514 in CV13513.
 change (TE.vtyp (13513%num) te = Fuint 1) in CT13513.
 change ((Store.acc (13513%num) s) = [::true]) in CV13513.
 have [CT13512 CV13512] := CSRZero.CSRZero.node choices phase [::] te s (13512%num) _ E13512 Logic.eq_refl.
 change (TE.vtyp (13512%num) te = Fuint 9) in CT13512.
 change ((Store.acc (13512%num) s) = [::false;false;false;false;false;false;false;false;true]) in CV13512.
 have [CT13511 CV13511] := CSRZero.CSRZero.node choices phase [::] te s (13511%num) _ E13511 Logic.eq_refl.
 rewrite value_binary in CV13511. cbn [LoFirrtl.type_of_fexpr] in CT13511,CV13511.
 rewrite CT13513 CT13512 in CT13511,CV13511.
 rewrite !value_ref CV13513 CV13512 in CV13511.
 change (TE.vtyp (13511%num) te = Fuint 9) in CT13511.
 change ((Store.acc (13511%num) s) = [::true;false;false;false;false;false;false;false;true]) in CV13511.
 have [CT13510 CV13510] := CSRZero.CSRZero.node choices phase [::] te s (13510%num) _ E13510 Logic.eq_refl.
 change (TE.vtyp (13510%num) te = Fuint 13) in CT13510.
 change ((Store.acc (13510%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13510.
 have [CT13509 CV13509] := CSRZero.CSRZero.node choices phase [::] te s (13509%num) _ E13509 Logic.eq_refl.
 rewrite value_binary in CV13509. cbn [LoFirrtl.type_of_fexpr] in CT13509,CV13509.
 rewrite CT13511 CT13510 in CT13509,CV13509.
 rewrite !value_ref CV13511 CV13510 in CV13509.
 change (TE.vtyp (13509%num) te = Fuint 13) in CT13509.
 change ((Store.acc (13509%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;true]) in CV13509.
 have [CT13508 CV13508] := CSRZero.CSRZero.node choices phase [::] te s (13508%num) _ E13508 Logic.eq_refl.
 change (TE.vtyp (13508%num) te = Fuint 3) in CT13508.
 change ((Store.acc (13508%num) s) = [::false;false;true]) in CV13508.
 have [CT13507 CV13507] := CSRZero.CSRZero.node choices phase [::] te s (13507%num) _ E13507 Logic.eq_refl.
 rewrite value_binary in CV13507. cbn [LoFirrtl.type_of_fexpr] in CT13507,CV13507.
 rewrite CT13509 CT13508 in CT13507,CV13507.
 rewrite !value_ref CV13509 CV13508 in CV13507.
 change (TE.vtyp (13507%num) te = Fuint 13) in CT13507.
 change ((Store.acc (13507%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true]) in CV13507.
 have [CT13506 CV13506] := CSRZero.CSRZero.node choices phase [::] te s (13506%num) _ E13506 Logic.eq_refl.
 change (TE.vtyp (13506%num) te = Fuint 19) in CT13506.
 change ((Store.acc (13506%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13506.
 have [CT13505 CV13505] := CSRZero.CSRZero.node choices phase [::] te s (13505%num) _ E13505 Logic.eq_refl.
 rewrite value_binary in CV13505. cbn [LoFirrtl.type_of_fexpr] in CT13505,CV13505.
 rewrite CT13507 CT13506 in CT13505,CV13505.
 rewrite !value_ref CV13507 CV13506 in CV13505.
 change (TE.vtyp (13505%num) te = Fuint 19) in CT13505.
 change ((Store.acc (13505%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true]) in CV13505.
 have [CT13504 CV13504] := CSRZero.CSRZero.node choices phase [::] te s (13504%num) _ E13504 Logic.eq_refl.
 change (TE.vtyp (13504%num) te = Fuint 21) in CT13504.
 change ((Store.acc (13504%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13504.
 have [CT13502 CV13502] := CSRZero.CSRZero.node choices phase [::] te s (13502%num) _ E13502 Logic.eq_refl.
 rewrite value_binary in CV13502. cbn [LoFirrtl.type_of_fexpr] in CT13502,CV13502.
 rewrite CT13505 CT13504 in CT13502,CV13502.
 rewrite !value_ref CV13505 CV13504 in CV13502.
 change (TE.vtyp (13502%num) te = Fuint 21) in CT13502.
 change ((Store.acc (13502%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true]) in CV13502.
 have [CT13487 CV13487] := CSRZero.CSRZero.node choices phase [::] te s (13487%num) _ E13487 Logic.eq_refl.
 rewrite value_binary in CV13487. cbn [LoFirrtl.type_of_fexpr] in CT13487,CV13487.
 rewrite CT13503 CT13502 in CT13487,CV13487.
 rewrite !value_ref CV13503 CV13502 in CV13487.
 change (TE.vtyp (13487%num) te = Fuint 64) in CT13487.
 change ((Store.acc (13487%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13487.
 have H13487 : wire te s (13487%num) misa_reset := conj CT13487 CV13487.
 have H13486 := alias choices phase te s (13486%num) (13487%num) _ E13486 H13487.
 have H13485 := alias choices phase te s (13485%num) (13486%num) _ E13485 H13486.
 have H12071 := alias choices phase te s (12071%num) (13485%num) _ E12071 H13485.
 have H10388 := connect choices phase te s (10388%num) (9898%num) _ E10388 T10388 H9898.
 have H12070 := select choices phase te s (12070%num) (10430%num) (10388%num) (12583%num) _ _ E12070 H10388 H12583.
 have H79105 := leaf choices phase te s (79117%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79120%num)) (@Eref VarOrder.T (79119%num))) E79105 T79105.
 have H76671 := select choices phase te s (76683%num) (79118%num) (79117%num) (76609%num) _ _ E76671 H79105 H76597.
 have [CT79513 CV79513] := CSRZero.CSRZero.node choices phase [::] te s (79525%num) _ E79513 Logic.eq_refl.
 change (TE.vtyp (79525%num) te = Fuint 64) in CT79513.
 change ((Store.acc (79525%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79513.
 have [CT79524 CV79524] := CSRZero.CSRZero.node choices phase [::] te s (79536%num) _ E79524 Logic.eq_refl.
 change (TE.vtyp (79536%num) te = Fuint 1) in CT79524.
 change ((Store.acc (79536%num) s) = [::true]) in CV79524.
 have [CT79523 CV79523] := CSRZero.CSRZero.node choices phase [::] te s (79535%num) _ E79523 Logic.eq_refl.
 rewrite value_binary in CV79523. cbn [LoFirrtl.type_of_fexpr] in CT79523,CV79523.
 rewrite CT79524 in CT79523,CV79523.
 rewrite !value_ref CV79524 in CV79523.
 change (TE.vtyp (79535%num) te = Fuint 1) in CT79523.
 change ((Store.acc (79535%num) s) = [::true]) in CV79523.
 have [CT79522 CV79522] := CSRZero.CSRZero.node choices phase [::] te s (79534%num) _ E79522 Logic.eq_refl.
 change (TE.vtyp (79534%num) te = Fuint 19) in CT79522.
 change ((Store.acc (79534%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79522.
 have [CT79521 CV79521] := CSRZero.CSRZero.node choices phase [::] te s (79533%num) _ E79521 Logic.eq_refl.
 rewrite value_binary in CV79521. cbn [LoFirrtl.type_of_fexpr] in CT79521,CV79521.
 rewrite CT79523 CT79522 in CT79521,CV79521.
 rewrite !value_ref CV79523 CV79522 in CV79521.
 change (TE.vtyp (79533%num) te = Fuint 19) in CT79521.
 change ((Store.acc (79533%num) s) = [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79521.
 have [CT79520 CV79520] := CSRZero.CSRZero.node choices phase [::] te s (79532%num) _ E79520 Logic.eq_refl.
 change (TE.vtyp (79532%num) te = Fuint 9) in CT79520.
 change ((Store.acc (79532%num) s) = [::false;false;false;false;false;false;false;false;true]) in CV79520.
 have [CT79519 CV79519] := CSRZero.CSRZero.node choices phase [::] te s (79531%num) _ E79519 Logic.eq_refl.
 rewrite value_binary in CV79519. cbn [LoFirrtl.type_of_fexpr] in CT79519,CV79519.
 rewrite CT79521 CT79520 in CT79519,CV79519.
 rewrite !value_ref CV79521 CV79520 in CV79519.
 change (TE.vtyp (79531%num) te = Fuint 19) in CT79519.
 change ((Store.acc (79531%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;true]) in CV79519.
 have [CT79518 CV79518] := CSRZero.CSRZero.node choices phase [::] te s (79530%num) _ E79518 Logic.eq_refl.
 change (TE.vtyp (79530%num) te = Fuint 21) in CT79518.
 change ((Store.acc (79530%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79518.
 have [CT79517 CV79517] := CSRZero.CSRZero.node choices phase [::] te s (79529%num) _ E79517 Logic.eq_refl.
 rewrite value_binary in CV79517. cbn [LoFirrtl.type_of_fexpr] in CT79517,CV79517.
 rewrite CT79519 CT79518 in CT79517,CV79517.
 rewrite !value_ref CV79519 CV79518 in CV79517.
 change (TE.vtyp (79529%num) te = Fuint 21) in CT79517.
 change ((Store.acc (79529%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;true;false;true]) in CV79517.
 have [CT79516 CV79516] := CSRZero.CSRZero.node choices phase [::] te s (79528%num) _ E79516 Logic.eq_refl.
 change (TE.vtyp (79528%num) te = Fuint 13) in CT79516.
 change ((Store.acc (79528%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV79516.
 have [CT79515 CV79515] := CSRZero.CSRZero.node choices phase [::] te s (79527%num) _ E79515 Logic.eq_refl.
 rewrite value_binary in CV79515. cbn [LoFirrtl.type_of_fexpr] in CT79515,CV79515.
 rewrite CT79517 CT79516 in CT79515,CV79515.
 rewrite !value_ref CV79517 CV79516 in CV79515.
 change (TE.vtyp (79527%num) te = Fuint 21) in CT79515.
 change ((Store.acc (79527%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true]) in CV79515.
 have [CT79514 CV79514] := CSRZero.CSRZero.node choices phase [::] te s (79526%num) _ E79514 Logic.eq_refl.
 change (TE.vtyp (79526%num) te = Fuint 3) in CT79514.
 change ((Store.acc (79526%num) s) = [::false;false;true]) in CV79514.
 have [CT79512 CV79512] := CSRZero.CSRZero.node choices phase [::] te s (79524%num) _ E79512 Logic.eq_refl.
 rewrite value_binary in CV79512. cbn [LoFirrtl.type_of_fexpr] in CT79512,CV79512.
 rewrite CT79515 CT79514 in CT79512,CV79512.
 rewrite !value_ref CV79515 CV79514 in CV79512.
 change (TE.vtyp (79524%num) te = Fuint 21) in CT79512.
 change ((Store.acc (79524%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true]) in CV79512.
 have [CT76672 CV76672] := CSRZero.CSRZero.node choices phase [::] te s (76684%num) _ E76672 Logic.eq_refl.
 rewrite value_binary in CV76672. cbn [LoFirrtl.type_of_fexpr] in CT76672,CV76672.
 rewrite CT79513 CT79512 in CT76672,CV76672.
 rewrite !value_ref CV79513 CV79512 in CV76672.
 change (TE.vtyp (76684%num) te = Fuint 64) in CT76672.
 change ((Store.acc (76684%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV76672.
 have H76672 : wire te s (76684%num) misa_reset := conj CT76672 CV76672.
 split.
 - move=> C. have Hd : wire te s (10559%num) (Store.acc (76610%num) s).
   { destruct H10559 as [Tb Val]. split; first exact Tb. by rewrite -D Val (Diff C). }
   exact (compare choices phase te s (10024%num) (9898%num) (10559%num) _ _ E10024 H9898 Hd Logic.eq_refl).
 split; first exact H12071. split.
 - destruct H12070 as [Ty Value]. split; first exact Ty.
   rewrite Value. unfold choose. case C: (active s (10430%num)); last reflexivity.
   by rewrite -D (Diff (Sync C)).
 split; last exact H76672.
 - unfold misa_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76671.
Qed.
Definition sie_port (s:Store.t) : option bits := (choose s (79147%num) (Some (Store.acc (79146%num) s)) (choose s (79174%num) (Some (Store.acc (79173%num) s)) None)).
Definition sie_write (s : Store.t) : option bits :=
 let e41594 := choose s (41549%num) (Some (Store.acc (41642%num) s)) None in
 let e41593 := choose s (31548%num) (Some (Store.acc (41595%num) s)) e41594 in
 let e41592 := choose s (30706%num) e41593 None in
 let e41591 := choose s (30666%num) e41592 None in
 let e41583 := choose s (30588%num) e41591 None in
 let e41588 := choose s (29320%num) (Some (Store.acc (41590%num) s)) e41583 in
 let e41587 := choose s (28611%num) (Some (Store.acc (41589%num) s)) e41588 in
 let e41586 := choose s (28545%num) e41587 e41583 in
 let e41585 := choose s (28538%num) e41586 e41583 in
 let e41584 := choose s (28500%num) e41585 e41583 in
 let e41575 := choose s (28418%num) e41584 e41583 in
 let e41580 := choose s (27150%num) (Some (Store.acc (41582%num) s)) e41575 in
 let e41579 := choose s (26441%num) (Some (Store.acc (41581%num) s)) e41580 in
 let e41578 := choose s (26375%num) e41579 e41575 in
 let e41577 := choose s (26368%num) e41578 e41575 in
 let e41576 := choose s (26329%num) e41577 e41575 in
 let e41568 := choose s (26247%num) e41576 e41575 in
 let e41572 := choose s (24945%num) (Some (Store.acc (41574%num) s)) e41568 in
 let e41571 := choose s (24236%num) (Some (Store.acc (41573%num) s)) e41572 in
 let e41570 := choose s (24168%num) e41571 e41568 in
 let e41569 := choose s (24129%num) e41570 e41568 in
 let e41560 := choose s (24051%num) e41569 e41568 in
 let e41565 := choose s (22783%num) (Some (Store.acc (41567%num) s)) e41560 in
 let e41564 := choose s (22074%num) (Some (Store.acc (41566%num) s)) e41565 in
 let e41563 := choose s (22008%num) e41564 e41560 in
 let e41562 := choose s (22003%num) e41563 e41560 in
 let e41561 := choose s (21965%num) e41562 e41560 in
 let e41552 := choose s (21887%num) e41561 e41560 in
 let e41557 := choose s (20451%num) (Some (Store.acc (41559%num) s)) e41552 in
 let e41556 := choose s (19742%num) (Some (Store.acc (41558%num) s)) e41557 in
 let e41555 := choose s (19676%num) e41556 e41552 in
 let e41554 := choose s (19670%num) e41555 e41552 in
 let e41553 := choose s (19631%num) e41554 e41552 in
 let e41551 := choose s (19553%num) e41553 e41552 in
 let e41550 := choose s (11610%num) e41551 None in
 e41550.
Lemma sie_paths choices phase te s prior recent :
 equations choices phase te s sie_slice -> widths te sie_widths ->
 TE.vtyp (76585%num) te = Fuint 64 -> TE.vtyp (76586%num) te = Fuint 64 ->
 TE.vtyp (11515%num) te = Fuint 64 -> control prior recent s ->
 linked prior recent s (76585%num) (76586%num) (11515%num) sie_port ->
 compatible prior (76585%num) sie_port (sie_write s) ->
 (cold recent = false -> (Store.acc (9980%num) s) = [::true] /\ (Store.acc (10004%num) s) = [::true]) /\
 wire te s (12065%num) (zeros 64) /\
 wire te s (12064%num) (resolve (sie_write s) (Store.acc (11515%num) s)) /\
 wire te s (76687%num) (resolve (sie_port s) (Store.acc (76585%num) s)).
Proof.
 move=> E T Tv Td Tr [_ [_ [_ [Sync Same]]]] L A.
 have Eff := effective _ _ _ _ _ _ _ _ L A.
 destruct L as [V [D [R [Warm _]]]].
 have H76573 : wire te s (76585%num) (Store.acc (76585%num) s).
 { split; first exact Tv. by rewrite V /apply_update twice. }
 have H76574 : wire te s (76586%num) (Store.acc (76586%num) s) := conj Td D.
 have H11515 : wire te s (11515%num) (Store.acc (11515%num) s) := conj Tr R.
 have Diff : cold recent = false -> (Store.acc (76586%num) s) = norm (resolve (sie_write s) (Store.acc (11515%num) s)).
 { move=> C. by rewrite (Warm C) -Eff. }
 destruct T as [T9895 T].
 destruct T as [T9518 T].
 destruct T as [T8152 T].
 destruct T as [T8843 T].
 destruct T as [T76337 T].
 destruct T as [T10496 T].
 destruct T as [T12580 T].
 destruct T as [T41558 T].
 destruct T as [T41559 T].
 destruct T as [T41566 T].
 destruct T as [T41567 T].
 destruct T as [T41573 T].
 destruct T as [T41574 T].
 destruct T as [T41581 T].
 destruct T as [T41582 T].
 destruct T as [T41589 T].
 destruct T as [T41590 T].
 destruct T as [T41595 T].
 destruct T as [T41642 T].
 destruct T as [T11516 T].
 destruct T as [T10385 T].
 destruct T as [T79134 T].
 destruct T as [T79161 T].
 destruct E as [E76908 E].
 destruct E as [E76337 E].
 destruct E as [E8843 E].
 destruct E as [E8151 E].
 destruct E as [E8152 E].
 destruct E as [E9517 E].
 destruct E as [E9518 E].
 destruct E as [E9895 E].
 destruct E as [E41558 E].
 destruct E as [E41559 E].
 destruct E as [E41566 E].
 destruct E as [E41567 E].
 destruct E as [E41573 E].
 destruct E as [E41574 E].
 destruct E as [E41581 E].
 destruct E as [E41582 E].
 destruct E as [E41589 E].
 destruct E as [E41590 E].
 destruct E as [E41595 E].
 destruct E as [E41642 E].
 destruct E as [E11516 E].
 destruct E as [E21058 E].
 destruct E as [E41594 E].
 destruct E as [E41593 E].
 destruct E as [E41592 E].
 destruct E as [E41591 E].
 destruct E as [E41583 E].
 destruct E as [E41588 E].
 destruct E as [E41587 E].
 destruct E as [E41586 E].
 destruct E as [E41585 E].
 destruct E as [E41584 E].
 destruct E as [E41575 E].
 destruct E as [E41580 E].
 destruct E as [E41579 E].
 destruct E as [E41578 E].
 destruct E as [E41577 E].
 destruct E as [E41576 E].
 destruct E as [E41568 E].
 destruct E as [E41572 E].
 destruct E as [E41571 E].
 destruct E as [E41570 E].
 destruct E as [E41569 E].
 destruct E as [E41560 E].
 destruct E as [E41565 E].
 destruct E as [E41564 E].
 destruct E as [E41563 E].
 destruct E as [E41562 E].
 destruct E as [E41561 E].
 destruct E as [E41552 E].
 destruct E as [E41557 E].
 destruct E as [E41556 E].
 destruct E as [E41555 E].
 destruct E as [E41554 E].
 destruct E as [E41553 E].
 destruct E as [E41551 E].
 destruct E as [E41550 E].
 destruct E as [E13761 E].
 destruct E as [E12580 E].
 destruct E as [E10496 E].
 destruct E as [E9980 E].
 destruct E as [E13480 E].
 destruct E as [E13479 E].
 destruct E as [E12065 E].
 destruct E as [E10385 E].
 destruct E as [E12064 E].
 destruct E as [E79134 E].
 destruct E as [E79161 E].
 destruct E as [E79133 E].
 destruct E as [E76675 E].
 destruct E as [E10004 E].
 have H76908 := alias choices phase te s (76920%num) (76586%num) _ E76908 H76574.
 have H76337 := connect choices phase te s (76349%num) (76920%num) _ E76337 T76337 H76908.
 have H8843 := connect choices phase te s (8843%num) (76349%num) _ E8843 T8843 H76337.
 have H8151 := alias choices phase te s (8151%num) (8843%num) _ E8151 H8843.
 have H8152 := connect choices phase te s (8152%num) (8151%num) _ E8152 T8152 H8151.
 have H9517 := alias choices phase te s (9517%num) (8152%num) _ E9517 H8152.
 have H9518 := connect choices phase te s (9518%num) (9517%num) _ E9518 T9518 H9517.
 have H9895 := connect choices phase te s (9895%num) (9518%num) _ E9895 T9895 H9518.
 have H41558 := leaf choices phase te s (41558%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41638%num)) (@Eref VarOrder.T (41637%num))) E41558 T41558.
 have H41559 := leaf choices phase te s (41559%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41633%num)) (@Eref VarOrder.T (41632%num))) E41559 T41559.
 have H41566 := leaf choices phase te s (41566%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41630%num)) (@Eref VarOrder.T (41629%num))) E41566 T41566.
 have H41567 := leaf choices phase te s (41567%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41625%num)) (@Eref VarOrder.T (41624%num))) E41567 T41567.
 have H41573 := leaf choices phase te s (41573%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41622%num)) (@Eref VarOrder.T (41621%num))) E41573 T41573.
 have H41574 := leaf choices phase te s (41574%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41617%num)) (@Eref VarOrder.T (41616%num))) E41574 T41574.
 have H41581 := leaf choices phase te s (41581%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41614%num)) (@Eref VarOrder.T (41613%num))) E41581 T41581.
 have H41582 := leaf choices phase te s (41582%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41609%num)) (@Eref VarOrder.T (41608%num))) E41582 T41582.
 have H41589 := leaf choices phase te s (41589%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41606%num)) (@Eref VarOrder.T (41605%num))) E41589 T41589.
 have H41590 := leaf choices phase te s (41590%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41601%num)) (@Eref VarOrder.T (41600%num))) E41590 T41590.
 have H41595 := leaf choices phase te s (41595%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41597%num)) (@Eref VarOrder.T (41596%num))) E41595 T41595.
 have H41642 := leaf choices phase te s (41642%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41644%num)) (@Eref VarOrder.T (41643%num))) E41642 T41642.
 have H11516 := connect choices phase te s (11516%num) (11515%num) _ E11516 T11516 H11515.
 have H21058 := alias choices phase te s (21058%num) (11516%num) _ E21058 H11516.
 pose e41594 := choose s (41549%num) (Some (Store.acc (41642%num) s)) None.
 have H41594 := branch choices phase te s (41594%num) (41549%num) (41642%num) (21058%num) (Some (Store.acc (41642%num) s)) None (Store.acc (11515%num) s) E41594 H41642 H21058.
 pose e41593 := choose s (31548%num) (Some (Store.acc (41595%num) s)) e41594.
 have H41593 := branch choices phase te s (41593%num) (31548%num) (41595%num) (41594%num) (Some (Store.acc (41595%num) s)) e41594 (Store.acc (11515%num) s) E41593 H41595 H41594.
 pose e41592 := choose s (30706%num) e41593 None.
 have H41592 := branch choices phase te s (41592%num) (30706%num) (41593%num) (21058%num) e41593 None (Store.acc (11515%num) s) E41592 H41593 H21058.
 pose e41591 := choose s (30666%num) e41592 None.
 have H41591 := branch choices phase te s (41591%num) (30666%num) (41592%num) (21058%num) e41592 None (Store.acc (11515%num) s) E41591 H41592 H21058.
 pose e41583 := choose s (30588%num) e41591 None.
 have H41583 := branch choices phase te s (41583%num) (30588%num) (41591%num) (21058%num) e41591 None (Store.acc (11515%num) s) E41583 H41591 H21058.
 pose e41588 := choose s (29320%num) (Some (Store.acc (41590%num) s)) e41583.
 have H41588 := branch choices phase te s (41588%num) (29320%num) (41590%num) (41583%num) (Some (Store.acc (41590%num) s)) e41583 (Store.acc (11515%num) s) E41588 H41590 H41583.
 pose e41587 := choose s (28611%num) (Some (Store.acc (41589%num) s)) e41588.
 have H41587 := branch choices phase te s (41587%num) (28611%num) (41589%num) (41588%num) (Some (Store.acc (41589%num) s)) e41588 (Store.acc (11515%num) s) E41587 H41589 H41588.
 pose e41586 := choose s (28545%num) e41587 e41583.
 have H41586 := branch choices phase te s (41586%num) (28545%num) (41587%num) (41583%num) e41587 e41583 (Store.acc (11515%num) s) E41586 H41587 H41583.
 pose e41585 := choose s (28538%num) e41586 e41583.
 have H41585 := branch choices phase te s (41585%num) (28538%num) (41586%num) (41583%num) e41586 e41583 (Store.acc (11515%num) s) E41585 H41586 H41583.
 pose e41584 := choose s (28500%num) e41585 e41583.
 have H41584 := branch choices phase te s (41584%num) (28500%num) (41585%num) (41583%num) e41585 e41583 (Store.acc (11515%num) s) E41584 H41585 H41583.
 pose e41575 := choose s (28418%num) e41584 e41583.
 have H41575 := branch choices phase te s (41575%num) (28418%num) (41584%num) (41583%num) e41584 e41583 (Store.acc (11515%num) s) E41575 H41584 H41583.
 pose e41580 := choose s (27150%num) (Some (Store.acc (41582%num) s)) e41575.
 have H41580 := branch choices phase te s (41580%num) (27150%num) (41582%num) (41575%num) (Some (Store.acc (41582%num) s)) e41575 (Store.acc (11515%num) s) E41580 H41582 H41575.
 pose e41579 := choose s (26441%num) (Some (Store.acc (41581%num) s)) e41580.
 have H41579 := branch choices phase te s (41579%num) (26441%num) (41581%num) (41580%num) (Some (Store.acc (41581%num) s)) e41580 (Store.acc (11515%num) s) E41579 H41581 H41580.
 pose e41578 := choose s (26375%num) e41579 e41575.
 have H41578 := branch choices phase te s (41578%num) (26375%num) (41579%num) (41575%num) e41579 e41575 (Store.acc (11515%num) s) E41578 H41579 H41575.
 pose e41577 := choose s (26368%num) e41578 e41575.
 have H41577 := branch choices phase te s (41577%num) (26368%num) (41578%num) (41575%num) e41578 e41575 (Store.acc (11515%num) s) E41577 H41578 H41575.
 pose e41576 := choose s (26329%num) e41577 e41575.
 have H41576 := branch choices phase te s (41576%num) (26329%num) (41577%num) (41575%num) e41577 e41575 (Store.acc (11515%num) s) E41576 H41577 H41575.
 pose e41568 := choose s (26247%num) e41576 e41575.
 have H41568 := branch choices phase te s (41568%num) (26247%num) (41576%num) (41575%num) e41576 e41575 (Store.acc (11515%num) s) E41568 H41576 H41575.
 pose e41572 := choose s (24945%num) (Some (Store.acc (41574%num) s)) e41568.
 have H41572 := branch choices phase te s (41572%num) (24945%num) (41574%num) (41568%num) (Some (Store.acc (41574%num) s)) e41568 (Store.acc (11515%num) s) E41572 H41574 H41568.
 pose e41571 := choose s (24236%num) (Some (Store.acc (41573%num) s)) e41572.
 have H41571 := branch choices phase te s (41571%num) (24236%num) (41573%num) (41572%num) (Some (Store.acc (41573%num) s)) e41572 (Store.acc (11515%num) s) E41571 H41573 H41572.
 pose e41570 := choose s (24168%num) e41571 e41568.
 have H41570 := branch choices phase te s (41570%num) (24168%num) (41571%num) (41568%num) e41571 e41568 (Store.acc (11515%num) s) E41570 H41571 H41568.
 pose e41569 := choose s (24129%num) e41570 e41568.
 have H41569 := branch choices phase te s (41569%num) (24129%num) (41570%num) (41568%num) e41570 e41568 (Store.acc (11515%num) s) E41569 H41570 H41568.
 pose e41560 := choose s (24051%num) e41569 e41568.
 have H41560 := branch choices phase te s (41560%num) (24051%num) (41569%num) (41568%num) e41569 e41568 (Store.acc (11515%num) s) E41560 H41569 H41568.
 pose e41565 := choose s (22783%num) (Some (Store.acc (41567%num) s)) e41560.
 have H41565 := branch choices phase te s (41565%num) (22783%num) (41567%num) (41560%num) (Some (Store.acc (41567%num) s)) e41560 (Store.acc (11515%num) s) E41565 H41567 H41560.
 pose e41564 := choose s (22074%num) (Some (Store.acc (41566%num) s)) e41565.
 have H41564 := branch choices phase te s (41564%num) (22074%num) (41566%num) (41565%num) (Some (Store.acc (41566%num) s)) e41565 (Store.acc (11515%num) s) E41564 H41566 H41565.
 pose e41563 := choose s (22008%num) e41564 e41560.
 have H41563 := branch choices phase te s (41563%num) (22008%num) (41564%num) (41560%num) e41564 e41560 (Store.acc (11515%num) s) E41563 H41564 H41560.
 pose e41562 := choose s (22003%num) e41563 e41560.
 have H41562 := branch choices phase te s (41562%num) (22003%num) (41563%num) (41560%num) e41563 e41560 (Store.acc (11515%num) s) E41562 H41563 H41560.
 pose e41561 := choose s (21965%num) e41562 e41560.
 have H41561 := branch choices phase te s (41561%num) (21965%num) (41562%num) (41560%num) e41562 e41560 (Store.acc (11515%num) s) E41561 H41562 H41560.
 pose e41552 := choose s (21887%num) e41561 e41560.
 have H41552 := branch choices phase te s (41552%num) (21887%num) (41561%num) (41560%num) e41561 e41560 (Store.acc (11515%num) s) E41552 H41561 H41560.
 pose e41557 := choose s (20451%num) (Some (Store.acc (41559%num) s)) e41552.
 have H41557 := branch choices phase te s (41557%num) (20451%num) (41559%num) (41552%num) (Some (Store.acc (41559%num) s)) e41552 (Store.acc (11515%num) s) E41557 H41559 H41552.
 pose e41556 := choose s (19742%num) (Some (Store.acc (41558%num) s)) e41557.
 have H41556 := branch choices phase te s (41556%num) (19742%num) (41558%num) (41557%num) (Some (Store.acc (41558%num) s)) e41557 (Store.acc (11515%num) s) E41556 H41558 H41557.
 pose e41555 := choose s (19676%num) e41556 e41552.
 have H41555 := branch choices phase te s (41555%num) (19676%num) (41556%num) (41552%num) e41556 e41552 (Store.acc (11515%num) s) E41555 H41556 H41552.
 pose e41554 := choose s (19670%num) e41555 e41552.
 have H41554 := branch choices phase te s (41554%num) (19670%num) (41555%num) (41552%num) e41555 e41552 (Store.acc (11515%num) s) E41554 H41555 H41552.
 pose e41553 := choose s (19631%num) e41554 e41552.
 have H41553 := branch choices phase te s (41553%num) (19631%num) (41554%num) (41552%num) e41554 e41552 (Store.acc (11515%num) s) E41553 H41554 H41552.
 pose e41551 := choose s (19553%num) e41553 e41552.
 have H41551 := branch choices phase te s (41551%num) (19553%num) (41553%num) (41552%num) e41553 e41552 (Store.acc (11515%num) s) E41551 H41553 H41552.
 pose e41550 := choose s (11610%num) e41551 None.
 have H41550 := branch choices phase te s (41550%num) (11610%num) (41551%num) (21058%num) e41551 None (Store.acc (11515%num) s) E41550 H41551 H21058.
 change (wire te s (41550%num) (resolve (sie_write s) (Store.acc (11515%num) s))) in H41550.
 have H13761 := alias choices phase te s (13761%num) (41550%num) _ E13761 H41550.
 have H12580 := connect choices phase te s (12580%num) (13761%num) _ E12580 T12580 H13761.
 have H10496 := connect choices phase te s (10496%num) (12580%num) _ E10496 T10496 H12580.
 have H13480 : wire te s (13480%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13480%num) _ E13480 Logic.eq_refl.
 have H13479 := alias choices phase te s (13479%num) (13480%num) _ E13479 H13480.
 have H12065 := alias choices phase te s (12065%num) (13479%num) _ E12065 H13479.
 have H10385 := connect choices phase te s (10385%num) (9895%num) _ E10385 T10385 H9895.
 have H12064 := select choices phase te s (12064%num) (10430%num) (10385%num) (12580%num) _ _ E12064 H10385 H12580.
 have H79134 := leaf choices phase te s (79146%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79149%num)) (@Eref VarOrder.T (79148%num))) E79134 T79134.
 have H79161 := leaf choices phase te s (79173%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79176%num)) (@Eref VarOrder.T (79175%num))) E79161 T79161.
 have H79133 := select choices phase te s (79145%num) (79174%num) (79173%num) (76585%num) _ _ E79133 H79161 H76573.
 have H76675 := select choices phase te s (76687%num) (79147%num) (79146%num) (79145%num) _ _ E76675 H79134 H79133.
 split.
 - move=> C. have Hd : wire te s (10496%num) (Store.acc (76586%num) s).
   { destruct H10496 as [Tb Val]. split; first exact Tb. by rewrite -D Val (Diff C). }
   split; last exact (compare choices phase te s (10004%num) (9895%num) (10496%num) _ _ E10004 H9895 Hd Logic.eq_refl).
   exact (compare choices phase te s (9980%num) (9895%num) (10496%num) _ _ E9980 H9895 Hd Logic.eq_refl).
 split; first exact H12065. split.
 - destruct H12064 as [Ty Value]. split; first exact Ty.
   rewrite Value. unfold choose. case C: (active s (10430%num)); last reflexivity.
   by rewrite -D (Diff (Sync C)).
 - unfold sie_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76675.
Qed.
Definition sip_port (s:Store.t) : option bits := (choose s (78917%num) (Some (Store.acc (78916%num) s)) (choose s (78925%num) (Some (Store.acc (78924%num) s)) None)).
Definition sip_write (s : Store.t) : option bits :=
 let e41279 := choose s (41234%num) (Some (Store.acc (41327%num) s)) None in
 let e41278 := choose s (30976%num) (Some (Store.acc (41280%num) s)) e41279 in
 let e41277 := choose s (30706%num) e41278 None in
 let e41276 := choose s (30666%num) e41277 None in
 let e41268 := choose s (30588%num) e41276 None in
 let e41273 := choose s (29296%num) (Some (Store.acc (41275%num) s)) e41268 in
 let e41272 := choose s (28567%num) (Some (Store.acc (41274%num) s)) e41273 in
 let e41271 := choose s (28545%num) e41272 e41268 in
 let e41270 := choose s (28538%num) e41271 e41268 in
 let e41269 := choose s (28500%num) e41270 e41268 in
 let e41260 := choose s (28418%num) e41269 e41268 in
 let e41265 := choose s (27126%num) (Some (Store.acc (41267%num) s)) e41260 in
 let e41264 := choose s (26397%num) (Some (Store.acc (41266%num) s)) e41265 in
 let e41263 := choose s (26375%num) e41264 e41260 in
 let e41262 := choose s (26368%num) e41263 e41260 in
 let e41261 := choose s (26329%num) e41262 e41260 in
 let e41253 := choose s (26247%num) e41261 e41260 in
 let e41257 := choose s (24921%num) (Some (Store.acc (41259%num) s)) e41253 in
 let e41256 := choose s (24192%num) (Some (Store.acc (41258%num) s)) e41257 in
 let e41255 := choose s (24168%num) e41256 e41253 in
 let e41254 := choose s (24129%num) e41255 e41253 in
 let e41245 := choose s (24051%num) e41254 e41253 in
 let e41250 := choose s (22759%num) (Some (Store.acc (41252%num) s)) e41245 in
 let e41249 := choose s (22030%num) (Some (Store.acc (41251%num) s)) e41250 in
 let e41248 := choose s (22008%num) e41249 e41245 in
 let e41247 := choose s (22003%num) e41248 e41245 in
 let e41246 := choose s (21965%num) e41247 e41245 in
 let e41237 := choose s (21887%num) e41246 e41245 in
 let e41242 := choose s (20427%num) (Some (Store.acc (41244%num) s)) e41237 in
 let e41241 := choose s (19698%num) (Some (Store.acc (41243%num) s)) e41242 in
 let e41240 := choose s (19676%num) e41241 e41237 in
 let e41239 := choose s (19670%num) e41240 e41237 in
 let e41238 := choose s (19631%num) e41239 e41237 in
 let e41236 := choose s (19553%num) e41238 e41237 in
 let e41235 := choose s (11610%num) e41236 None in
 e41235.
Lemma sip_paths choices phase te s prior recent :
 equations choices phase te s sip_slice -> widths te sip_widths ->
 TE.vtyp (76587%num) te = Fuint 64 -> TE.vtyp (76588%num) te = Fuint 64 ->
 TE.vtyp (11499%num) te = Fuint 64 -> control prior recent s ->
 linked prior recent s (76587%num) (76588%num) (11499%num) sip_port ->
 compatible prior (76587%num) sip_port (sip_write s) ->
 (cold recent = false -> (Store.acc (9978%num) s) = [::true] /\ (Store.acc (10006%num) s) = [::true]) /\
 wire te s (12049%num) (zeros 64) /\
 wire te s (12048%num) (resolve (sip_write s) (Store.acc (11499%num) s)) /\
 wire te s (76685%num) (resolve (sip_port s) (Store.acc (76587%num) s)) /\ TE.vtyp (76686%num) te = Fuint 12 /\ Store.acc (76686%num) s = zeros 12.
Proof.
 move=> E T Tv Td Tr [_ [_ [_ [Sync Same]]]] L A.
 have Eff := effective _ _ _ _ _ _ _ _ L A.
 destruct L as [V [D [R [Warm _]]]].
 have H76575 : wire te s (76587%num) (Store.acc (76587%num) s).
 { split; first exact Tv. by rewrite V /apply_update twice. }
 have H76576 : wire te s (76588%num) (Store.acc (76588%num) s) := conj Td D.
 have H11499 : wire te s (11499%num) (Store.acc (11499%num) s) := conj Tr R.
 have Diff : cold recent = false -> (Store.acc (76588%num) s) = norm (resolve (sip_write s) (Store.acc (11499%num) s)).
 { move=> C. by rewrite (Warm C) -Eff. }
 destruct T as [T9887 T].
 destruct T as [T9502 T].
 destruct T as [T8136 T].
 destruct T as [T8835 T].
 destruct T as [T76329 T].
 destruct T as [T10493 T].
 destruct T as [T12570 T].
 destruct T as [T41243 T].
 destruct T as [T41244 T].
 destruct T as [T41251 T].
 destruct T as [T41252 T].
 destruct T as [T41258 T].
 destruct T as [T41259 T].
 destruct T as [T41266 T].
 destruct T as [T41267 T].
 destruct T as [T41274 T].
 destruct T as [T41275 T].
 destruct T as [T41280 T].
 destruct T as [T41327 T].
 destruct T as [T11500 T].
 destruct T as [T10377 T].
 destruct T as [T78904 T].
 destruct T as [T78912 T].
 destruct E as [E76900 E].
 destruct E as [E76329 E].
 destruct E as [E8835 E].
 destruct E as [E8135 E].
 destruct E as [E8136 E].
 destruct E as [E9501 E].
 destruct E as [E9502 E].
 destruct E as [E9887 E].
 destruct E as [E41243 E].
 destruct E as [E41244 E].
 destruct E as [E41251 E].
 destruct E as [E41252 E].
 destruct E as [E41258 E].
 destruct E as [E41259 E].
 destruct E as [E41266 E].
 destruct E as [E41267 E].
 destruct E as [E41274 E].
 destruct E as [E41275 E].
 destruct E as [E41280 E].
 destruct E as [E41327 E].
 destruct E as [E11500 E].
 destruct E as [E21032 E].
 destruct E as [E41279 E].
 destruct E as [E41278 E].
 destruct E as [E41277 E].
 destruct E as [E41276 E].
 destruct E as [E41268 E].
 destruct E as [E41273 E].
 destruct E as [E41272 E].
 destruct E as [E41271 E].
 destruct E as [E41270 E].
 destruct E as [E41269 E].
 destruct E as [E41260 E].
 destruct E as [E41265 E].
 destruct E as [E41264 E].
 destruct E as [E41263 E].
 destruct E as [E41262 E].
 destruct E as [E41261 E].
 destruct E as [E41253 E].
 destruct E as [E41257 E].
 destruct E as [E41256 E].
 destruct E as [E41255 E].
 destruct E as [E41254 E].
 destruct E as [E41245 E].
 destruct E as [E41250 E].
 destruct E as [E41249 E].
 destruct E as [E41248 E].
 destruct E as [E41247 E].
 destruct E as [E41246 E].
 destruct E as [E41237 E].
 destruct E as [E41242 E].
 destruct E as [E41241 E].
 destruct E as [E41240 E].
 destruct E as [E41239 E].
 destruct E as [E41238 E].
 destruct E as [E41236 E].
 destruct E as [E41235 E].
 destruct E as [E13753 E].
 destruct E as [E12570 E].
 destruct E as [E10493 E].
 destruct E as [E9978 E].
 destruct E as [E13464 E].
 destruct E as [E13463 E].
 destruct E as [E12049 E].
 destruct E as [E10377 E].
 destruct E as [E12048 E].
 destruct E as [E78904 E].
 destruct E as [E78912 E].
 destruct E as [E78903 E].
 destruct E as [E76673 E].
 destruct E as [E10006 E].
 destruct E as [E79568 E].
 destruct E as [E79567 E].
 destruct E as [E79566 E].
 destruct E as [E79565 E].
 destruct E as [E79564 E].
 destruct E as [E79572 E].
 destruct E as [E79571 E].
 destruct E as [E79570 E].
 destruct E as [E79569 E].
 destruct E as [E79563 E].
 destruct E as [E79562 E].
 destruct E as [E79578 E].
 destruct E as [E79577 E].
 destruct E as [E79576 E].
 destruct E as [E79575 E].
 destruct E as [E79574 E].
 destruct E as [E79582 E].
 destruct E as [E79581 E].
 destruct E as [E79580 E].
 destruct E as [E79579 E].
 destruct E as [E79573 E].
 destruct E as [E79561 E].
 destruct E as [E76674 E].
 have H76900 := alias choices phase te s (76912%num) (76588%num) _ E76900 H76576.
 have H76329 := connect choices phase te s (76341%num) (76912%num) _ E76329 T76329 H76900.
 have H8835 := connect choices phase te s (8835%num) (76341%num) _ E8835 T8835 H76329.
 have H8135 := alias choices phase te s (8135%num) (8835%num) _ E8135 H8835.
 have H8136 := connect choices phase te s (8136%num) (8135%num) _ E8136 T8136 H8135.
 have H9501 := alias choices phase te s (9501%num) (8136%num) _ E9501 H8136.
 have H9502 := connect choices phase te s (9502%num) (9501%num) _ E9502 T9502 H9501.
 have H9887 := connect choices phase te s (9887%num) (9502%num) _ E9887 T9887 H9502.
 have H41243 := leaf choices phase te s (41243%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41323%num)) (@Eref VarOrder.T (41322%num))) E41243 T41243.
 have H41244 := leaf choices phase te s (41244%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41318%num)) (@Eref VarOrder.T (41317%num))) E41244 T41244.
 have H41251 := leaf choices phase te s (41251%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41315%num)) (@Eref VarOrder.T (41314%num))) E41251 T41251.
 have H41252 := leaf choices phase te s (41252%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41310%num)) (@Eref VarOrder.T (41309%num))) E41252 T41252.
 have H41258 := leaf choices phase te s (41258%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41307%num)) (@Eref VarOrder.T (41306%num))) E41258 T41258.
 have H41259 := leaf choices phase te s (41259%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41302%num)) (@Eref VarOrder.T (41301%num))) E41259 T41259.
 have H41266 := leaf choices phase te s (41266%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41299%num)) (@Eref VarOrder.T (41298%num))) E41266 T41266.
 have H41267 := leaf choices phase te s (41267%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41294%num)) (@Eref VarOrder.T (41293%num))) E41267 T41267.
 have H41274 := leaf choices phase te s (41274%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41291%num)) (@Eref VarOrder.T (41290%num))) E41274 T41274.
 have H41275 := leaf choices phase te s (41275%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41286%num)) (@Eref VarOrder.T (41285%num))) E41275 T41275.
 have H41280 := leaf choices phase te s (41280%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41282%num)) (@Eref VarOrder.T (41281%num))) E41280 T41280.
 have H41327 := leaf choices phase te s (41327%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41329%num)) (@Eref VarOrder.T (41328%num))) E41327 T41327.
 have H11500 := connect choices phase te s (11500%num) (11499%num) _ E11500 T11500 H11499.
 have H21032 := alias choices phase te s (21032%num) (11500%num) _ E21032 H11500.
 pose e41279 := choose s (41234%num) (Some (Store.acc (41327%num) s)) None.
 have H41279 := branch choices phase te s (41279%num) (41234%num) (41327%num) (21032%num) (Some (Store.acc (41327%num) s)) None (Store.acc (11499%num) s) E41279 H41327 H21032.
 pose e41278 := choose s (30976%num) (Some (Store.acc (41280%num) s)) e41279.
 have H41278 := branch choices phase te s (41278%num) (30976%num) (41280%num) (41279%num) (Some (Store.acc (41280%num) s)) e41279 (Store.acc (11499%num) s) E41278 H41280 H41279.
 pose e41277 := choose s (30706%num) e41278 None.
 have H41277 := branch choices phase te s (41277%num) (30706%num) (41278%num) (21032%num) e41278 None (Store.acc (11499%num) s) E41277 H41278 H21032.
 pose e41276 := choose s (30666%num) e41277 None.
 have H41276 := branch choices phase te s (41276%num) (30666%num) (41277%num) (21032%num) e41277 None (Store.acc (11499%num) s) E41276 H41277 H21032.
 pose e41268 := choose s (30588%num) e41276 None.
 have H41268 := branch choices phase te s (41268%num) (30588%num) (41276%num) (21032%num) e41276 None (Store.acc (11499%num) s) E41268 H41276 H21032.
 pose e41273 := choose s (29296%num) (Some (Store.acc (41275%num) s)) e41268.
 have H41273 := branch choices phase te s (41273%num) (29296%num) (41275%num) (41268%num) (Some (Store.acc (41275%num) s)) e41268 (Store.acc (11499%num) s) E41273 H41275 H41268.
 pose e41272 := choose s (28567%num) (Some (Store.acc (41274%num) s)) e41273.
 have H41272 := branch choices phase te s (41272%num) (28567%num) (41274%num) (41273%num) (Some (Store.acc (41274%num) s)) e41273 (Store.acc (11499%num) s) E41272 H41274 H41273.
 pose e41271 := choose s (28545%num) e41272 e41268.
 have H41271 := branch choices phase te s (41271%num) (28545%num) (41272%num) (41268%num) e41272 e41268 (Store.acc (11499%num) s) E41271 H41272 H41268.
 pose e41270 := choose s (28538%num) e41271 e41268.
 have H41270 := branch choices phase te s (41270%num) (28538%num) (41271%num) (41268%num) e41271 e41268 (Store.acc (11499%num) s) E41270 H41271 H41268.
 pose e41269 := choose s (28500%num) e41270 e41268.
 have H41269 := branch choices phase te s (41269%num) (28500%num) (41270%num) (41268%num) e41270 e41268 (Store.acc (11499%num) s) E41269 H41270 H41268.
 pose e41260 := choose s (28418%num) e41269 e41268.
 have H41260 := branch choices phase te s (41260%num) (28418%num) (41269%num) (41268%num) e41269 e41268 (Store.acc (11499%num) s) E41260 H41269 H41268.
 pose e41265 := choose s (27126%num) (Some (Store.acc (41267%num) s)) e41260.
 have H41265 := branch choices phase te s (41265%num) (27126%num) (41267%num) (41260%num) (Some (Store.acc (41267%num) s)) e41260 (Store.acc (11499%num) s) E41265 H41267 H41260.
 pose e41264 := choose s (26397%num) (Some (Store.acc (41266%num) s)) e41265.
 have H41264 := branch choices phase te s (41264%num) (26397%num) (41266%num) (41265%num) (Some (Store.acc (41266%num) s)) e41265 (Store.acc (11499%num) s) E41264 H41266 H41265.
 pose e41263 := choose s (26375%num) e41264 e41260.
 have H41263 := branch choices phase te s (41263%num) (26375%num) (41264%num) (41260%num) e41264 e41260 (Store.acc (11499%num) s) E41263 H41264 H41260.
 pose e41262 := choose s (26368%num) e41263 e41260.
 have H41262 := branch choices phase te s (41262%num) (26368%num) (41263%num) (41260%num) e41263 e41260 (Store.acc (11499%num) s) E41262 H41263 H41260.
 pose e41261 := choose s (26329%num) e41262 e41260.
 have H41261 := branch choices phase te s (41261%num) (26329%num) (41262%num) (41260%num) e41262 e41260 (Store.acc (11499%num) s) E41261 H41262 H41260.
 pose e41253 := choose s (26247%num) e41261 e41260.
 have H41253 := branch choices phase te s (41253%num) (26247%num) (41261%num) (41260%num) e41261 e41260 (Store.acc (11499%num) s) E41253 H41261 H41260.
 pose e41257 := choose s (24921%num) (Some (Store.acc (41259%num) s)) e41253.
 have H41257 := branch choices phase te s (41257%num) (24921%num) (41259%num) (41253%num) (Some (Store.acc (41259%num) s)) e41253 (Store.acc (11499%num) s) E41257 H41259 H41253.
 pose e41256 := choose s (24192%num) (Some (Store.acc (41258%num) s)) e41257.
 have H41256 := branch choices phase te s (41256%num) (24192%num) (41258%num) (41257%num) (Some (Store.acc (41258%num) s)) e41257 (Store.acc (11499%num) s) E41256 H41258 H41257.
 pose e41255 := choose s (24168%num) e41256 e41253.
 have H41255 := branch choices phase te s (41255%num) (24168%num) (41256%num) (41253%num) e41256 e41253 (Store.acc (11499%num) s) E41255 H41256 H41253.
 pose e41254 := choose s (24129%num) e41255 e41253.
 have H41254 := branch choices phase te s (41254%num) (24129%num) (41255%num) (41253%num) e41255 e41253 (Store.acc (11499%num) s) E41254 H41255 H41253.
 pose e41245 := choose s (24051%num) e41254 e41253.
 have H41245 := branch choices phase te s (41245%num) (24051%num) (41254%num) (41253%num) e41254 e41253 (Store.acc (11499%num) s) E41245 H41254 H41253.
 pose e41250 := choose s (22759%num) (Some (Store.acc (41252%num) s)) e41245.
 have H41250 := branch choices phase te s (41250%num) (22759%num) (41252%num) (41245%num) (Some (Store.acc (41252%num) s)) e41245 (Store.acc (11499%num) s) E41250 H41252 H41245.
 pose e41249 := choose s (22030%num) (Some (Store.acc (41251%num) s)) e41250.
 have H41249 := branch choices phase te s (41249%num) (22030%num) (41251%num) (41250%num) (Some (Store.acc (41251%num) s)) e41250 (Store.acc (11499%num) s) E41249 H41251 H41250.
 pose e41248 := choose s (22008%num) e41249 e41245.
 have H41248 := branch choices phase te s (41248%num) (22008%num) (41249%num) (41245%num) e41249 e41245 (Store.acc (11499%num) s) E41248 H41249 H41245.
 pose e41247 := choose s (22003%num) e41248 e41245.
 have H41247 := branch choices phase te s (41247%num) (22003%num) (41248%num) (41245%num) e41248 e41245 (Store.acc (11499%num) s) E41247 H41248 H41245.
 pose e41246 := choose s (21965%num) e41247 e41245.
 have H41246 := branch choices phase te s (41246%num) (21965%num) (41247%num) (41245%num) e41247 e41245 (Store.acc (11499%num) s) E41246 H41247 H41245.
 pose e41237 := choose s (21887%num) e41246 e41245.
 have H41237 := branch choices phase te s (41237%num) (21887%num) (41246%num) (41245%num) e41246 e41245 (Store.acc (11499%num) s) E41237 H41246 H41245.
 pose e41242 := choose s (20427%num) (Some (Store.acc (41244%num) s)) e41237.
 have H41242 := branch choices phase te s (41242%num) (20427%num) (41244%num) (41237%num) (Some (Store.acc (41244%num) s)) e41237 (Store.acc (11499%num) s) E41242 H41244 H41237.
 pose e41241 := choose s (19698%num) (Some (Store.acc (41243%num) s)) e41242.
 have H41241 := branch choices phase te s (41241%num) (19698%num) (41243%num) (41242%num) (Some (Store.acc (41243%num) s)) e41242 (Store.acc (11499%num) s) E41241 H41243 H41242.
 pose e41240 := choose s (19676%num) e41241 e41237.
 have H41240 := branch choices phase te s (41240%num) (19676%num) (41241%num) (41237%num) e41241 e41237 (Store.acc (11499%num) s) E41240 H41241 H41237.
 pose e41239 := choose s (19670%num) e41240 e41237.
 have H41239 := branch choices phase te s (41239%num) (19670%num) (41240%num) (41237%num) e41240 e41237 (Store.acc (11499%num) s) E41239 H41240 H41237.
 pose e41238 := choose s (19631%num) e41239 e41237.
 have H41238 := branch choices phase te s (41238%num) (19631%num) (41239%num) (41237%num) e41239 e41237 (Store.acc (11499%num) s) E41238 H41239 H41237.
 pose e41236 := choose s (19553%num) e41238 e41237.
 have H41236 := branch choices phase te s (41236%num) (19553%num) (41238%num) (41237%num) e41238 e41237 (Store.acc (11499%num) s) E41236 H41238 H41237.
 pose e41235 := choose s (11610%num) e41236 None.
 have H41235 := branch choices phase te s (41235%num) (11610%num) (41236%num) (21032%num) e41236 None (Store.acc (11499%num) s) E41235 H41236 H21032.
 change (wire te s (41235%num) (resolve (sip_write s) (Store.acc (11499%num) s))) in H41235.
 have H13753 := alias choices phase te s (13753%num) (41235%num) _ E13753 H41235.
 have H12570 := connect choices phase te s (12570%num) (13753%num) _ E12570 T12570 H13753.
 have H10493 := connect choices phase te s (10493%num) (12570%num) _ E10493 T10493 H12570.
 have H13464 : wire te s (13464%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13464%num) _ E13464 Logic.eq_refl.
 have H13463 := alias choices phase te s (13463%num) (13464%num) _ E13463 H13464.
 have H12049 := alias choices phase te s (12049%num) (13463%num) _ E12049 H13463.
 have H10377 := connect choices phase te s (10377%num) (9887%num) _ E10377 T10377 H9887.
 have H12048 := select choices phase te s (12048%num) (10430%num) (10377%num) (12570%num) _ _ E12048 H10377 H12570.
 have H78904 := leaf choices phase te s (78916%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78919%num)) (@Eref VarOrder.T (78918%num))) E78904 T78904.
 have H78912 := leaf choices phase te s (78924%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78927%num)) (@Eref VarOrder.T (78926%num))) E78912 T78912.
 have H78903 := select choices phase te s (78915%num) (78925%num) (78924%num) (76587%num) _ _ E78903 H78912 H76575.
 have H76673 := select choices phase te s (76685%num) (78917%num) (78916%num) (78915%num) _ _ E76673 H78904 H78903.
 have [CT79568 CV79568] := CSRZero.CSRZero.node choices phase [::] te s (79580%num) _ E79568 Logic.eq_refl.
 change (TE.vtyp (79580%num) te = Fuint 1) in CT79568.
 change ((Store.acc (79580%num) s) = [::false]) in CV79568.
 have [CT79567 CV79567] := CSRZero.CSRZero.node choices phase [::] te s (79579%num) _ E79567 Logic.eq_refl.
 change (TE.vtyp (79579%num) te = Fuint 1) in CT79567.
 change ((Store.acc (79579%num) s) = [::false]) in CV79567.
 have [CT79566 CV79566] := CSRZero.CSRZero.node choices phase [::] te s (79578%num) _ E79566 Logic.eq_refl.
 rewrite value_binary in CV79566. cbn [LoFirrtl.type_of_fexpr] in CT79566,CV79566.
 rewrite CT79568 CT79567 in CT79566,CV79566.
 rewrite !value_ref CV79568 CV79567 in CV79566.
 change (TE.vtyp (79578%num) te = Fuint 2) in CT79566.
 change ((Store.acc (79578%num) s) = [::false;false]) in CV79566.
 have [CT79565 CV79565] := CSRZero.CSRZero.node choices phase [::] te s (79577%num) _ E79565 Logic.eq_refl.
 change (TE.vtyp (79577%num) te = Fuint 1) in CT79565.
 change ((Store.acc (79577%num) s) = [::false]) in CV79565.
 have [CT79564 CV79564] := CSRZero.CSRZero.node choices phase [::] te s (79576%num) _ E79564 Logic.eq_refl.
 rewrite value_binary in CV79564. cbn [LoFirrtl.type_of_fexpr] in CT79564,CV79564.
 rewrite CT79566 CT79565 in CT79564,CV79564.
 rewrite !value_ref CV79566 CV79565 in CV79564.
 change (TE.vtyp (79576%num) te = Fuint 3) in CT79564.
 change ((Store.acc (79576%num) s) = [::false;false;false]) in CV79564.
 have [CT79572 CV79572] := CSRZero.CSRZero.node choices phase [::] te s (79584%num) _ E79572 Logic.eq_refl.
 change (TE.vtyp (79584%num) te = Fuint 1) in CT79572.
 change ((Store.acc (79584%num) s) = [::false]) in CV79572.
 have [CT79571 CV79571] := CSRZero.CSRZero.node choices phase [::] te s (79583%num) _ E79571 Logic.eq_refl.
 change (TE.vtyp (79583%num) te = Fuint 1) in CT79571.
 change ((Store.acc (79583%num) s) = [::false]) in CV79571.
 have [CT79570 CV79570] := CSRZero.CSRZero.node choices phase [::] te s (79582%num) _ E79570 Logic.eq_refl.
 rewrite value_binary in CV79570. cbn [LoFirrtl.type_of_fexpr] in CT79570,CV79570.
 rewrite CT79572 CT79571 in CT79570,CV79570.
 rewrite !value_ref CV79572 CV79571 in CV79570.
 change (TE.vtyp (79582%num) te = Fuint 2) in CT79570.
 change ((Store.acc (79582%num) s) = [::false;false]) in CV79570.
 have [CT79569 CV79569] := CSRZero.CSRZero.node choices phase [::] te s (79581%num) _ E79569 Logic.eq_refl.
 change (TE.vtyp (79581%num) te = Fuint 1) in CT79569.
 change ((Store.acc (79581%num) s) = [::false]) in CV79569.
 have [CT79563 CV79563] := CSRZero.CSRZero.node choices phase [::] te s (79575%num) _ E79563 Logic.eq_refl.
 rewrite value_binary in CV79563. cbn [LoFirrtl.type_of_fexpr] in CT79563,CV79563.
 rewrite CT79570 CT79569 in CT79563,CV79563.
 rewrite !value_ref CV79570 CV79569 in CV79563.
 change (TE.vtyp (79575%num) te = Fuint 3) in CT79563.
 change ((Store.acc (79575%num) s) = [::false;false;false]) in CV79563.
 have [CT79562 CV79562] := CSRZero.CSRZero.node choices phase [::] te s (79574%num) _ E79562 Logic.eq_refl.
 rewrite value_binary in CV79562. cbn [LoFirrtl.type_of_fexpr] in CT79562,CV79562.
 rewrite CT79564 CT79563 in CT79562,CV79562.
 rewrite !value_ref CV79564 CV79563 in CV79562.
 change (TE.vtyp (79574%num) te = Fuint 6) in CT79562.
 change ((Store.acc (79574%num) s) = [::false;false;false;false;false;false]) in CV79562.
 have [CT79578 CV79578] := CSRZero.CSRZero.node choices phase [::] te s (79590%num) _ E79578 Logic.eq_refl.
 change (TE.vtyp (79590%num) te = Fuint 1) in CT79578.
 change ((Store.acc (79590%num) s) = [::false]) in CV79578.
 have [CT79577 CV79577] := CSRZero.CSRZero.node choices phase [::] te s (79589%num) _ E79577 Logic.eq_refl.
 change (TE.vtyp (79589%num) te = Fuint 1) in CT79577.
 change ((Store.acc (79589%num) s) = [::false]) in CV79577.
 have [CT79576 CV79576] := CSRZero.CSRZero.node choices phase [::] te s (79588%num) _ E79576 Logic.eq_refl.
 rewrite value_binary in CV79576. cbn [LoFirrtl.type_of_fexpr] in CT79576,CV79576.
 rewrite CT79578 CT79577 in CT79576,CV79576.
 rewrite !value_ref CV79578 CV79577 in CV79576.
 change (TE.vtyp (79588%num) te = Fuint 2) in CT79576.
 change ((Store.acc (79588%num) s) = [::false;false]) in CV79576.
 have [CT79575 CV79575] := CSRZero.CSRZero.node choices phase [::] te s (79587%num) _ E79575 Logic.eq_refl.
 change (TE.vtyp (79587%num) te = Fuint 1) in CT79575.
 change ((Store.acc (79587%num) s) = [::false]) in CV79575.
 have [CT79574 CV79574] := CSRZero.CSRZero.node choices phase [::] te s (79586%num) _ E79574 Logic.eq_refl.
 rewrite value_binary in CV79574. cbn [LoFirrtl.type_of_fexpr] in CT79574,CV79574.
 rewrite CT79576 CT79575 in CT79574,CV79574.
 rewrite !value_ref CV79576 CV79575 in CV79574.
 change (TE.vtyp (79586%num) te = Fuint 3) in CT79574.
 change ((Store.acc (79586%num) s) = [::false;false;false]) in CV79574.
 have [CT79582 CV79582] := CSRZero.CSRZero.node choices phase [::] te s (79594%num) _ E79582 Logic.eq_refl.
 change (TE.vtyp (79594%num) te = Fuint 1) in CT79582.
 change ((Store.acc (79594%num) s) = [::false]) in CV79582.
 have [CT79581 CV79581] := CSRZero.CSRZero.node choices phase [::] te s (79593%num) _ E79581 Logic.eq_refl.
 change (TE.vtyp (79593%num) te = Fuint 1) in CT79581.
 change ((Store.acc (79593%num) s) = [::false]) in CV79581.
 have [CT79580 CV79580] := CSRZero.CSRZero.node choices phase [::] te s (79592%num) _ E79580 Logic.eq_refl.
 rewrite value_binary in CV79580. cbn [LoFirrtl.type_of_fexpr] in CT79580,CV79580.
 rewrite CT79582 CT79581 in CT79580,CV79580.
 rewrite !value_ref CV79582 CV79581 in CV79580.
 change (TE.vtyp (79592%num) te = Fuint 2) in CT79580.
 change ((Store.acc (79592%num) s) = [::false;false]) in CV79580.
 have [CT79579 CV79579] := CSRZero.CSRZero.node choices phase [::] te s (79591%num) _ E79579 Logic.eq_refl.
 change (TE.vtyp (79591%num) te = Fuint 1) in CT79579.
 change ((Store.acc (79591%num) s) = [::false]) in CV79579.
 have [CT79573 CV79573] := CSRZero.CSRZero.node choices phase [::] te s (79585%num) _ E79573 Logic.eq_refl.
 rewrite value_binary in CV79573. cbn [LoFirrtl.type_of_fexpr] in CT79573,CV79573.
 rewrite CT79580 CT79579 in CT79573,CV79573.
 rewrite !value_ref CV79580 CV79579 in CV79573.
 change (TE.vtyp (79585%num) te = Fuint 3) in CT79573.
 change ((Store.acc (79585%num) s) = [::false;false;false]) in CV79573.
 have [CT79561 CV79561] := CSRZero.CSRZero.node choices phase [::] te s (79573%num) _ E79561 Logic.eq_refl.
 rewrite value_binary in CV79561. cbn [LoFirrtl.type_of_fexpr] in CT79561,CV79561.
 rewrite CT79574 CT79573 in CT79561,CV79561.
 rewrite !value_ref CV79574 CV79573 in CV79561.
 change (TE.vtyp (79573%num) te = Fuint 6) in CT79561.
 change ((Store.acc (79573%num) s) = [::false;false;false;false;false;false]) in CV79561.
 have [CT76674 CV76674] := CSRZero.CSRZero.node choices phase [::] te s (76686%num) _ E76674 Logic.eq_refl.
 rewrite value_binary in CV76674. cbn [LoFirrtl.type_of_fexpr] in CT76674,CV76674.
 rewrite CT79562 CT79561 in CT76674,CV76674.
 rewrite !value_ref CV79562 CV79561 in CV76674.
 change (TE.vtyp (76686%num) te = Fuint 12) in CT76674.
 change ((Store.acc (76686%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false]) in CV76674.
 split.
 - move=> C. have Hd : wire te s (10493%num) (Store.acc (76588%num) s).
   { destruct H10493 as [Tb Val]. split; first exact Tb. by rewrite -D Val (Diff C). }
   split; last exact (compare choices phase te s (10006%num) (9887%num) (10493%num) _ _ E10006 H9887 Hd Logic.eq_refl).
   exact (compare choices phase te s (9978%num) (9887%num) (10493%num) _ _ E9978 H9887 Hd Logic.eq_refl).
 split; first exact H12049. split.
 - destruct H12048 as [Ty Value]. split; first exact Ty.
   rewrite Value. unfold choose. case C: (active s (10430%num)); last reflexivity.
   by rewrite -D (Diff (Sync C)).
 split; last exact (conj CT76674 CV76674).
 - unfold sip_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76673.
Qed.
Print Assumptions sip_paths.
End CSRPortIRQPorts.
