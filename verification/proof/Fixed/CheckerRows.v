From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.

Module CheckerRows.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Export SharedCircuitAliases.ExportExpression.
Module P := LoFormalVerification.LoFormalVerification.
Module L := LoFirrtl.

(* Sinks and operands are checked against the actual statements below.
   The masked store and two exception tests are not wire-to-wire equalities. *)
Record row := Row {
 number : nat;
 enable : fexpr VarOrder.T;
 position : nat;
 sink : VarOrder.T;
 lhs : VarOrder.T;
 rhs : VarOrder.T;
 width : nat
}.

Definition event_exceptionInst := Row 6 lo_assert_6_enable 92068 9946%num 9665%num 10448%num 64.
Definition event_exceptionPC := Row 7 lo_assert_7_enable 92064 9949%num 9666%num 10451%num 64.
Definition event_cause := Row 8 lo_assert_8_enable 92060 9951%num 9667%num 10454%num 64.
Definition event_intrNO := Row 9 lo_assert_9_enable 92056 9953%num 9668%num 10457%num 64.
Definition event_valid := Row 10 lo_assert_10_enable 92052 9955%num 9669%num 10460%num 1.
Definition CSR_pmpaddr3 := Row 11 lo_assert_11_enable 92047 9957%num 9862%num 10463%num 64.
Definition CSR_pmpaddr2 := Row 12 lo_assert_12_enable 92043 9960%num 9863%num 10466%num 64.
Definition CSR_pmpaddr1 := Row 13 lo_assert_13_enable 92039 9962%num 9864%num 10469%num 64.
Definition CSR_pmpaddr0 := Row 14 lo_assert_14_enable 92035 9964%num 9865%num 10472%num 64.
Definition CSR_pmpcfg3 := Row 15 lo_assert_15_enable 92031 9966%num 9878%num 10475%num 64.
Definition CSR_pmpcfg2 := Row 16 lo_assert_16_enable 92027 9968%num 9879%num 10478%num 64.
Definition CSR_pmpcfg1 := Row 17 lo_assert_17_enable 92023 9970%num 9880%num 10481%num 64.
Definition CSR_pmpcfg0 := Row 18 lo_assert_18_enable 92019 9972%num 9881%num 10484%num 64.
Definition CSR_satp := Row 19 lo_assert_19_enable 92015 9974%num 9672%num 10487%num 64.
Definition CSR_sscratch := Row 20 lo_assert_20_enable 92011 9976%num 9676%num 10490%num 64.
Definition CSR_sip := Row 21 lo_assert_21_enable 92007 9978%num 9887%num 10493%num 64.
Definition CSR_sie := Row 22 lo_assert_22_enable 92003 9980%num 9895%num 10496%num 64.
Definition CSR_sstatus := Row 23 lo_assert_23_enable 91999 9982%num 9899%num 10499%num 64.
Definition CSR_stval := Row 24 lo_assert_24_enable 91995 9984%num 9673%num 10502%num 64.
Definition CSR_sepc := Row 25 lo_assert_25_enable 91991 9986%num 9675%num 10505%num 64.
Definition CSR_stvec := Row 26 lo_assert_26_enable 91987 9988%num 9680%num 10508%num 64.
Definition CSR_scause := Row 27 lo_assert_27_enable 91983 9990%num 9674%num 10511%num 64.
Definition CSR_scounteren := Row 28 lo_assert_28_enable 91979 9992%num 9679%num 10514%num 64.
Definition CSR_mideleg := Row 29 lo_assert_29_enable 91975 9994%num 9896%num 10517%num 64.
Definition CSR_medeleg := Row 30 lo_assert_30_enable 91971 9996%num 9897%num 10520%num 64.
Definition CSR_mtval := Row 31 lo_assert_31_enable 91967 9998%num 9886%num 10523%num 64.
Definition CSR_mcause := Row 32 lo_assert_32_enable 91963 10000%num 9888%num 10526%num 64.
Definition CSR_mepc := Row 33 lo_assert_33_enable 91959 10002%num 9889%num 10529%num 64.
Definition CSR_mie := Row 34 lo_assert_34_enable 91955 10004%num 9895%num 10496%num 64.
Definition CSR_mip := Row 35 lo_assert_35_enable 91951 10006%num 9887%num 10493%num 64.
Definition CSR_mcounteren := Row 36 lo_assert_36_enable 91947 10008%num 9893%num 10536%num 64.
Definition CSR_mtvec := Row 37 lo_assert_37_enable 91943 10010%num 9894%num 10539%num 64.
Definition CSR_mscratch := Row 38 lo_assert_38_enable 91939 10012%num 9890%num 10542%num 64.
Definition CSR_mstatus := Row 39 lo_assert_39_enable 91935 10014%num 9899%num 10499%num 64.
Definition CSR_mhartid := Row 40 lo_assert_40_enable 91931 10016%num 9901%num 10547%num 64.
Definition CSR_mimpid := Row 41 lo_assert_41_enable 91927 10018%num 9902%num 10550%num 64.
Definition CSR_marchid := Row 42 lo_assert_42_enable 91923 10020%num 9903%num 10553%num 64.
Definition CSR_mvendorid := Row 43 lo_assert_43_enable 91919 10022%num 9904%num 10556%num 32.
Definition CSR_misa := Row 44 lo_assert_44_enable 91915 10024%num 9898%num 10559%num 64.
Definition RF_next_31 := Row 45 lo_assert_45_enable 91911 10026%num 9906%num 10562%num 64.
Definition RF_next_30 := Row 46 lo_assert_46_enable 91907 10028%num 9907%num 10565%num 64.
Definition RF_next_29 := Row 47 lo_assert_47_enable 91903 10030%num 9908%num 10568%num 64.
Definition RF_next_28 := Row 48 lo_assert_48_enable 91899 10032%num 9909%num 10571%num 64.
Definition RF_next_27 := Row 49 lo_assert_49_enable 91895 10034%num 9910%num 10574%num 64.
Definition RF_next_26 := Row 50 lo_assert_50_enable 91891 10036%num 9911%num 10577%num 64.
Definition RF_next_25 := Row 51 lo_assert_51_enable 91887 10038%num 9912%num 10580%num 64.
Definition RF_next_24 := Row 52 lo_assert_52_enable 91883 10040%num 9913%num 10583%num 64.
Definition RF_next_23 := Row 53 lo_assert_53_enable 91879 10042%num 9914%num 10586%num 64.
Definition RF_next_22 := Row 54 lo_assert_54_enable 91875 10044%num 9915%num 10589%num 64.
Definition RF_next_21 := Row 55 lo_assert_55_enable 91871 10046%num 9916%num 10592%num 64.
Definition RF_next_20 := Row 56 lo_assert_56_enable 91867 10048%num 9917%num 10595%num 64.
Definition RF_next_19 := Row 57 lo_assert_57_enable 91863 10050%num 9918%num 10598%num 64.
Definition RF_next_18 := Row 58 lo_assert_58_enable 91859 10052%num 9919%num 10601%num 64.
Definition RF_next_17 := Row 59 lo_assert_59_enable 91855 10054%num 9920%num 10604%num 64.
Definition RF_next_16 := Row 60 lo_assert_60_enable 91851 10056%num 9921%num 10607%num 64.
Definition RF_next_15 := Row 61 lo_assert_61_enable 91847 10058%num 9922%num 10610%num 64.
Definition RF_next_14 := Row 62 lo_assert_62_enable 91843 10060%num 9923%num 10613%num 64.
Definition RF_next_13 := Row 63 lo_assert_63_enable 91839 10062%num 9924%num 10616%num 64.
Definition RF_next_12 := Row 64 lo_assert_64_enable 91835 10064%num 9925%num 10619%num 64.
Definition RF_next_11 := Row 65 lo_assert_65_enable 91831 10066%num 9926%num 10622%num 64.
Definition RF_next_10 := Row 66 lo_assert_66_enable 91827 10068%num 9927%num 10625%num 64.
Definition RF_next_9 := Row 67 lo_assert_67_enable 91823 10070%num 9928%num 10628%num 64.
Definition RF_next_8 := Row 68 lo_assert_68_enable 91819 10072%num 9929%num 10631%num 64.
Definition RF_next_7 := Row 69 lo_assert_69_enable 91815 10074%num 9930%num 10634%num 64.
Definition RF_next_6 := Row 70 lo_assert_70_enable 91811 10076%num 9931%num 10637%num 64.
Definition RF_next_5 := Row 71 lo_assert_71_enable 91807 10078%num 9932%num 10640%num 64.
Definition RF_next_4 := Row 72 lo_assert_72_enable 91803 10080%num 9933%num 10643%num 64.
Definition RF_next_3 := Row 73 lo_assert_73_enable 91799 10082%num 9934%num 10646%num 64.
Definition RF_next_2 := Row 74 lo_assert_74_enable 91795 10084%num 9935%num 10649%num 64.
Definition RF_next_1 := Row 75 lo_assert_75_enable 91791 10086%num 9936%num 10652%num 64.
Definition RF_next_0 := Row 76 lo_assert_76_enable 91787 10088%num 9937%num 10655%num 64.
Definition PC_now := Row 77 lo_assert_77_enable 91783 10090%num 9940%num 10658%num 64.
Definition TLB_Anotherread_2_addr := Row 78 lo_assert_78_enable 91779 10092%num 10662%num 10661%num 64.
Definition TLB_Anotherread_1_addr := Row 79 lo_assert_79_enable 91772 10095%num 10668%num 10667%num 64.
Definition TLB_Anotherread_0_addr := Row 80 lo_assert_80_enable 91765 10098%num 10673%num 10672%num 64.
Definition store_width := Row 82 lo_assert_82_enable 91744 10104%num 10692%num 10684%num 7.
Definition store_addr := Row 83 lo_assert_83_enable 91740 10106%num 10696%num 10695%num 64.
Definition load_width := Row 85 lo_assert_85_enable 91731 10110%num 10702%num 10701%num 7.
Definition load_addr := Row 86 lo_assert_86_enable 91727 10113%num 10706%num 10705%num 64.
Definition rows := [::
 event_exceptionInst; event_exceptionPC; event_cause; event_intrNO;
 event_valid; CSR_pmpaddr3; CSR_pmpaddr2; CSR_pmpaddr1;
 CSR_pmpaddr0; CSR_pmpcfg3; CSR_pmpcfg2; CSR_pmpcfg1;
 CSR_pmpcfg0; CSR_satp; CSR_sscratch; CSR_sip;
 CSR_sie; CSR_sstatus; CSR_stval; CSR_sepc;
 CSR_stvec; CSR_scause; CSR_scounteren; CSR_mideleg;
 CSR_medeleg; CSR_mtval; CSR_mcause; CSR_mepc;
 CSR_mie; CSR_mip; CSR_mcounteren; CSR_mtvec;
 CSR_mscratch; CSR_mstatus; CSR_mhartid; CSR_mimpid;
 CSR_marchid; CSR_mvendorid; CSR_misa; RF_next_31;
 RF_next_30; RF_next_29; RF_next_28; RF_next_27;
 RF_next_26; RF_next_25; RF_next_24; RF_next_23;
 RF_next_22; RF_next_21; RF_next_20; RF_next_19;
 RF_next_18; RF_next_17; RF_next_16; RF_next_15;
 RF_next_14; RF_next_13; RF_next_12; RF_next_11;
 RF_next_10; RF_next_9; RF_next_8; RF_next_7;
 RF_next_6; RF_next_5; RF_next_4; RF_next_3;
 RF_next_2; RF_next_1; RF_next_0; PC_now;
 TLB_Anotherread_2_addr; TLB_Anotherread_1_addr; TLB_Anotherread_0_addr; store_width;
 store_addr; load_width; load_addr].

Definition body r :=
 @Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (lhs r)) (@Eref VarOrder.T (rhs r)).
Definition driver r := @Snode VarOrder.T (sink r) (body r).
Definition property r choices phase states :=
 P.all_instances generated_lo_circuit (0%num) (number r) choices phase
   (enable r) (@Eref VarOrder.T (sink r)) states.
Definition enabled r choices phase state :=
 P.expr_true choices phase [::] (F.PropertyEnable (number r)) lo_module_0_ports
   lo_module_0_stmts (enable r) state.

Definition check_wire table te v w :=
 (S.lookup v table == None) && (TE.vtyp v te == Fuint w).
Definition check table te r :=
 (S.lookup (sink r) table == Some true) &&
 (check_wire table te (lhs r) (width r) && check_wire table te (rhs r) (width r)).

(* Keep both environments shared during the VM traversal. *)
Lemma checked : all (check S.table S.base) rows = true.
Proof. vm_compute. reflexivity. Qed.
Lemma locations :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) (map position rows) = map driver rows.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i => i < size lo_module_0_stmts) (map position rows).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts S.table C.pending TE.vtyp C.type_env LoVerification.LoVerification.complete_types.
Lemma present r : List.In r rows -> List.In (driver r) lo_module_0_stmts.
Proof.
 move=> Member. apply (selected_nth_member (@Sskip VarOrder.T) _ (map position rows)).
 - move=> i InList. exact (N.all_list_member _ _ _ _ bounds InList).
 - rewrite locations. apply List.in_map. exact Member.
Qed.

Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma wire v w : check_wire S.table S.base v w -> TE.vtyp v te = Fuint w.
Proof.
 move/andP=> [/eqP Outside /eqP Initial].
 rewrite (S.frame snap v Outside). exact Initial.
Qed.

Lemma compare r :
 List.In r rows -> Store.acc (lhs r) s = Store.acc (rhs r) s ->
 Store.acc (sink r) s = [::true].
Proof.
 move=> Member Equal.
 have /andP [_ /andP [Left Right]] := N.all_list_member _ _ _ _ checked Member.
 have [_ [word [Value Fit]]] := S.nodes snap (sink r) (body r) (present r Member).
 rewrite (F.invalid_free_value (body r) choices phase [::] _ s te Logic.eq_refl) in Value.
 rewrite -(Some_inj Value) in Fit.
 unfold body in Fit. rewrite value_binary in Fit.
 cbn [L.type_of_fexpr] in Fit.
 rewrite (wire _ _ Left) (wire _ _ Right) in Fit.
 change (C.value (@Eref VarOrder.T (lhs r)) s te) with (Store.acc (lhs r) s) in Fit.
 change (C.value (@Eref VarOrder.T (rhs r)) s te) with (Store.acc (rhs r) s) in Fit.
 cbn [L.ebinop_op L.binop_bcmp] in Fit.
 rewrite Equal maxnn subnn !zext0 eqxx in Fit. exact Fit.
Qed.

(* Reduction lemma only. The architectural proof must still derive both
   values from their drivers under the actual, unmodified enable. *)
Theorem from_operands r : List.In r rows ->
 (enabled r choices phase state -> Store.acc (lhs r) s = Store.acc (rhs r) s) ->
 property r choices phase states.
Proof.
 move=> Member Equal. unfold property.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts (number r) choices phase (enable r)
   (@Eref VarOrder.T (sink r)) states nutcore_top_lookup nutcore_instance_free)).
 rewrite (S.root snap). move=> On. split.
 - have /andP [/eqP Bit _] := N.all_list_member _ _ _ _ checked Member.
   have Ty := S.predicate_type (sink r) Bit. unfold S.canonical, S.base in Ty. exact Ty.
 - change (Some (Store.acc (sink r) s) = Some [::true]).
   by rewrite (compare r Member (Equal On)).
Qed.
End Runtime.
Print Assumptions from_operands.
End CheckerRows.
