From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData.
From NutFixed Require Import CSRPortDecode.
From NutFixed Require Import FixedCSRCommon FixedCSRSelect CSRPortIFURefDenial.
Module CSRPortIFURefSignal.
Import CSRPortDecode.CSRPortDecode.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData.
Definition loc:=[::37107;37108;37109;37110;37111;37112;37113;37114;37115;37116;37117;37118;37119;37120;37121;37122;37123;37124;37125;37126;37127;37128;37129;37130;37131;37132;37133;37134;37135;37136;37137;37138;37139;37140;37141;37142].
Definition ops:=[::lo_module_0_stmt_37107;lo_module_0_stmt_37108;lo_module_0_stmt_37109;lo_module_0_stmt_37110;lo_module_0_stmt_37111;lo_module_0_stmt_37112;lo_module_0_stmt_37113;lo_module_0_stmt_37114;lo_module_0_stmt_37115;lo_module_0_stmt_37116;lo_module_0_stmt_37117;lo_module_0_stmt_37118;lo_module_0_stmt_37119;lo_module_0_stmt_37120;lo_module_0_stmt_37121;lo_module_0_stmt_37122;lo_module_0_stmt_37123;lo_module_0_stmt_37124;lo_module_0_stmt_37125;lo_module_0_stmt_37126;lo_module_0_stmt_37127;lo_module_0_stmt_37128;lo_module_0_stmt_37129;lo_module_0_stmt_37130;lo_module_0_stmt_37131;lo_module_0_stmt_37132;lo_module_0_stmt_37133;lo_module_0_stmt_37134;lo_module_0_stmt_37135;lo_module_0_stmt_37136;lo_module_0_stmt_37137;lo_module_0_stmt_37138;lo_module_0_stmt_37139;lo_module_0_stmt_37140;lo_module_0_stmt_37141;lo_module_0_stmt_37142].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem asserted f:active s 11610%num=true ->
 active s (FixedCSRSelect.FixedCSRSelect.op f)=true ->
 Store.acc (CSRPortIFURefDenial.CSRPortIFURefDenial.error f) s=[::true] ->
 Store.acc 65837%num s=[::true].
Proof.
 move=> Live Fire Invalid. unfold active in Live,Fire.
 have [T65839 V65839]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37107 ltac:(do 0 right;by left))) Logic.eq_refl.
 change (TE.vtyp 65839%num te=Fuint 1) in T65839.
 have [T65872 V65872]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37108 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65872. cbn [L.type_of_fexpr] in T65872,V65872.
 rewrite T65839 in T65872 V65872.
 change (TE.vtyp 65872%num te=Fuint 1) in T65872.
 have [T65870 V65870]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37109 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65870. cbn [L.type_of_fexpr] in T65870,V65870.
 rewrite T65872 T65839 in T65870 V65870.
 change (TE.vtyp 65870%num te=Fuint 1) in T65870.
 have [T65871 V65871]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37110 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65871. cbn [L.type_of_fexpr] in T65871,V65871.
 rewrite T65870 in T65871 V65871.
 change (TE.vtyp 65871%num te=Fuint 1) in T65871.
 have [T65866 V65866]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37111 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65866. cbn [L.type_of_fexpr] in T65866,V65866.
 rewrite T65871 T65870 in T65866 V65866.
 change (TE.vtyp 65866%num te=Fuint 1) in T65866.
 have [T65868 V65868]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37112 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65868. cbn [L.type_of_fexpr] in T65868,V65868.
 rewrite T65866 in T65868 V65868.
 change (TE.vtyp 65868%num te=Fuint 1) in T65868.
 have [T65869 V65869]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37113 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65869. cbn [L.type_of_fexpr] in T65869,V65869.
 rewrite T65868 in T65869 V65869.
 change (TE.vtyp 65869%num te=Fuint 1) in T65869.
 have [T65867 V65867]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37114 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65867. cbn [L.type_of_fexpr] in T65867,V65867.
 rewrite T65869 T65868 in T65867 V65867.
 change (TE.vtyp 65867%num te=Fuint 1) in T65867.
 have [T65861 V65861]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37115 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65861. cbn [L.type_of_fexpr] in T65861,V65861.
 rewrite T65867 T65866 in T65861 V65861.
 change (TE.vtyp 65861%num te=Fuint 1) in T65861.
 have [T65863 V65863]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37116 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65863. cbn [L.type_of_fexpr] in T65863,V65863.
 rewrite T65861 in T65863 V65863.
 change (TE.vtyp 65863%num te=Fuint 1) in T65863.
 have [T65865 V65865]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37117 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65865. cbn [L.type_of_fexpr] in T65865,V65865.
 rewrite T65863 in T65865 V65865.
 change (TE.vtyp 65865%num te=Fuint 1) in T65865.
 have [T65864 V65864]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37118 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65864. cbn [L.type_of_fexpr] in T65864,V65864.
 rewrite T65865 T65863 in T65864 V65864.
 change (TE.vtyp 65864%num te=Fuint 1) in T65864.
 have [T65862 V65862]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37119 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65862. cbn [L.type_of_fexpr] in T65862,V65862.
 rewrite T65864 T65863 in T65862 V65862.
 change (TE.vtyp 65862%num te=Fuint 1) in T65862.
 have [T65856 V65856]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37120 ltac:(do 13 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65856. cbn [L.type_of_fexpr] in T65856,V65856.
 rewrite T65862 T65861 in T65856 V65856.
 change (TE.vtyp 65856%num te=Fuint 1) in T65856.
 have [T65858 V65858]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37121 ltac:(do 14 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65858. cbn [L.type_of_fexpr] in T65858,V65858.
 rewrite T65856 in T65858 V65858.
 change (TE.vtyp 65858%num te=Fuint 1) in T65858.
 have [T65860 V65860]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37122 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65860. cbn [L.type_of_fexpr] in T65860,V65860.
 rewrite T65858 in T65860 V65860.
 change (TE.vtyp 65860%num te=Fuint 1) in T65860.
 have [T65859 V65859]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37123 ltac:(do 16 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65859. cbn [L.type_of_fexpr] in T65859,V65859.
 rewrite T65860 T65858 in T65859 V65859.
 change (TE.vtyp 65859%num te=Fuint 1) in T65859.
 have [T65857 V65857]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37124 ltac:(do 17 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65857. cbn [L.type_of_fexpr] in T65857,V65857.
 rewrite T65859 T65858 in T65857 V65857.
 change (TE.vtyp 65857%num te=Fuint 1) in T65857.
 have [T65852 V65852]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37125 ltac:(do 18 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65852. cbn [L.type_of_fexpr] in T65852,V65852.
 rewrite T65857 T65856 in T65852 V65852.
 change (TE.vtyp 65852%num te=Fuint 1) in T65852.
 have [T65854 V65854]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37126 ltac:(do 19 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65854. cbn [L.type_of_fexpr] in T65854,V65854.
 rewrite T65852 in T65854 V65854.
 change (TE.vtyp 65854%num te=Fuint 1) in T65854.
 have [T65855 V65855]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37127 ltac:(do 20 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65855. cbn [L.type_of_fexpr] in T65855,V65855.
 rewrite T65854 in T65855 V65855.
 change (TE.vtyp 65855%num te=Fuint 1) in T65855.
 have [T65853 V65853]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37128 ltac:(do 21 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65853. cbn [L.type_of_fexpr] in T65853,V65853.
 rewrite T65855 T65854 in T65853 V65853.
 change (TE.vtyp 65853%num te=Fuint 1) in T65853.
 have [T65847 V65847]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37129 ltac:(do 22 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65847. cbn [L.type_of_fexpr] in T65847,V65847.
 rewrite T65853 T65852 in T65847 V65847.
 change (TE.vtyp 65847%num te=Fuint 1) in T65847.
 have [T65849 V65849]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37130 ltac:(do 23 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65849. cbn [L.type_of_fexpr] in T65849,V65849.
 rewrite T65847 in T65849 V65849.
 change (TE.vtyp 65849%num te=Fuint 1) in T65849.
 have [T65851 V65851]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37131 ltac:(do 24 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65851. cbn [L.type_of_fexpr] in T65851,V65851.
 rewrite T65849 in T65851 V65851.
 change (TE.vtyp 65851%num te=Fuint 1) in T65851.
 have [T65850 V65850]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37132 ltac:(do 25 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65850. cbn [L.type_of_fexpr] in T65850,V65850.
 rewrite T65851 T65849 in T65850 V65850.
 change (TE.vtyp 65850%num te=Fuint 1) in T65850.
 have [T65848 V65848]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37133 ltac:(do 26 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65848. cbn [L.type_of_fexpr] in T65848,V65848.
 rewrite T65850 T65849 in T65848 V65848.
 change (TE.vtyp 65848%num te=Fuint 1) in T65848.
 have [T65842 V65842]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37134 ltac:(do 27 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65842. cbn [L.type_of_fexpr] in T65842,V65842.
 rewrite T65848 T65847 in T65842 V65842.
 change (TE.vtyp 65842%num te=Fuint 1) in T65842.
 have [T65844 V65844]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37135 ltac:(do 28 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65844. cbn [L.type_of_fexpr] in T65844,V65844.
 rewrite T65842 in T65844 V65844.
 change (TE.vtyp 65844%num te=Fuint 1) in T65844.
 have [T65846 V65846]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37136 ltac:(do 29 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65846. cbn [L.type_of_fexpr] in T65846,V65846.
 rewrite T65844 in T65846 V65846.
 change (TE.vtyp 65846%num te=Fuint 1) in T65846.
 have [T65845 V65845]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37137 ltac:(do 30 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65845. cbn [L.type_of_fexpr] in T65845,V65845.
 rewrite T65846 T65844 in T65845 V65845.
 change (TE.vtyp 65845%num te=Fuint 1) in T65845.
 have [T65843 V65843]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37138 ltac:(do 31 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65843. cbn [L.type_of_fexpr] in T65843,V65843.
 rewrite T65845 T65844 in T65843 V65843.
 change (TE.vtyp 65843%num te=Fuint 1) in T65843.
 have [T65841 V65841]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37139 ltac:(do 32 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65841. cbn [L.type_of_fexpr] in T65841,V65841.
 rewrite T65843 T65842 in T65841 V65841.
 change (TE.vtyp 65841%num te=Fuint 1) in T65841.
 have [T65840 V65840]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37140 ltac:(do 33 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65840. cbn [L.type_of_fexpr] in T65840,V65840.
 rewrite T65841 in T65840 V65840.
 change (TE.vtyp 65840%num te=Fuint 1) in T65840.
 have B65861: Store.acc 65868%num s=[::true] -> Store.acc 65861%num s=
   C.fit (Fuint 1) (if ~~is_zero (Store.acc 30588%num s) then zext 0 [::true] else zext 0 (Store.acc 65866%num s)).
 { move=> P65868.
 have P65869:Store.acc 65869%num s=[::true].
 { rewrite V65869 P65868. by case:(is_zero (Store.acc 30706%num s)). }
 have P65867:Store.acc 65867%num s=[::true].
 { rewrite V65867 P65869 P65868. by case:(is_zero (Store.acc 30666%num s)). }
   rewrite V65861 P65867. reflexivity. }
 have B65856: Store.acc 65863%num s=[::true] -> Store.acc 65856%num s=
   C.fit (Fuint 1) (if ~~is_zero (Store.acc 28418%num s) then zext 0 [::true] else zext 0 (Store.acc 65861%num s)).
 { move=> P65863.
 have P65865:Store.acc 65865%num s=[::true].
 { rewrite V65865 P65863. by case:(is_zero (Store.acc 28545%num s)). }
 have P65864:Store.acc 65864%num s=[::true].
 { rewrite V65864 P65865 P65863. by case:(is_zero (Store.acc 28538%num s)). }
 have P65862:Store.acc 65862%num s=[::true].
 { rewrite V65862 P65864 P65863. by case:(is_zero (Store.acc 28500%num s)). }
   rewrite V65856 P65862. reflexivity. }
 have C65856: Store.acc 65861%num s=[::true] -> Store.acc 65856%num s=[::true].
 { move=> P65861.
 have P65863:Store.acc 65863%num s=[::true].
 { rewrite V65863 P65861. by case:(is_zero (Store.acc 50272%num s)). }
   rewrite (B65856 P65863) P65861. by case:(is_zero (Store.acc 28418%num s)). }
 have B65852: Store.acc 65858%num s=[::true] -> Store.acc 65852%num s=
   C.fit (Fuint 1) (if ~~is_zero (Store.acc 26247%num s) then zext 0 [::true] else zext 0 (Store.acc 65856%num s)).
 { move=> P65858.
 have P65860:Store.acc 65860%num s=[::true].
 { rewrite V65860 P65858. by case:(is_zero (Store.acc 26375%num s)). }
 have P65859:Store.acc 65859%num s=[::true].
 { rewrite V65859 P65860 P65858. by case:(is_zero (Store.acc 26368%num s)). }
 have P65857:Store.acc 65857%num s=[::true].
 { rewrite V65857 P65859 P65858. by case:(is_zero (Store.acc 26329%num s)). }
   rewrite V65852 P65857. reflexivity. }
 have C65852: Store.acc 65856%num s=[::true] -> Store.acc 65852%num s=[::true].
 { move=> P65856.
 have P65858:Store.acc 65858%num s=[::true].
 { rewrite V65858 P65856. by case:(is_zero (Store.acc 50266%num s)). }
   rewrite (B65852 P65858) P65856. by case:(is_zero (Store.acc 26247%num s)). }
 have B65847: Store.acc 65854%num s=[::true] -> Store.acc 65847%num s=
   C.fit (Fuint 1) (if ~~is_zero (Store.acc 24051%num s) then zext 0 [::true] else zext 0 (Store.acc 65852%num s)).
 { move=> P65854.
 have P65855:Store.acc 65855%num s=[::true].
 { rewrite V65855 P65854. by case:(is_zero (Store.acc 24168%num s)). }
 have P65853:Store.acc 65853%num s=[::true].
 { rewrite V65853 P65855 P65854. by case:(is_zero (Store.acc 24129%num s)). }
   rewrite V65847 P65853. reflexivity. }
 have C65847: Store.acc 65852%num s=[::true] -> Store.acc 65847%num s=[::true].
 { move=> P65852.
 have P65854:Store.acc 65854%num s=[::true].
 { rewrite V65854 P65852. by case:(is_zero (Store.acc 50260%num s)). }
   rewrite (B65847 P65854) P65852. by case:(is_zero (Store.acc 24051%num s)). }
 have B65842: Store.acc 65849%num s=[::true] -> Store.acc 65842%num s=
   C.fit (Fuint 1) (if ~~is_zero (Store.acc 21887%num s) then zext 0 [::true] else zext 0 (Store.acc 65847%num s)).
 { move=> P65849.
 have P65851:Store.acc 65851%num s=[::true].
 { rewrite V65851 P65849. by case:(is_zero (Store.acc 22008%num s)). }
 have P65850:Store.acc 65850%num s=[::true].
 { rewrite V65850 P65851 P65849. by case:(is_zero (Store.acc 22003%num s)). }
 have P65848:Store.acc 65848%num s=[::true].
 { rewrite V65848 P65850 P65849. by case:(is_zero (Store.acc 21965%num s)). }
   rewrite V65842 P65848. reflexivity. }
 have C65842: Store.acc 65847%num s=[::true] -> Store.acc 65842%num s=[::true].
 { move=> P65847.
 have P65849:Store.acc 65849%num s=[::true].
 { rewrite V65849 P65847. by case:(is_zero (Store.acc 50255%num s)). }
   rewrite (B65842 P65849) P65847. by case:(is_zero (Store.acc 21887%num s)). }
 have B65841: Store.acc 65844%num s=[::true] -> Store.acc 65841%num s=
   C.fit (Fuint 1) (if ~~is_zero (Store.acc 19553%num s) then zext 0 [::true] else zext 0 (Store.acc 65842%num s)).
 { move=> P65844.
 have P65846:Store.acc 65846%num s=[::true].
 { rewrite V65846 P65844. by case:(is_zero (Store.acc 19676%num s)). }
 have P65845:Store.acc 65845%num s=[::true].
 { rewrite V65845 P65846 P65844. by case:(is_zero (Store.acc 19670%num s)). }
 have P65843:Store.acc 65843%num s=[::true].
 { rewrite V65843 P65845 P65844. by case:(is_zero (Store.acc 19631%num s)). }
   rewrite V65841 P65843. reflexivity. }
 have C65841: Store.acc 65842%num s=[::true] -> Store.acc 65841%num s=[::true].
 { move=> P65842.
 have P65844:Store.acc 65844%num s=[::true].
 { rewrite V65844 P65842. by case:(is_zero (Store.acc 50249%num s)). }
   rewrite (B65841 P65844) P65842. by case:(is_zero (Store.acc 19553%num s)). }
 have P65841:Store.acc 65841%num s=[::true].
 { destruct f.
 - apply C65841. apply C65842. apply C65847. apply C65852. apply C65856. change (~~is_zero (Store.acc 30588%num s)=true) in Fire.
   change (Store.acc 50277%num s=[::true]) in Invalid.
   have K:Store.acc 65868%num s=[::true] by rewrite V65868 Invalid.
   by rewrite (B65861 K) Fire.
 - apply C65841. apply C65842. apply C65847. apply C65852. change (~~is_zero (Store.acc 28418%num s)=true) in Fire.
   change (Store.acc 50272%num s=[::true]) in Invalid.
   have K:Store.acc 65863%num s=[::true] by rewrite V65863 Invalid.
   by rewrite (B65856 K) Fire.
 - apply C65841. apply C65842. apply C65847. change (~~is_zero (Store.acc 26247%num s)=true) in Fire.
   change (Store.acc 50266%num s=[::true]) in Invalid.
   have K:Store.acc 65858%num s=[::true] by rewrite V65858 Invalid.
   by rewrite (B65852 K) Fire.
 - apply C65841. apply C65842. change (~~is_zero (Store.acc 24051%num s)=true) in Fire.
   change (Store.acc 50260%num s=[::true]) in Invalid.
   have K:Store.acc 65854%num s=[::true] by rewrite V65854 Invalid.
   by rewrite (B65847 K) Fire.
 - apply C65841. change (~~is_zero (Store.acc 21887%num s)=true) in Fire.
   change (Store.acc 50255%num s=[::true]) in Invalid.
   have K:Store.acc 65849%num s=[::true] by rewrite V65849 Invalid.
   by rewrite (B65842 K) Fire.
 - change (~~is_zero (Store.acc 19553%num s)=true) in Fire.
   change (Store.acc 50249%num s=[::true]) in Invalid.
   have K:Store.acc 65844%num s=[::true] by rewrite V65844 Invalid.
   by rewrite (B65841 K) Fire.
 }
 have P65840:Store.acc 65840%num s=[::true].
 { rewrite V65840 P65841. by case:(is_zero (Store.acc 50243%num s)). }
 have [T65838 V65838]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37141 ltac:(do 34 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65838. cbn [L.type_of_fexpr] in T65838,V65838.
 rewrite T65840 T65839 in T65838 V65838.
 change (TE.vtyp 65838%num te=Fuint 1) in T65838.
 have P65838:Store.acc 65838%num s=[::true].
 { rewrite V65838 P65840. move:Live. by case:(is_zero (Store.acc 11610%num s)). }
 have [T65837 V65837]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37142 ltac:(do 35 right;by left))) Logic.eq_refl.
 rewrite value_ref in V65837. cbn [L.type_of_fexpr] in T65837,V65837.
 rewrite T65838 in T65837 V65837.
 change (TE.vtyp 65837%num te=Fuint 1) in T65837.
 have P65837:Store.acc 65837%num s=[::true].
 { by rewrite V65837 P65838. }
 exact P65837.
Qed.
End Snap.
Print Assumptions asserted.
End CSRPortIFURefSignal.
