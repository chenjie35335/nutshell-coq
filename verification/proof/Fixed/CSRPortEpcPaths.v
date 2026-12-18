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
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQMasks CSRPortIRQPolicy.
From NutFixed Require Import CSRPortMisaPath CSRPortIRQClosure.
From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources CSRPortGuardShape CSRPortReserved.
From NutFixed Require Import CSRPortGuardPaths.
Module CSRPortEpcPaths.
Import CSRPortData.CSRPortData CSRPortGuardWriteCones CSRPortTrapLogic.CSRPortTrapLogic
 CSRPortGuardShape.CSRPortGuardShape CSRPortReserved.CSRPortReserved CSRPortGuardPaths.CSRPortGuardPaths.
Definition aligned s:= active s 11610%num=true -> active s 19315%num=true ->
 active s 19320%num=false -> (active s 19328%num=true \/ active s 19334%num=true) ->
 nth false (Store.acc 19147%num s) 0=false.
Lemma epc x:shape epc_mask x -> nth false x 0=false.
Proof. move=> [_ [[|a z] [Len ->]]];try discriminate. by rewrite andB_cons andbF. Qed.
Lemma build x:size x=64 -> nth false x 0=false -> shape epc_mask x.
Proof.
 move=> W Low. split;first reflexivity. exists x. split;first exact W.
 move: W Low. case:x=> [|v z] //= W Low.
 have Z:size z=63 by injection W. have T:=andB1 z. rewrite Z in T.
 rewrite /epc_mask andB_cons T Low. reflexivity.
Qed.
Theorem mepc choices phase te s :
 equations choices phase te s mepc_slice -> widths te mepc_widths ->
 TE.vtyp 11503%num te = Fuint 64 ->
 shape epc_mask (Store.acc 11503%num s) ->
 active s 10430%num=false -> aligned s -> CSRPortGuardMasks.mepc_effects s ->
 wire te s 20529%num (Store.acc 11503%num s) /\
 wire te s 12053%num (zeros 64) /\ good epc_mask te s 12052%num.
Proof.
 move=> E T Tr Data No Even Eff.
 have H11503 := self epc_mask te s 11503%num (conj Tr Data).
 destruct T as [T9889 T].
 destruct T as [T9506 T].
 destruct T as [T8140 T].
 destruct T as [T8837 T].
 destruct T as [T76331 T].
 destruct T as [T10529 T].
 destruct T as [T12572 T].
 destruct T as [T45151 T].
 destruct T as [T45157 T].
 destruct T as [T45162 T].
 destruct T as [T45168 T].
 destruct T as [T45174 T].
 destruct T as [T45178 T].
 destruct T as [T11504 T].
 destruct T as [T19147 T].
 destruct T as [T10379 T].
 destruct T as [T79029 T].
 destruct T as [T77997 T].
 destruct E as [E76902 E].
 destruct E as [E76331 E].
 destruct E as [E8837 E].
 destruct E as [E8139 E].
 destruct E as [E8140 E].
 destruct E as [E9505 E].
 destruct E as [E9506 E].
 destruct E as [E9889 E].
 destruct E as [E45151 E].
 destruct E as [E45157 E].
 destruct E as [E45162 E].
 destruct E as [E45168 E].
 destruct E as [E45174 E].
 destruct E as [E45178 E].
 destruct E as [E11504 E].
 destruct E as [E20529 E].
 destruct E as [E45177 E].
 destruct E as [E45176 E].
 destruct E as [E45175 E].
 destruct E as [E45169 E].
 destruct E as [E45173 E].
 destruct E as [E45172 E].
 destruct E as [E45171 E].
 destruct E as [E45170 E].
 destruct E as [E45163 E].
 destruct E as [E45167 E].
 destruct E as [E45166 E].
 destruct E as [E45165 E].
 destruct E as [E45164 E].
 destruct E as [E45158 E].
 destruct E as [E45161 E].
 destruct E as [E45160 E].
 destruct E as [E45159 E].
 destruct E as [E45152 E].
 destruct E as [E45156 E].
 destruct E as [E45155 E].
 destruct E as [E45154 E].
 destruct E as [E45153 E].
 destruct E as [E45146 E].
 destruct E as [E45150 E].
 destruct E as [E45149 E].
 destruct E as [E45148 E].
 destruct E as [E45147 E].
 destruct E as [E45136 E].
 destruct E as [E19147 E].
 destruct E as [E45139 E].
 destruct E as [E45138 E].
 destruct E as [E45137 E].
 destruct E as [E45135 E].
 destruct E as [E45134 E].
 destruct E as [E13755 E].
 destruct E as [E12572 E].
 destruct E as [E10529 E].
 destruct E as [E10002 E].
 destruct E as [E13468 E].
 destruct E as [E13467 E].
 destruct E as [E12053 E].
 destruct E as [E10379 E].
 destruct E as [E12052 E].
 destruct E as [E79029 E].
 destruct E as [E77886 E].
 destruct E as [E77997 E].
 destruct E as [E77887 E].
 destruct E as [E76676 E].
 have H11504 := connect choices phase te s (11504%num) (11503%num) _ E11504 T11504 H11503.
 have H20529 := alias choices phase te s (20529%num) (11504%num) _ E20529 H11504.
 have G20529:=safe epc_mask _ _ _ _ H20529 Data.
 destruct Eff as [V45151 Eff].
 have G45151:good epc_mask te s 45151%num.
 { split;first exact T45151. rewrite V45151. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G20529)). }
 destruct Eff as [V45157 Eff].
 have G45157:good epc_mask te s 45157%num.
 { split;first exact T45157. rewrite V45157. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G20529)). }
 destruct Eff as [V45162 Eff].
 have G45162:good epc_mask te s 45162%num.
 { split;first exact T45162. rewrite V45162. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G20529)). }
 destruct Eff as [V45168 Eff].
 have G45168:good epc_mask te s 45168%num.
 { split;first exact T45168. rewrite V45168. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G20529)). }
 destruct Eff as [V45174 Eff].
 have G45174:good epc_mask te s 45174%num.
 { split;first exact T45174. rewrite V45174. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G20529)). }
 destruct Eff as [V45178 Eff].
 have G45178:good epc_mask te s 45178%num.
 { split;first exact T45178. rewrite V45178. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G20529)). }
 have G45177:=gate epc_mask choices phase te s 45177%num 41415%num 45178%num 20529%num E45177 G45178 G20529.
 have G45176:=gate epc_mask choices phase te s 45176%num 30706%num 45177%num 20529%num E45176 G45177 G20529.
 have G45175:=gate epc_mask choices phase te s 45175%num 30666%num 45176%num 20529%num E45175 G45176 G20529.
 have G45169:=gate epc_mask choices phase te s 45169%num 30588%num 45175%num 20529%num E45169 G45175 G20529.
 have G45173:=gate epc_mask choices phase te s 45173%num 29306%num 45174%num 45169%num E45173 G45174 G45169.
 have G45172:=gate epc_mask choices phase te s 45172%num 28545%num 45173%num 45169%num E45172 G45173 G45169.
 have G45171:=gate epc_mask choices phase te s 45171%num 28538%num 45172%num 45169%num E45171 G45172 G45169.
 have G45170:=gate epc_mask choices phase te s 45170%num 28500%num 45171%num 45169%num E45170 G45171 G45169.
 have G45163:=gate epc_mask choices phase te s 45163%num 28418%num 45170%num 45169%num E45163 G45170 G45169.
 have G45167:=gate epc_mask choices phase te s 45167%num 27136%num 45168%num 45163%num E45167 G45168 G45163.
 have G45166:=gate epc_mask choices phase te s 45166%num 26375%num 45167%num 45163%num E45166 G45167 G45163.
 have G45165:=gate epc_mask choices phase te s 45165%num 26368%num 45166%num 45163%num E45165 G45166 G45163.
 have G45164:=gate epc_mask choices phase te s 45164%num 26329%num 45165%num 45163%num E45164 G45165 G45163.
 have G45158:=gate epc_mask choices phase te s 45158%num 26247%num 45164%num 45163%num E45158 G45164 G45163.
 have G45161:=gate epc_mask choices phase te s 45161%num 24931%num 45162%num 45158%num E45161 G45162 G45158.
 have G45160:=gate epc_mask choices phase te s 45160%num 24168%num 45161%num 45158%num E45160 G45161 G45158.
 have G45159:=gate epc_mask choices phase te s 45159%num 24129%num 45160%num 45158%num E45159 G45160 G45158.
 have G45152:=gate epc_mask choices phase te s 45152%num 24051%num 45159%num 45158%num E45152 G45159 G45158.
 have G45156:=gate epc_mask choices phase te s 45156%num 22769%num 45157%num 45152%num E45156 G45157 G45152.
 have G45155:=gate epc_mask choices phase te s 45155%num 22008%num 45156%num 45152%num E45155 G45156 G45152.
 have G45154:=gate epc_mask choices phase te s 45154%num 22003%num 45155%num 45152%num E45154 G45155 G45152.
 have G45153:=gate epc_mask choices phase te s 45153%num 21965%num 45154%num 45152%num E45153 G45154 G45152.
 have G45146:=gate epc_mask choices phase te s 45146%num 21887%num 45153%num 45152%num E45146 G45153 G45152.
 have G45150:=gate epc_mask choices phase te s 45150%num 20437%num 45151%num 45146%num E45150 G45151 G45146.
 have G45149:=gate epc_mask choices phase te s 45149%num 19676%num 45150%num 45146%num E45149 G45150 G45146.
 have G45148:=gate epc_mask choices phase te s 45148%num 19670%num 45149%num 45146%num E45148 G45149 G45146.
 have G45147:=gate epc_mask choices phase te s 45147%num 19631%num 45148%num 45146%num E45147 G45148 G45146.
 have G45136:=gate epc_mask choices phase te s 45136%num 19553%num 45147%num 45146%num E45136 G45147 G45146.
 have P:=leaf choices phase te s (19147%num) (@Eref VarOrder.T (11602%num)) E19147 T19147.
 have W:size (Store.acc 19147%num s)=64.
 { rewrite (proj2 P) /norm dut_fit_uint_low size_low. reflexivity. }
 have M:=self epc_mask _ _ _ G45136.
 have U:=select choices phase te s 45139%num 19334%num 19147%num 45136%num _ _ E45139 P M.
 have V:=select choices phase te s 45138%num 19328%num 19147%num 45139%num _ _ E45138 P U.
 have T0:=select choices phase te s 45137%num 19320%num 45136%num 45138%num _ _ E45137 M V.
 have T1:=select choices phase te s 45135%num 19315%num 45137%num 45136%num _ _ E45135 T0 M.
 have T2:=select choices phase te s 45134%num 11610%num 45135%num 20529%num _ _ E45134 T1 H20529.
 have G45134:good epc_mask te s 45134%num.
 { refine (safe epc_mask _ _ _ _ T2 _). unfold choose.
   case Live:(active s 11610%num);last exact Data.
   case Fault:(active s 19315%num);last exact (proj2 G45136).
   case Sup:(active s 19320%num);first exact (proj2 G45136).
   case A:(active s 19328%num);first exact (build _ W (Even Live Fault Sup (or_introl A))).
   case B:(active s 19334%num);first exact (build _ W (Even Live Fault Sup (or_intror B))).
   exact (proj2 G45136). }
 have H45134:=self epc_mask _ _ _ G45134.
 have H13755 := alias choices phase te s (13755%num) (45134%num) _ E13755 H45134.
 have H12572 := connect choices phase te s (12572%num) (13755%num) _ E12572 T12572 H13755.
 have H13468 : wire te s (13468%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13468%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13468 Logic.eq_refl.
 have H13467 := alias choices phase te s (13467%num) (13468%num) _ E13467 H13468.
 have H12053 := alias choices phase te s (12053%num) (13467%num) _ E12053 H13467.
 split;first exact H20529. split;first exact H12053.
 exact (safe epc_mask _ _ _ _ (CSRPortMisaPath.CSRPortMisaPath.static choices phase te s 12052%num
  10430%num 10379%num 12572%num _ E12052 T10379 H12572 No) (proj2 G45134)).
Qed.
Print Assumptions mepc.
End CSRPortEpcPaths.
