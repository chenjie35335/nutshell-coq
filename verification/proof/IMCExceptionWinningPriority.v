From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane.
From NutProof Require IMCExceptionPriority IMCExceptionPriorityPrefix.
Module IMCExceptionWinningPriority.
Import IMCExceptionPriority.IMCExceptionPriority.
Definition guards : seq (VarOrder.T*VarOrder.T) := [::(43276%num,41366%num);(43275%num,41364%num);(43273%num,37986%num);(43271%num,36494%num);(43269%num,36324%num);(43267%num,36300%num);(43265%num,36292%num);(43263%num,36285%num);(43261%num,36279%num);(43259%num,36074%num);(43257%num,35029%num);(43255%num,35026%num);(43253%num,35020%num);(43250%num,35015%num)].
Section Actual.
Context {choices p q older i s later j t}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p older i s)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices q later j t).
Local Notation d := (ActualRegisterLane.ActualRegisterLane.lane_store dut).
Local Notation r := (ActualRegisterLane.ActualRegisterLane.lane_store reference).
Definition higher_clear (index:nat) : Prop := forall k, index<k -> k<14 ->
 is_zero(Store.acc (nth (0%num,0%num) guards k).1 d)=true /\
 is_zero(Store.acc (nth (0%num,0%num) guards k).2 r)=true.
(* Each theorem constrains the selected stage and the higher-priority prefix.
   All lower-priority guards and payloads remain arbitrary. *)
Theorem winning_4 :
 is_zero(Store.acc 43269%num d)=false ->
 is_zero(Store.acc 36324%num r)=false ->
 higher_clear 4 ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)) /\
 Store.acc 14917%num r=from_nat 6 4.
Proof.
 move=>OnD OnR Higher.
 have P4:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.winning_stage dut reference 43266%num 36299%num 43269%num 36324%num 43268%num 36323%num 4 4 3
   [:: false; false; true] [:: false; false; true; false; false]
   (member 8 Logic.eq_refl) (member 9 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type dut 43268%num 4 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type reference 36323%num 6 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl OnD OnR.
 have [D5 R5]:=Higher 5 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D5, R5.
 have P5:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43264%num 36291%num 43267%num 36300%num 43266%num 36299%num 4 4 3
   [:: false; true; true] [:: false; true; true; false; false]
   (member 10 Logic.eq_refl) (member 11 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D5 R5 P4.
 have [D6 R6]:=Higher 6 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D6, R6.
 have P6:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43262%num 36284%num 43265%num 36292%num 43264%num 36291%num 4 4 4
   [:: false; false; false; true] [:: false; false; false; true; false]
   (member 12 Logic.eq_refl) (member 13 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D6 R6 P5.
 have [D7 R7]:=Higher 7 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D7, R7.
 have P7:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43260%num 36278%num 43263%num 36285%num 43262%num 36284%num 4 4 4
   [:: true; false; false; true] [:: true; false; false; true; false]
   (member 14 Logic.eq_refl) (member 15 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D7 R7 P6.
 have [D8 R8]:=Higher 8 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D8, R8.
 have P8:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43258%num 36073%num 43261%num 36279%num 43260%num 36278%num 4 4 4
   [:: true; true; false; true] [:: true; true; false; true; false]
   (member 16 Logic.eq_refl) (member 17 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D8 R8 P7.
 have [D9 R9]:=Higher 9 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D9, R9.
 have P9:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43256%num 35028%num 43259%num 36074%num 43258%num 36073%num 4 4 1
   [:: false] [:: false; false; false; false; false]
   (member 18 Logic.eq_refl) (member 19 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D9 R9 P8.
 have [D10 R10]:=Higher 10 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D10, R10.
 have P10:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43254%num 35025%num 43257%num 35029%num 43256%num 35028%num 4 4 2
   [:: false; true] [:: false; true; false; false; false]
   (member 20 Logic.eq_refl) (member 21 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D10 R10 P9.
 have [D11 R11]:=Higher 11 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D11, R11.
 have P11:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43252%num 35019%num 43255%num 35026%num 43254%num 35025%num 4 4 1
   [:: true] [:: true; false; false; false; false]
   (member 22 Logic.eq_refl) (member 23 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D11 R11 P10.
 have [D12 R12]:=Higher 12 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D12, R12.
 have P12:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43249%num 35014%num 43253%num 35020%num 43252%num 35019%num 4 4 4
   [:: false; false; true; true] [:: false; false; true; true; false]
   (member 24 Logic.eq_refl) (member 25 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D12 R12 P11.
 have [D13 R13]:=Higher 13 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D13, R13.
 have P13:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 42652%num 14917%num 43250%num 35015%num 43249%num 35014%num 4 4 2
   [:: true; true] [:: true; true; false; false; false]
   (member 26 Logic.eq_refl) (member 27 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D13 R13 P12.
 split.
 - exact(IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.word_from_pair dut reference (proj1 P13)).
 - exact(proj2 P13).
Qed.
Theorem cause_4 :
 is_zero(Store.acc 43269%num d)=false ->
 is_zero(Store.acc 36324%num r)=false ->
 higher_clear 4 ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)).
Proof. move=>OnD OnR Higher. exact(proj1 (winning_4 OnD OnR Higher)). Qed.
Theorem winning_6 :
 is_zero(Store.acc 43267%num d)=false ->
 is_zero(Store.acc 36300%num r)=false ->
 higher_clear 5 ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)) /\
 Store.acc 14917%num r=from_nat 6 6.
Proof.
 move=>OnD OnR Higher.
 have P5:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.winning_stage dut reference 43264%num 36291%num 43267%num 36300%num 43266%num 36299%num 4 4 3
   [:: false; true; true] [:: false; true; true; false; false]
   (member 10 Logic.eq_refl) (member 11 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type dut 43266%num 4 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type reference 36299%num 6 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl OnD OnR.
 have [D6 R6]:=Higher 6 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D6, R6.
 have P6:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43262%num 36284%num 43265%num 36292%num 43264%num 36291%num 4 4 4
   [:: false; false; false; true] [:: false; false; false; true; false]
   (member 12 Logic.eq_refl) (member 13 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D6 R6 P5.
 have [D7 R7]:=Higher 7 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D7, R7.
 have P7:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43260%num 36278%num 43263%num 36285%num 43262%num 36284%num 4 4 4
   [:: true; false; false; true] [:: true; false; false; true; false]
   (member 14 Logic.eq_refl) (member 15 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D7 R7 P6.
 have [D8 R8]:=Higher 8 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D8, R8.
 have P8:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43258%num 36073%num 43261%num 36279%num 43260%num 36278%num 4 4 4
   [:: true; true; false; true] [:: true; true; false; true; false]
   (member 16 Logic.eq_refl) (member 17 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D8 R8 P7.
 have [D9 R9]:=Higher 9 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D9, R9.
 have P9:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43256%num 35028%num 43259%num 36074%num 43258%num 36073%num 4 4 1
   [:: false] [:: false; false; false; false; false]
   (member 18 Logic.eq_refl) (member 19 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D9 R9 P8.
 have [D10 R10]:=Higher 10 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D10, R10.
 have P10:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43254%num 35025%num 43257%num 35029%num 43256%num 35028%num 4 4 2
   [:: false; true] [:: false; true; false; false; false]
   (member 20 Logic.eq_refl) (member 21 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D10 R10 P9.
 have [D11 R11]:=Higher 11 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D11, R11.
 have P11:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43252%num 35019%num 43255%num 35026%num 43254%num 35025%num 4 4 1
   [:: true] [:: true; false; false; false; false]
   (member 22 Logic.eq_refl) (member 23 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D11 R11 P10.
 have [D12 R12]:=Higher 12 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D12, R12.
 have P12:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43249%num 35014%num 43253%num 35020%num 43252%num 35019%num 4 4 4
   [:: false; false; true; true] [:: false; false; true; true; false]
   (member 24 Logic.eq_refl) (member 25 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D12 R12 P11.
 have [D13 R13]:=Higher 13 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D13, R13.
 have P13:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 42652%num 14917%num 43250%num 35015%num 43249%num 35014%num 4 4 2
   [:: true; true] [:: true; true; false; false; false]
   (member 26 Logic.eq_refl) (member 27 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D13 R13 P12.
 split.
 - exact(IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.word_from_pair dut reference (proj1 P13)).
 - exact(proj2 P13).
Qed.
Theorem cause_6 :
 is_zero(Store.acc 43267%num d)=false ->
 is_zero(Store.acc 36300%num r)=false ->
 higher_clear 5 ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)).
Proof. move=>OnD OnR Higher. exact(proj1 (winning_6 OnD OnR Higher)). Qed.
Theorem winning_11 :
 is_zero(Store.acc 43261%num d)=false ->
 is_zero(Store.acc 36279%num r)=false ->
 higher_clear 8 ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)) /\
 Store.acc 14917%num r=from_nat 6 11.
Proof.
 move=>OnD OnR Higher.
 have P8:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.winning_stage dut reference 43258%num 36073%num 43261%num 36279%num 43260%num 36278%num 4 4 4
   [:: true; true; false; true] [:: true; true; false; true; false]
   (member 16 Logic.eq_refl) (member 17 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type dut 43260%num 4 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type reference 36278%num 6 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl OnD OnR.
 have [D9 R9]:=Higher 9 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D9, R9.
 have P9:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43256%num 35028%num 43259%num 36074%num 43258%num 36073%num 4 4 1
   [:: false] [:: false; false; false; false; false]
   (member 18 Logic.eq_refl) (member 19 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D9 R9 P8.
 have [D10 R10]:=Higher 10 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D10, R10.
 have P10:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43254%num 35025%num 43257%num 35029%num 43256%num 35028%num 4 4 2
   [:: false; true] [:: false; true; false; false; false]
   (member 20 Logic.eq_refl) (member 21 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D10 R10 P9.
 have [D11 R11]:=Higher 11 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D11, R11.
 have P11:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43252%num 35019%num 43255%num 35026%num 43254%num 35025%num 4 4 1
   [:: true] [:: true; false; false; false; false]
   (member 22 Logic.eq_refl) (member 23 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D11 R11 P10.
 have [D12 R12]:=Higher 12 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D12, R12.
 have P12:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 43249%num 35014%num 43253%num 35020%num 43252%num 35019%num 4 4 4
   [:: false; false; true; true] [:: false; false; true; true; false]
   (member 24 Logic.eq_refl) (member 25 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D12 R12 P11.
 have [D13 R13]:=Higher 13 Logic.eq_refl Logic.eq_refl.
 cbn[guards nth] in D13, R13.
 have P13:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.clear_stage dut reference 42652%num 14917%num 43250%num 35015%num 43249%num 35014%num 4 4 2
   [:: true; true] [:: true; true; false; false; false]
   (member 26 Logic.eq_refl) (member 27 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
   D13 R13 P12.
 split.
 - exact(IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.word_from_pair dut reference (proj1 P13)).
 - exact(proj2 P13).
Qed.
Theorem cause_11 :
 is_zero(Store.acc 43261%num d)=false ->
 is_zero(Store.acc 36279%num r)=false ->
 higher_clear 8 ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)).
Proof. move=>OnD OnR Higher. exact(proj1 (winning_11 OnD OnR Higher)). Qed.
Theorem winning_3 :
 is_zero(Store.acc 43250%num d)=false ->
 is_zero(Store.acc 35015%num r)=false ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)) /\
 Store.acc 14917%num r=from_nat 6 3.
Proof.
 move=>OnD OnR.
 have P13:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.winning_stage dut reference 42652%num 14917%num 43250%num 35015%num 43249%num 35014%num 4 4 2
   [:: true; true] [:: true; true; false; false; false]
   (member 26 Logic.eq_refl) (member 27 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type dut 43249%num 4 Logic.eq_refl)
   (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type reference 35014%num 6 Logic.eq_refl)
   Logic.eq_refl Logic.eq_refl Logic.eq_refl OnD OnR.
 split.
 - exact(IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.word_from_pair dut reference (proj1 P13)).
 - exact(proj2 P13).
Qed.
Theorem cause_3 :
 is_zero(Store.acc 43250%num d)=false ->
 is_zero(Store.acc 35015%num r)=false ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)).
Proof. move=>OnD OnR. exact(proj1 (winning_3 OnD OnR)). Qed.
End Actual.
Print Assumptions winning_4.
Print Assumptions winning_6.
Print Assumptions winning_11.
Print Assumptions winning_3.
End IMCExceptionWinningPriority.
