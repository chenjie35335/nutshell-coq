From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Output.
From NutProof Require DUTComparisonCore DUTComparisonSelection DUTAdd64SelectionTypes X0ConnectionEquations.
Module DUTComparisonOutput.


Local Opaque lo_module_0_stmts DAC.pending DAC.type_env Store.acc.
Theorem actual_output choices phase path te store opcode left right:
 List.In opcode[::2;3] ->
 dut_add64_driver_equations choices phase path te store ->
 NutProof.DUTComparisonCore.DUTComparisonCore.equations choices phase path te store ->NutProof.DUTComparisonSelection.DUTComparisonSelection.equations choices phase path te store ->
 TE.vtyp 41617%num te=Fuint 7 ->TE.vtyp 41619%num te=Fuint 64 ->TE.vtyp 41618%num te=Fuint 64 ->
 DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_required_types te ->
 TE.vtyp 45803%num te=Fuint 1 ->TE.vtyp 45801%num te=Fuint 1 ->
 Store.acc 41617%num store=from_nat 7 opcode ->
 Store.acc 41619%num store=left ->Store.acc 41618%num store=right ->size left=64 ->size right=64 ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path te store 41695%num
 (@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 45568%num)) ->
 TE.vtyp 41695%num te=Fuint 64 ->
 Store.acc 41695%num store=zext 63[::if Nat.eqb opcode 2 then(to_Z left <?to_Z right)%Z else(to_Zpos left <?to_Zpos right)%Z].
Proof.
 move=>Class Driver CoreEquations Selection FuncType LeftType RightType Types SignedType UnsignedType Function LeftValue RightValue LeftSize RightSize Connection OutputType.
 have AdderType:TE.vtyp 45791%num te=Fuint 65.
 { have Copy:=Types. unfold DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_required_types in Copy.
   do 10(apply proj2 in Copy). exact(proj1 Copy). }
 have BitClear:extract 6 6(from_nat 7 opcode)=[::false].
 { destruct Class as[Same|[Same|Impossible]];[subst opcode;reflexivity|subst opcode;reflexivity|contradiction Impossible]. }
 have[Unsigned Signed]:=NutProof.DUTComparisonCore.DUTComparisonCore.comparison_core choices phase path te store left right(from_nat 7 opcode)
 Driver CoreEquations FuncType LeftType RightType AdderType Function BitClear LeftValue RightValue LeftSize RightSize.
 have Selected:=NutProof.DUTComparisonSelection.DUTComparisonSelection.selected_mux choices phase path te store opcode
 (to_Z left <?to_Z right)%Z(to_Zpos left <?to_Zpos right)%Z
 Class FuncType Types SignedType UnsignedType Function Signed Unsigned Selection.
 have Output:=add64_output_low choices phase path te store Connection OutputType.
 rewrite Output Selected.
 have Width:size(zext 63[::if Nat.eqb opcode 2 then(to_Z left <?to_Z right)%Z else(to_Zpos left <?to_Zpos right)%Z])=64 by rewrite size_zext.
 by rewrite -Width low_zext.
Qed.
End DUTComparisonOutput.
