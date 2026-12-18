From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortValueIntent CSRPortDeniedValue CSRPortValuePolicy CSRPortSyncTrap
 CSRPortTvalFlags EventPortVector EventPortReferenceVector.
Module CSRPortTvalDecode.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValueInstructions CSRPortValuePolicy CSRPortDeniedValue.CSRPortDeniedValue
 EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector CSRPortTvalFlags.CSRPortTvalFlags.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition packed (y:Store.t) c := zext 32
 (C.fit (Fuint 32) (choose y c (zext 16 (C.fit (Fuint 16) (extract 15 0 (Store.acc 19145%num y))))
   (C.fit (Fuint 32) (extract 31 0 (Store.acc 19145%num y))))).
Definition address y (code:nat) :=
 if code == 6 then Store.acc 13837%num y else
 if code == 4 then Store.acc 13840%num y else zeros 64.
Definition supervisor y (code:nat) :=
 if code == 2 then packed y 31070%num else
 if code == 3 then packed y 31062%num else address y code.
Lemma supported m : b1 m=false -> (cause m == 1)=false.
Proof.
 move=> Off. unfold cause. rewrite Off.
 case:(b3 m);first reflexivity. case:(b12 m);first reflexivity.
 case:(b2 m);first reflexivity. case:(b0 m);first reflexivity.
 case:(b11 m);first reflexivity. case:(b9 m);first reflexivity.
 case:(b8 m);first reflexivity. case:(b6 m);first reflexivity.
 case:(b4 m);first reflexivity. case:(b15 m);first reflexivity.
 case:(b13 m);first reflexivity. case:(b7 m);first reflexivity.
 case:(b5 m);reflexivity.
Qed.
Theorem values {choices phase states st te} (snap:S.snapshot choices phase states st te) m x :
 let y:=C.current_values st in
 flags m y -> b1 m=false -> active y 11610%num=true -> active y 19315%num=true ->
 CSRPortSyncTrap.CSRPortSyncTrap.destination x y ->
 (forall base, stval_rest y base=
  if active x 77999%num then Some (Fault (supervisor y (cause m))) else base) /\
 (forall base, mtval_rest y base=
  if active x 77999%num then base else Some (Fault (address y (cause m)))).
Proof.
 move=> y Flags Access Live Faulted [Dest Sel].
 have [A [B [D [E [G [H [I0 [J [K [L M]]]]]]]]]]:=checked snap m Flags.
 have Absent:=supported m Access.
 unfold y in Live,Faulted,Dest,Sel |- *.
 split;move=> base.
 - unfold stval_rest,branch. rewrite Live Faulted Dest.
   case Choice:(active x 77999%num) in Sel |- *;last reflexivity.
   have [Lo Hi]:=Sel. rewrite Lo Hi.
   change (source_30988 (C.current_values st)=Some (Fault (supervisor (C.current_values st) (cause m)))).
   unfold source_30988,source_31046,source_31049,source_31052,source_31055,source_31057,branch.
   rewrite A B D E G H Absent. unfold supervisor,address,cause. split_priority m.
 - unfold mtval_rest,branch. rewrite Live Faulted Dest.
   case Choice:(active x 77999%num) in Sel |- *;first reflexivity.
   have [Lo Hi]:=Sel. rewrite Lo Hi I0 J K L M Absent.
   unfold address,cause. split_priority m.
Qed.
Print Assumptions values.
End CSRPortTvalDecode.
