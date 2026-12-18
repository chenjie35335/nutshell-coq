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
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import PCRegisterCapture CSRPortReserved CSRPortStatusFields CSRPortStatusSources.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortReserved.CSRPortReserved CSRPortStatusFields.CSRPortStatusFields CSRPortStatusSourceCones.
Module CSRPortStatusPacked.
Definition sd (o:nat -> bool) :=
 nth false (run_binop (Bcomp Beq) 2 2 [::o 13;o 14] [::true;true]) 0.
Definition test (c a b:bool) := if c then a else b.

Definition incoming (flag:bool) (mode x:bits) :=
 let o := nth false x in let p := nth false mode in 
 [::o 0;(test flag false (o 1));o 2;(test flag (o 3) false);o 4;(test flag (o 1) (o 5));o 6;(test flag (o 7) (o 3));(test flag (p 0) (o 8));o 9;o 10;(test flag (o 11) (p 0));(test flag (o 12) (p 1));o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63].
Definition mret (x:bits) :=
 let o := nth false x in 
 [::o 0;o 1;o 2;o 7;o 4;o 5;o 6;true;o 8;o 9;o 10;false;false;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63].
Definition sret (x:bits) :=
 let o := nth false x in 
 [::o 0;o 5;o 2;o 3;o 4;true;o 6;o 7;false;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63].
Definition uret (x:bits) :=
 let o := nth false x in 
 [::o 4;o 1;o 2;o 3;true;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63].
Definition supervisor_ret (flag:bool) (x:bits) :=
 let o := nth false x in 
 [::o 0;(test flag (o 1) (o 5));o 2;o 3;o 4;(test flag (o 5) true);o 6;o 7;(test flag (o 8) false);o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;(test flag (o 17) false);o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63].
Definition recompute (x:bits) :=
 let o := nth false x in 
 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o].
Definition shape (s:Store.t) := size (Store.acc (76599%num) s) = 64 /\ size (Store.acc (76658%num) s) = 2.
Definition widths_ready te s :=
 TE.vtyp (19164%num) te = Fuint 2 /\
 TE.vtyp (21061%num) te = Fuint 64 /\
 TE.vtyp (76599%num) te = Fuint 64 /\
 TE.vtyp (78921%num) te = Fuint 64 /\
 TE.vtyp (30773%num) te = Fuint 64 /\
 TE.vtyp (30765%num) te = Fuint 64 /\
 TE.vtyp (30761%num) te = Fuint 64 /\
 TE.vtyp (30757%num) te = Fuint 64 /\
 TE.vtyp (30753%num) te = Fuint 64 /\
 TE.vtyp (30749%num) te = Fuint 64 /\
 TE.vtyp (76658%num) te = Fuint 2 /\
 size (Store.acc (19164%num) s) = 2 /\
 size (Store.acc (21061%num) s) = 64 /\
 size (Store.acc (76599%num) s) = 64 /\
 size (Store.acc (78921%num) s) = 64 /\
 size (Store.acc (30773%num) s) = 64 /\
 size (Store.acc (30765%num) s) = 64 /\
 size (Store.acc (30761%num) s) = 64 /\
 size (Store.acc (30757%num) s) = 64 /\
 size (Store.acc (30753%num) s) = 64 /\
 size (Store.acc (30749%num) s) = 64 /\
 size (Store.acc (76658%num) s) = 2.
Definition prepared te s := shape s -> widths_ready te s.
Lemma release old : nth false old 17 = false -> sret old = supervisor_ret false old.
Proof. move=> E. unfold sret,supervisor_ret. by rewrite E. Qed.
End CSRPortStatusPacked.
