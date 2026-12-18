From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutFixed Require Import RFPortJointCatalog RFPortJointIdentity RFPortJointEight
 CSRPortPlainRead CSRPortUniform CSRPortViews CSRPortGuardMasks CSRPortIRQFields.
Module RFJointRoster.
Import RFJointCatalog.
Inductive key :=
 | Plain (p:CSRPortPlainRead.CSRPortPlainRead.port)
 | Uniform (p:CSRPortUniform.CSRPortUniform.port)
 | Id (p:RFJointIdentity.ident)
 | Masked (p:RFJointEight.port).
Definition address k := match k with
 | Plain p=>from_nat 12 (CSRPortPlainRead.CSRPortPlainRead.number p)
 | Uniform p=>CSRPortUniform.CSRPortUniform.addr p
 | Id p=>RFJointIdentity.address p
 | Masked p=>RFJointEight.addr p end.
Definition ports:=[::
Plain CSRPortPlainRead.CSRPortPlainRead.MScratch;
Plain CSRPortPlainRead.CSRPortPlainRead.SScratch;
Plain CSRPortPlainRead.CSRPortPlainRead.Config0;
Plain CSRPortPlainRead.CSRPortPlainRead.Config1;
Plain CSRPortPlainRead.CSRPortPlainRead.Addr3;
Plain CSRPortPlainRead.CSRPortPlainRead.Addr2;
Plain CSRPortPlainRead.CSRPortPlainRead.Addr1;
Plain CSRPortPlainRead.CSRPortPlainRead.Addr0;
Plain CSRPortPlainRead.CSRPortPlainRead.Config3;
Plain CSRPortPlainRead.CSRPortPlainRead.Config2;
Plain CSRPortPlainRead.CSRPortPlainRead.STVec;
Plain CSRPortPlainRead.CSRPortPlainRead.SCounterEn;
Uniform CSRPortUniform.CSRPortUniform.USatp;
Uniform CSRPortUniform.CSRPortUniform.USepc;
Uniform CSRPortUniform.CSRPortUniform.UScause;
Uniform CSRPortUniform.CSRPortUniform.UMcause;
Uniform CSRPortUniform.CSRPortUniform.UMcounteren;
Uniform CSRPortUniform.CSRPortUniform.UMideleg;
Uniform CSRPortUniform.CSRPortUniform.UMedeleg;
Uniform CSRPortUniform.CSRPortUniform.UMstatus;
Uniform CSRPortUniform.CSRPortUniform.UStval;
Uniform CSRPortUniform.CSRPortUniform.UMtval;
Id RFJointIdentity.Vendor;
Id RFJointIdentity.Architecture;
Id RFJointIdentity.Implementation;
Id RFJointIdentity.Hart;
Masked (RFJointEight.View CSRPortViews.CSRPortViews.Sstatus);
Masked (RFJointEight.View CSRPortViews.CSRPortViews.Sie);
Masked (RFJointEight.Trap CSRPortGuardMasks.CSRPortGuardMasks.EPC);
Masked (RFJointEight.Trap CSRPortGuardMasks.CSRPortGuardMasks.VEC);
Masked (RFJointEight.IRQ CSRPortIRQFields.CSRPortIRQFields.ISA);
Masked (RFJointEight.IRQ CSRPortIRQFields.CSRPortIRQFields.MIE);
Masked (RFJointEight.IRQ CSRPortIRQFields.CSRPortIRQFields.SIP);
Masked (RFJointEight.IRQ CSRPortIRQFields.CSRPortIRQFields.MIP)].
Lemma unique : uniq (map address ports).
Proof. vm_compute;reflexivity. Qed.
Lemma complete : all (fun a=>a \in map address ports) checked.
Proof. vm_compute;reflexivity. Qed.
Lemma select a:(a \in checked) -> exists k,a=address k.
Proof.
 move=> H. have Hit:=elimT allP complete a H.
 move:Hit. generalize ports.
 elim=>[|k ks IH] //=. rewrite inE. move/orP=>[/eqP E|T].
 - by exists k.
 - exact (IH T).
Qed.
Print Assumptions select.
End RFJointRoster.
