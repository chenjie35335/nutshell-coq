#!/usr/bin/env python3
"""Lazy field projection in 128-element proof-carrying blocks (no DUT replay)."""
from pathlib import Path
import argparse
p=argparse.ArgumentParser();p.add_argument('--index',type=int,default=2);p.add_argument('--todo',type=int,default=52854);p.add_argument('--known',type=int,default=6917);a=p.parse_args();n=f'{a.index:03d}'
out=['From Coq Require Import List ZArith.\nFrom mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.\nFrom simplssrlib Require Import Var.\nFrom NutProof Require Import IndexedCheckpoints.\n'+f'From NutProof.checkpoints Require Import NutCoreSegment{n}.\n']
for field,length in [('todo',a.todo),('known',a.known)]:
 stem=f'projected_{field}_{n}';count=(length+127)//128
 out += [f'Definition {stem}_rest_0 : seq VarOrder.T := view_{field} nut_segment_view_{n}.\n']
 for i in range(count):
  out += [f'Definition {stem}_rest_{i+1} := drop 128 {stem}_rest_{i}.\n',f'Definition {stem}_chunk_{i} := Eval lazy in take 128 {stem}_rest_{i}.\n',f'Lemma {stem}_head_{i} : take 128 {stem}_rest_{i}={stem}_chunk_{i}.\nProof. reflexivity. Qed.\n',f'Lemma {stem}_split_{i} : {stem}_rest_{i}={stem}_chunk_{i}++{stem}_rest_{i+1}.\nProof. rewrite -{stem}_head_{i}. exact(Logic.eq_sym(cat_take_drop 128 {stem}_rest_{i})). Qed.\n']
 out += [f'Lemma {stem}_end : {stem}_rest_{count}=[::].\nProof. reflexivity. Qed.\n',f'Definition {stem}_packed_{count} : seq VarOrder.T := [::].\n',f'Lemma {stem}_equal_{count} : {stem}_rest_{count}={stem}_packed_{count}.\nProof. exact {stem}_end. Qed.\n']
 for i in reversed(range(count)):
  out += [f'Definition {stem}_packed_{i} := {stem}_chunk_{i}++{stem}_packed_{i+1}.\n',f'Lemma {stem}_equal_{i} : {stem}_rest_{i}={stem}_packed_{i}.\nProof. rewrite {stem}_split_{i} {stem}_equal_{i+1}. reflexivity. Qed.\n']
 out += [f'Definition checkpoint_{field}_{n} := {stem}_packed_0.\n',f'Theorem checkpoint_{field}_{n}_correct : view_{field} nut_segment_view_{n}=checkpoint_{field}_{n}.\nProof. exact {stem}_equal_0. Qed.\n']
file=Path(__file__).resolve().parents[2]/f'verification/proof/checkpoints/NutCoreSegment{n}Lists.v';file.write_text(''.join(out));print(file)
