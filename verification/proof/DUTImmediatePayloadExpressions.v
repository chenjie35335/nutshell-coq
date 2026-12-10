From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
Module DUTImmediatePayloadExpressions.
Definition word_50189 (instruction:bits) : bits := (extract 3 2 instruction).
Lemma size_word_50189 instruction : size (word_50189 instruction) = 2.
Proof.
 unfold word_50189. rewrite size_extract. reflexivity.
Qed.
Definition word_50188 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50188 instruction : size (word_50188 instruction) = 1.
Proof.
 unfold word_50188. rewrite size_extract. reflexivity.
Qed.
Definition word_50187 (instruction:bits) : bits := (cat (word_50188 instruction) (word_50189 instruction)).
Lemma size_word_50187 instruction : size (word_50187 instruction) = 3.
Proof.
 unfold word_50187. rewrite size_cat ?size_word_50188 ?size_word_50189. reflexivity.
Qed.
Definition word_50190 (instruction:bits) : bits := (extract 6 4 instruction).
Lemma size_word_50190 instruction : size (word_50190 instruction) = 3.
Proof.
 unfold word_50190. rewrite size_extract. reflexivity.
Qed.
Definition word_50186 (instruction:bits) : bits := (cat ([:: false; false]) (word_50190 instruction)).
Lemma size_word_50186 instruction : size (word_50186 instruction) = 5.
Proof.
 unfold word_50186. rewrite size_cat ?size_word_50190. reflexivity.
Qed.
Definition word_50185 (instruction:bits) : bits := (cat (word_50186 instruction) (word_50187 instruction)).
Lemma size_word_50185 instruction : size (word_50185 instruction) = 8.
Proof.
 unfold word_50185. rewrite size_cat ?size_word_50186 ?size_word_50187. reflexivity.
Qed.
Definition word_50075 (instruction:bits) : bits := (cat (word_50185 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50075 instruction : size (word_50075 instruction) = 64.
Proof.
 unfold word_50075. rewrite size_cat ?size_word_50185. reflexivity.
Qed.
Definition word_50183 (instruction:bits) : bits := (extract 4 2 instruction).
Lemma size_word_50183 instruction : size (word_50183 instruction) = 3.
Proof.
 unfold word_50183. rewrite size_extract. reflexivity.
Qed.
Definition word_50182 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50182 instruction : size (word_50182 instruction) = 1.
Proof.
 unfold word_50182. rewrite size_extract. reflexivity.
Qed.
Definition word_50181 (instruction:bits) : bits := (cat (word_50182 instruction) (word_50183 instruction)).
Lemma size_word_50181 instruction : size (word_50181 instruction) = 4.
Proof.
 unfold word_50181. rewrite size_cat ?size_word_50182 ?size_word_50183. reflexivity.
Qed.
Definition word_50184 (instruction:bits) : bits := (extract 6 5 instruction).
Lemma size_word_50184 instruction : size (word_50184 instruction) = 2.
Proof.
 unfold word_50184. rewrite size_extract. reflexivity.
Qed.
Definition word_50180 (instruction:bits) : bits := (cat ([:: false; false; false]) (word_50184 instruction)).
Lemma size_word_50180 instruction : size (word_50180 instruction) = 5.
Proof.
 unfold word_50180. rewrite size_cat ?size_word_50184. reflexivity.
Qed.
Definition word_50179 (instruction:bits) : bits := (cat (word_50180 instruction) (word_50181 instruction)).
Lemma size_word_50179 instruction : size (word_50179 instruction) = 9.
Proof.
 unfold word_50179. rewrite size_cat ?size_word_50180 ?size_word_50181. reflexivity.
Qed.
Definition word_50073 (instruction:bits) : bits := (cat (word_50179 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50073 instruction : size (word_50073 instruction) = 64.
Proof.
 unfold word_50073. rewrite size_cat ?size_word_50179. reflexivity.
Qed.
Definition word_50178 (instruction:bits) : bits := (extract 8 7 instruction).
Lemma size_word_50178 instruction : size (word_50178 instruction) = 2.
Proof.
 unfold word_50178. rewrite size_extract. reflexivity.
Qed.
Definition word_50177 (instruction:bits) : bits := (extract 12 9 instruction).
Lemma size_word_50177 instruction : size (word_50177 instruction) = 4.
Proof.
 unfold word_50177. rewrite size_extract. reflexivity.
Qed.
Definition word_50176 (instruction:bits) : bits := (cat (word_50177 instruction) (word_50178 instruction)).
Lemma size_word_50176 instruction : size (word_50176 instruction) = 6.
Proof.
 unfold word_50176. rewrite size_cat ?size_word_50177 ?size_word_50178. reflexivity.
Qed.
Definition word_50175 (instruction:bits) : bits := (cat ([:: false; false]) (word_50176 instruction)).
Lemma size_word_50175 instruction : size (word_50175 instruction) = 8.
Proof.
 unfold word_50175. rewrite size_cat ?size_word_50176. reflexivity.
Qed.
Definition word_50071 (instruction:bits) : bits := (cat (word_50175 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50071 instruction : size (word_50071 instruction) = 64.
Proof.
 unfold word_50071. rewrite size_cat ?size_word_50175. reflexivity.
Qed.
Definition word_50174 (instruction:bits) : bits := (extract 9 7 instruction).
Lemma size_word_50174 instruction : size (word_50174 instruction) = 3.
Proof.
 unfold word_50174. rewrite size_extract. reflexivity.
Qed.
Definition word_50173 (instruction:bits) : bits := (extract 12 10 instruction).
Lemma size_word_50173 instruction : size (word_50173 instruction) = 3.
Proof.
 unfold word_50173. rewrite size_extract. reflexivity.
Qed.
Definition word_50172 (instruction:bits) : bits := (cat (word_50173 instruction) (word_50174 instruction)).
Lemma size_word_50172 instruction : size (word_50172 instruction) = 6.
Proof.
 unfold word_50172. rewrite size_cat ?size_word_50173 ?size_word_50174. reflexivity.
Qed.
Definition word_50171 (instruction:bits) : bits := (cat ([:: false; false; false]) (word_50172 instruction)).
Lemma size_word_50171 instruction : size (word_50171 instruction) = 9.
Proof.
 unfold word_50171. rewrite size_cat ?size_word_50172. reflexivity.
Qed.
Definition word_50069 (instruction:bits) : bits := (cat (word_50171 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50069 instruction : size (word_50069 instruction) = 64.
Proof.
 unfold word_50069. rewrite size_cat ?size_word_50171. reflexivity.
Qed.
Definition word_50169 (instruction:bits) : bits := (extract 5 5 instruction).
Lemma size_word_50169 instruction : size (word_50169 instruction) = 1.
Proof.
 unfold word_50169. rewrite size_extract. reflexivity.
Qed.
Definition word_50168 (instruction:bits) : bits := (extract 12 10 instruction).
Lemma size_word_50168 instruction : size (word_50168 instruction) = 3.
Proof.
 unfold word_50168. rewrite size_extract. reflexivity.
Qed.
Definition word_50167 (instruction:bits) : bits := (cat (word_50168 instruction) (word_50169 instruction)).
Lemma size_word_50167 instruction : size (word_50167 instruction) = 4.
Proof.
 unfold word_50167. rewrite size_cat ?size_word_50168 ?size_word_50169. reflexivity.
Qed.
Definition word_50170 (instruction:bits) : bits := (extract 6 6 instruction).
Lemma size_word_50170 instruction : size (word_50170 instruction) = 1.
Proof.
 unfold word_50170. rewrite size_extract. reflexivity.
Qed.
Definition word_50166 (instruction:bits) : bits := (cat ([:: false; false]) (word_50170 instruction)).
Lemma size_word_50166 instruction : size (word_50166 instruction) = 3.
Proof.
 unfold word_50166. rewrite size_cat ?size_word_50170. reflexivity.
Qed.
Definition word_50165 (instruction:bits) : bits := (cat (word_50166 instruction) (word_50167 instruction)).
Lemma size_word_50165 instruction : size (word_50165 instruction) = 7.
Proof.
 unfold word_50165. rewrite size_cat ?size_word_50166 ?size_word_50167. reflexivity.
Qed.
Definition word_50067 (instruction:bits) : bits := (cat (word_50165 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50067 instruction : size (word_50067 instruction) = 64.
Proof.
 unfold word_50067. rewrite size_cat ?size_word_50165. reflexivity.
Qed.
Definition word_50164 (instruction:bits) : bits := (extract 6 5 instruction).
Lemma size_word_50164 instruction : size (word_50164 instruction) = 2.
Proof.
 unfold word_50164. rewrite size_extract. reflexivity.
Qed.
Definition word_50163 (instruction:bits) : bits := (extract 12 10 instruction).
Lemma size_word_50163 instruction : size (word_50163 instruction) = 3.
Proof.
 unfold word_50163. rewrite size_extract. reflexivity.
Qed.
Definition word_50162 (instruction:bits) : bits := (cat (word_50163 instruction) (word_50164 instruction)).
Lemma size_word_50162 instruction : size (word_50162 instruction) = 5.
Proof.
 unfold word_50162. rewrite size_cat ?size_word_50163 ?size_word_50164. reflexivity.
Qed.
Definition word_50161 (instruction:bits) : bits := (cat ([:: false; false; false]) (word_50162 instruction)).
Lemma size_word_50161 instruction : size (word_50161 instruction) = 8.
Proof.
 unfold word_50161. rewrite size_cat ?size_word_50162. reflexivity.
Qed.
Definition word_50065 (instruction:bits) : bits := (cat (word_50161 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50065 instruction : size (word_50065 instruction) = 64.
Proof.
 unfold word_50065. rewrite size_cat ?size_word_50161. reflexivity.
Qed.
Definition word_50159 (instruction:bits) : bits := (extract 5 5 instruction).
Lemma size_word_50159 instruction : size (word_50159 instruction) = 1.
Proof.
 unfold word_50159. rewrite size_extract. reflexivity.
Qed.
Definition word_50158 (instruction:bits) : bits := (extract 12 10 instruction).
Lemma size_word_50158 instruction : size (word_50158 instruction) = 3.
Proof.
 unfold word_50158. rewrite size_extract. reflexivity.
Qed.
Definition word_50157 (instruction:bits) : bits := (cat (word_50158 instruction) (word_50159 instruction)).
Lemma size_word_50157 instruction : size (word_50157 instruction) = 4.
Proof.
 unfold word_50157. rewrite size_cat ?size_word_50158 ?size_word_50159. reflexivity.
Qed.
Definition word_50160 (instruction:bits) : bits := (extract 6 6 instruction).
Lemma size_word_50160 instruction : size (word_50160 instruction) = 1.
Proof.
 unfold word_50160. rewrite size_extract. reflexivity.
Qed.
Definition word_50156 (instruction:bits) : bits := (cat ([:: false; false]) (word_50160 instruction)).
Lemma size_word_50156 instruction : size (word_50156 instruction) = 3.
Proof.
 unfold word_50156. rewrite size_cat ?size_word_50160. reflexivity.
Qed.
Definition word_50155 (instruction:bits) : bits := (cat (word_50156 instruction) (word_50157 instruction)).
Lemma size_word_50155 instruction : size (word_50155 instruction) = 7.
Proof.
 unfold word_50155. rewrite size_cat ?size_word_50156 ?size_word_50157. reflexivity.
Qed.
Definition word_50063 (instruction:bits) : bits := (cat (word_50155 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50063 instruction : size (word_50063 instruction) = 64.
Proof.
 unfold word_50063. rewrite size_cat ?size_word_50155. reflexivity.
Qed.
Definition word_50154 (instruction:bits) : bits := (extract 6 5 instruction).
Lemma size_word_50154 instruction : size (word_50154 instruction) = 2.
Proof.
 unfold word_50154. rewrite size_extract. reflexivity.
Qed.
Definition word_50153 (instruction:bits) : bits := (extract 12 10 instruction).
Lemma size_word_50153 instruction : size (word_50153 instruction) = 3.
Proof.
 unfold word_50153. rewrite size_extract. reflexivity.
Qed.
Definition word_50152 (instruction:bits) : bits := (cat (word_50153 instruction) (word_50154 instruction)).
Lemma size_word_50152 instruction : size (word_50152 instruction) = 5.
Proof.
 unfold word_50152. rewrite size_cat ?size_word_50153 ?size_word_50154. reflexivity.
Qed.
Definition word_50151 (instruction:bits) : bits := (cat ([:: false; false; false]) (word_50152 instruction)).
Lemma size_word_50151 instruction : size (word_50151 instruction) = 8.
Proof.
 unfold word_50151. rewrite size_cat ?size_word_50152. reflexivity.
Qed.
Definition word_50061 (instruction:bits) : bits := (cat (word_50151 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50061 instruction : size (word_50061 instruction) = 64.
Proof.
 unfold word_50061. rewrite size_cat ?size_word_50151. reflexivity.
Qed.
Definition word_50143 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50143 instruction : size (word_50143 instruction) = 1.
Proof.
 unfold word_50143. rewrite size_extract. reflexivity.
Qed.
Definition word_50142 (instruction:bits) : bits := (extract 8 8 instruction).
Lemma size_word_50142 instruction : size (word_50142 instruction) = 1.
Proof.
 unfold word_50142. rewrite size_extract. reflexivity.
Qed.
Definition word_50141 (instruction:bits) : bits := (cat (word_50142 instruction) (word_50143 instruction)).
Lemma size_word_50141 instruction : size (word_50141 instruction) = 2.
Proof.
 unfold word_50141. rewrite size_cat ?size_word_50142 ?size_word_50143. reflexivity.
Qed.
Definition word_50140 (instruction:bits) : bits := (extract 10 9 instruction).
Lemma size_word_50140 instruction : size (word_50140 instruction) = 2.
Proof.
 unfold word_50140. rewrite size_extract. reflexivity.
Qed.
Definition word_50139 (instruction:bits) : bits := (cat (word_50140 instruction) (word_50141 instruction)).
Lemma size_word_50139 instruction : size (word_50139 instruction) = 4.
Proof.
 unfold word_50139. rewrite size_cat ?size_word_50140 ?size_word_50141. reflexivity.
Qed.
Definition word_50145 (instruction:bits) : bits := (extract 6 6 instruction).
Lemma size_word_50145 instruction : size (word_50145 instruction) = 1.
Proof.
 unfold word_50145. rewrite size_extract. reflexivity.
Qed.
Definition word_50144 (instruction:bits) : bits := (extract 7 7 instruction).
Lemma size_word_50144 instruction : size (word_50144 instruction) = 1.
Proof.
 unfold word_50144. rewrite size_extract. reflexivity.
Qed.
Definition word_50138 (instruction:bits) : bits := (cat (word_50144 instruction) (word_50145 instruction)).
Lemma size_word_50138 instruction : size (word_50138 instruction) = 2.
Proof.
 unfold word_50138. rewrite size_cat ?size_word_50144 ?size_word_50145. reflexivity.
Qed.
Definition word_50137 (instruction:bits) : bits := (cat (word_50138 instruction) (word_50139 instruction)).
Lemma size_word_50137 instruction : size (word_50137 instruction) = 6.
Proof.
 unfold word_50137. rewrite size_cat ?size_word_50138 ?size_word_50139. reflexivity.
Qed.
Definition word_50149 (instruction:bits) : bits := (extract 2 2 instruction).
Lemma size_word_50149 instruction : size (word_50149 instruction) = 1.
Proof.
 unfold word_50149. rewrite size_extract. reflexivity.
Qed.
Definition word_50148 (instruction:bits) : bits := (extract 11 11 instruction).
Lemma size_word_50148 instruction : size (word_50148 instruction) = 1.
Proof.
 unfold word_50148. rewrite size_extract. reflexivity.
Qed.
Definition word_50147 (instruction:bits) : bits := (cat (word_50148 instruction) (word_50149 instruction)).
Lemma size_word_50147 instruction : size (word_50147 instruction) = 2.
Proof.
 unfold word_50147. rewrite size_cat ?size_word_50148 ?size_word_50149. reflexivity.
Qed.
Definition word_50150 (instruction:bits) : bits := (extract 5 3 instruction).
Lemma size_word_50150 instruction : size (word_50150 instruction) = 3.
Proof.
 unfold word_50150. rewrite size_extract. reflexivity.
Qed.
Definition word_50146 (instruction:bits) : bits := (cat ([:: false]) (word_50150 instruction)).
Lemma size_word_50146 instruction : size (word_50146 instruction) = 4.
Proof.
 unfold word_50146. rewrite size_cat ?size_word_50150. reflexivity.
Qed.
Definition word_50136 (instruction:bits) : bits := (cat (word_50146 instruction) (word_50147 instruction)).
Lemma size_word_50136 instruction : size (word_50136 instruction) = 6.
Proof.
 unfold word_50136. rewrite size_cat ?size_word_50146 ?size_word_50147. reflexivity.
Qed.
Definition word_50132 (instruction:bits) : bits := (cat (word_50136 instruction) (word_50137 instruction)).
Lemma size_word_50132 instruction : size (word_50132 instruction) = 12.
Proof.
 unfold word_50132. rewrite size_cat ?size_word_50136 ?size_word_50137. reflexivity.
Qed.
Definition word_50135 (instruction:bits) : bits := (extract 11 11 (word_50132 instruction)).
Lemma size_word_50135 instruction : size (word_50135 instruction) = 1.
Proof.
 unfold word_50135. rewrite size_extract. reflexivity.
Qed.
Definition word_50134 (instruction:bits) : bits := (extract 0 0 (word_50135 instruction)).
Lemma size_word_50134 instruction : size (word_50134 instruction) = 1.
Proof.
 unfold word_50134. rewrite size_extract. reflexivity.
Qed.
Definition word_50133 (instruction:bits) : bits := (if ~~is_zero (word_50134 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50133 instruction : size (word_50133 instruction) = 52.
Proof.
 unfold word_50133. destruct (~~is_zero (word_50134 instruction)); reflexivity.
Qed.
Definition word_50059 (instruction:bits) : bits := (cat (word_50132 instruction) (word_50133 instruction)).
Lemma size_word_50059 instruction : size (word_50059 instruction) = 64.
Proof.
 unfold word_50059. rewrite size_cat ?size_word_50132 ?size_word_50133. reflexivity.
Qed.
Definition word_50128 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50128 instruction : size (word_50128 instruction) = 1.
Proof.
 unfold word_50128. rewrite size_extract. reflexivity.
Qed.
Definition word_50127 (instruction:bits) : bits := (extract 6 5 instruction).
Lemma size_word_50127 instruction : size (word_50127 instruction) = 2.
Proof.
 unfold word_50127. rewrite size_extract. reflexivity.
Qed.
Definition word_50126 (instruction:bits) : bits := (cat (word_50127 instruction) (word_50128 instruction)).
Lemma size_word_50126 instruction : size (word_50126 instruction) = 3.
Proof.
 unfold word_50126. rewrite size_cat ?size_word_50127 ?size_word_50128. reflexivity.
Qed.
Definition word_50125 (instruction:bits) : bits := (extract 2 2 instruction).
Lemma size_word_50125 instruction : size (word_50125 instruction) = 1.
Proof.
 unfold word_50125. rewrite size_extract. reflexivity.
Qed.
Definition word_50124 (instruction:bits) : bits := (cat (word_50125 instruction) (word_50126 instruction)).
Lemma size_word_50124 instruction : size (word_50124 instruction) = 4.
Proof.
 unfold word_50124. rewrite size_cat ?size_word_50125 ?size_word_50126. reflexivity.
Qed.
Definition word_50131 (instruction:bits) : bits := (extract 11 10 instruction).
Lemma size_word_50131 instruction : size (word_50131 instruction) = 2.
Proof.
 unfold word_50131. rewrite size_extract. reflexivity.
Qed.
Definition word_50130 (instruction:bits) : bits := (extract 4 3 instruction).
Lemma size_word_50130 instruction : size (word_50130 instruction) = 2.
Proof.
 unfold word_50130. rewrite size_extract. reflexivity.
Qed.
Definition word_50129 (instruction:bits) : bits := (cat (word_50130 instruction) (word_50131 instruction)).
Lemma size_word_50129 instruction : size (word_50129 instruction) = 4.
Proof.
 unfold word_50129. rewrite size_cat ?size_word_50130 ?size_word_50131. reflexivity.
Qed.
Definition word_50123 (instruction:bits) : bits := (cat ([:: false]) (word_50129 instruction)).
Lemma size_word_50123 instruction : size (word_50123 instruction) = 5.
Proof.
 unfold word_50123. rewrite size_cat ?size_word_50129. reflexivity.
Qed.
Definition word_50119 (instruction:bits) : bits := (cat (word_50123 instruction) (word_50124 instruction)).
Lemma size_word_50119 instruction : size (word_50119 instruction) = 9.
Proof.
 unfold word_50119. rewrite size_cat ?size_word_50123 ?size_word_50124. reflexivity.
Qed.
Definition word_50122 (instruction:bits) : bits := (extract 8 8 (word_50119 instruction)).
Lemma size_word_50122 instruction : size (word_50122 instruction) = 1.
Proof.
 unfold word_50122. rewrite size_extract. reflexivity.
Qed.
Definition word_50121 (instruction:bits) : bits := (extract 0 0 (word_50122 instruction)).
Lemma size_word_50121 instruction : size (word_50121 instruction) = 1.
Proof.
 unfold word_50121. rewrite size_extract. reflexivity.
Qed.
Definition word_50120 (instruction:bits) : bits := (if ~~is_zero (word_50121 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50120 instruction : size (word_50120 instruction) = 55.
Proof.
 unfold word_50120. destruct (~~is_zero (word_50121 instruction)); reflexivity.
Qed.
Definition word_50057 (instruction:bits) : bits := (cat (word_50119 instruction) (word_50120 instruction)).
Lemma size_word_50057 instruction : size (word_50057 instruction) = 64.
Proof.
 unfold word_50057. rewrite size_cat ?size_word_50119 ?size_word_50120. reflexivity.
Qed.
Definition word_50118 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50118 instruction : size (word_50118 instruction) = 1.
Proof.
 unfold word_50118. rewrite size_extract. reflexivity.
Qed.
Definition word_50117 (instruction:bits) : bits := (extract 6 2 instruction).
Lemma size_word_50117 instruction : size (word_50117 instruction) = 5.
Proof.
 unfold word_50117. rewrite size_extract. reflexivity.
Qed.
Definition word_50113 (instruction:bits) : bits := (cat (word_50117 instruction) (word_50118 instruction)).
Lemma size_word_50113 instruction : size (word_50113 instruction) = 6.
Proof.
 unfold word_50113. rewrite size_cat ?size_word_50117 ?size_word_50118. reflexivity.
Qed.
Definition word_50116 (instruction:bits) : bits := (extract 5 5 (word_50113 instruction)).
Lemma size_word_50116 instruction : size (word_50116 instruction) = 1.
Proof.
 unfold word_50116. rewrite size_extract. reflexivity.
Qed.
Definition word_50115 (instruction:bits) : bits := (extract 0 0 (word_50116 instruction)).
Lemma size_word_50115 instruction : size (word_50115 instruction) = 1.
Proof.
 unfold word_50115. rewrite size_extract. reflexivity.
Qed.
Definition word_50114 (instruction:bits) : bits := (if ~~is_zero (word_50115 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50114 instruction : size (word_50114 instruction) = 58.
Proof.
 unfold word_50114. destruct (~~is_zero (word_50115 instruction)); reflexivity.
Qed.
Definition word_50055 (instruction:bits) : bits := (cat (word_50113 instruction) (word_50114 instruction)).
Lemma size_word_50055 instruction : size (word_50055 instruction) = 64.
Proof.
 unfold word_50055. rewrite size_cat ?size_word_50113 ?size_word_50114. reflexivity.
Qed.
Definition word_50112 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50112 instruction : size (word_50112 instruction) = 1.
Proof.
 unfold word_50112. rewrite size_extract. reflexivity.
Qed.
Definition word_50111 (instruction:bits) : bits := (extract 6 2 instruction).
Lemma size_word_50111 instruction : size (word_50111 instruction) = 5.
Proof.
 unfold word_50111. rewrite size_extract. reflexivity.
Qed.
Definition word_50110 (instruction:bits) : bits := (cat (word_50111 instruction) (word_50112 instruction)).
Lemma size_word_50110 instruction : size (word_50110 instruction) = 6.
Proof.
 unfold word_50110. rewrite size_cat ?size_word_50111 ?size_word_50112. reflexivity.
Qed.
Definition word_50106 (instruction:bits) : bits := (cat ([:: false; false; false; false; false; false; false; false; false; false; false; false]) (word_50110 instruction)).
Lemma size_word_50106 instruction : size (word_50106 instruction) = 18.
Proof.
 unfold word_50106. rewrite size_cat ?size_word_50110. reflexivity.
Qed.
Definition word_50109 (instruction:bits) : bits := (extract 17 17 (word_50106 instruction)).
Lemma size_word_50109 instruction : size (word_50109 instruction) = 1.
Proof.
 unfold word_50109. rewrite size_extract. reflexivity.
Qed.
Definition word_50108 (instruction:bits) : bits := (extract 0 0 (word_50109 instruction)).
Lemma size_word_50108 instruction : size (word_50108 instruction) = 1.
Proof.
 unfold word_50108. rewrite size_extract. reflexivity.
Qed.
Definition word_50107 (instruction:bits) : bits := (if ~~is_zero (word_50108 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50107 instruction : size (word_50107 instruction) = 46.
Proof.
 unfold word_50107. destruct (~~is_zero (word_50108 instruction)); reflexivity.
Qed.
Definition word_50053 (instruction:bits) : bits := (cat (word_50106 instruction) (word_50107 instruction)).
Lemma size_word_50053 instruction : size (word_50053 instruction) = 64.
Proof.
 unfold word_50053. rewrite size_cat ?size_word_50106 ?size_word_50107. reflexivity.
Qed.
Definition word_50105 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50105 instruction : size (word_50105 instruction) = 1.
Proof.
 unfold word_50105. rewrite size_extract. reflexivity.
Qed.
Definition word_50104 (instruction:bits) : bits := (extract 6 2 instruction).
Lemma size_word_50104 instruction : size (word_50104 instruction) = 5.
Proof.
 unfold word_50104. rewrite size_extract. reflexivity.
Qed.
Definition word_50100 (instruction:bits) : bits := (cat (word_50104 instruction) (word_50105 instruction)).
Lemma size_word_50100 instruction : size (word_50100 instruction) = 6.
Proof.
 unfold word_50100. rewrite size_cat ?size_word_50104 ?size_word_50105. reflexivity.
Qed.
Definition word_50103 (instruction:bits) : bits := (extract 5 5 (word_50100 instruction)).
Lemma size_word_50103 instruction : size (word_50103 instruction) = 1.
Proof.
 unfold word_50103. rewrite size_extract. reflexivity.
Qed.
Definition word_50102 (instruction:bits) : bits := (extract 0 0 (word_50103 instruction)).
Lemma size_word_50102 instruction : size (word_50102 instruction) = 1.
Proof.
 unfold word_50102. rewrite size_extract. reflexivity.
Qed.
Definition word_50101 (instruction:bits) : bits := (if ~~is_zero (word_50102 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50101 instruction : size (word_50101 instruction) = 58.
Proof.
 unfold word_50101. destruct (~~is_zero (word_50102 instruction)); reflexivity.
Qed.
Definition word_50051 (instruction:bits) : bits := (cat (word_50100 instruction) (word_50101 instruction)).
Lemma size_word_50051 instruction : size (word_50051 instruction) = 64.
Proof.
 unfold word_50051. rewrite size_cat ?size_word_50100 ?size_word_50101. reflexivity.
Qed.
Definition word_50096 (instruction:bits) : bits := (extract 12 12 instruction).
Lemma size_word_50096 instruction : size (word_50096 instruction) = 1.
Proof.
 unfold word_50096. rewrite size_extract. reflexivity.
Qed.
Definition word_50095 (instruction:bits) : bits := (extract 4 3 instruction).
Lemma size_word_50095 instruction : size (word_50095 instruction) = 2.
Proof.
 unfold word_50095. rewrite size_extract. reflexivity.
Qed.
Definition word_50094 (instruction:bits) : bits := (cat (word_50095 instruction) (word_50096 instruction)).
Lemma size_word_50094 instruction : size (word_50094 instruction) = 3.
Proof.
 unfold word_50094. rewrite size_cat ?size_word_50095 ?size_word_50096. reflexivity.
Qed.
Definition word_50093 (instruction:bits) : bits := (extract 5 5 instruction).
Lemma size_word_50093 instruction : size (word_50093 instruction) = 1.
Proof.
 unfold word_50093. rewrite size_extract. reflexivity.
Qed.
Definition word_50092 (instruction:bits) : bits := (cat (word_50093 instruction) (word_50094 instruction)).
Lemma size_word_50092 instruction : size (word_50092 instruction) = 4.
Proof.
 unfold word_50092. rewrite size_cat ?size_word_50093 ?size_word_50094. reflexivity.
Qed.
Definition word_50099 (instruction:bits) : bits := (extract 2 2 instruction).
Lemma size_word_50099 instruction : size (word_50099 instruction) = 1.
Proof.
 unfold word_50099. rewrite size_extract. reflexivity.
Qed.
Definition word_50098 (instruction:bits) : bits := (extract 6 6 instruction).
Lemma size_word_50098 instruction : size (word_50098 instruction) = 1.
Proof.
 unfold word_50098. rewrite size_extract. reflexivity.
Qed.
Definition word_50097 (instruction:bits) : bits := (cat (word_50098 instruction) (word_50099 instruction)).
Lemma size_word_50097 instruction : size (word_50097 instruction) = 2.
Proof.
 unfold word_50097. rewrite size_cat ?size_word_50098 ?size_word_50099. reflexivity.
Qed.
Definition word_50091 (instruction:bits) : bits := (cat ([:: false; false; false; false]) (word_50097 instruction)).
Lemma size_word_50091 instruction : size (word_50091 instruction) = 6.
Proof.
 unfold word_50091. rewrite size_cat ?size_word_50097. reflexivity.
Qed.
Definition word_50087 (instruction:bits) : bits := (cat (word_50091 instruction) (word_50092 instruction)).
Lemma size_word_50087 instruction : size (word_50087 instruction) = 10.
Proof.
 unfold word_50087. rewrite size_cat ?size_word_50091 ?size_word_50092. reflexivity.
Qed.
Definition word_50090 (instruction:bits) : bits := (extract 9 9 (word_50087 instruction)).
Lemma size_word_50090 instruction : size (word_50090 instruction) = 1.
Proof.
 unfold word_50090. rewrite size_extract. reflexivity.
Qed.
Definition word_50089 (instruction:bits) : bits := (extract 0 0 (word_50090 instruction)).
Lemma size_word_50089 instruction : size (word_50089 instruction) = 1.
Proof.
 unfold word_50089. rewrite size_extract. reflexivity.
Qed.
Definition word_50088 (instruction:bits) : bits := (if ~~is_zero (word_50089 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50088 instruction : size (word_50088 instruction) = 54.
Proof.
 unfold word_50088. destruct (~~is_zero (word_50089 instruction)); reflexivity.
Qed.
Definition word_50049 (instruction:bits) : bits := (cat (word_50087 instruction) (word_50088 instruction)).
Lemma size_word_50049 instruction : size (word_50049 instruction) = 64.
Proof.
 unfold word_50049. rewrite size_cat ?size_word_50087 ?size_word_50088. reflexivity.
Qed.
Definition word_50085 (instruction:bits) : bits := (extract 10 7 instruction).
Lemma size_word_50085 instruction : size (word_50085 instruction) = 4.
Proof.
 unfold word_50085. rewrite size_extract. reflexivity.
Qed.
Definition word_50084 (instruction:bits) : bits := (extract 12 11 instruction).
Lemma size_word_50084 instruction : size (word_50084 instruction) = 2.
Proof.
 unfold word_50084. rewrite size_extract. reflexivity.
Qed.
Definition word_50083 (instruction:bits) : bits := (cat (word_50084 instruction) (word_50085 instruction)).
Lemma size_word_50083 instruction : size (word_50083 instruction) = 6.
Proof.
 unfold word_50083. rewrite size_cat ?size_word_50084 ?size_word_50085. reflexivity.
Qed.
Definition word_50082 (instruction:bits) : bits := (extract 5 5 instruction).
Lemma size_word_50082 instruction : size (word_50082 instruction) = 1.
Proof.
 unfold word_50082. rewrite size_extract. reflexivity.
Qed.
Definition word_50081 (instruction:bits) : bits := (cat (word_50082 instruction) (word_50083 instruction)).
Lemma size_word_50081 instruction : size (word_50081 instruction) = 7.
Proof.
 unfold word_50081. rewrite size_cat ?size_word_50082 ?size_word_50083. reflexivity.
Qed.
Definition word_50086 (instruction:bits) : bits := (extract 6 6 instruction).
Lemma size_word_50086 instruction : size (word_50086 instruction) = 1.
Proof.
 unfold word_50086. rewrite size_extract. reflexivity.
Qed.
Definition word_50080 (instruction:bits) : bits := (cat ([:: false; false]) (word_50086 instruction)).
Lemma size_word_50080 instruction : size (word_50080 instruction) = 3.
Proof.
 unfold word_50080. rewrite size_cat ?size_word_50086. reflexivity.
Qed.
Definition word_50079 (instruction:bits) : bits := (cat (word_50080 instruction) (word_50081 instruction)).
Lemma size_word_50079 instruction : size (word_50079 instruction) = 10.
Proof.
 unfold word_50079. rewrite size_cat ?size_word_50080 ?size_word_50081. reflexivity.
Qed.
Definition word_50047 (instruction:bits) : bits := (cat (word_50079 instruction) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50047 instruction : size (word_50047 instruction) = 64.
Proof.
 unfold word_50047. rewrite size_cat ?size_word_50079. reflexivity.
Qed.
Definition word_50252 (instruction:bits) : bits := (extract 31 20 instruction).
Lemma size_word_50252 instruction : size (word_50252 instruction) = 12.
Proof.
 unfold word_50252. rewrite size_extract. reflexivity.
Qed.
Definition word_50255 (instruction:bits) : bits := (extract 11 11 (word_50252 instruction)).
Lemma size_word_50255 instruction : size (word_50255 instruction) = 1.
Proof.
 unfold word_50255. rewrite size_extract. reflexivity.
Qed.
Definition word_50254 (instruction:bits) : bits := (extract 0 0 (word_50255 instruction)).
Lemma size_word_50254 instruction : size (word_50254 instruction) = 1.
Proof.
 unfold word_50254. rewrite size_extract. reflexivity.
Qed.
Definition word_50253 (instruction:bits) : bits := (if ~~is_zero (word_50254 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50253 instruction : size (word_50253 instruction) = 52.
Proof.
 unfold word_50253. destruct (~~is_zero (word_50254 instruction)); reflexivity.
Qed.
Definition word_50211 (instruction:bits) : bits := (cat (word_50252 instruction) (word_50253 instruction)).
Lemma size_word_50211 instruction : size (word_50211 instruction) = 64.
Proof.
 unfold word_50211. rewrite size_cat ?size_word_50252 ?size_word_50253. reflexivity.
Qed.
Definition word_50251 (instruction:bits) : bits := (extract 31 25 instruction).
Lemma size_word_50251 instruction : size (word_50251 instruction) = 7.
Proof.
 unfold word_50251. rewrite size_extract. reflexivity.
Qed.
Definition word_50250 (instruction:bits) : bits := (extract 11 7 instruction).
Lemma size_word_50250 instruction : size (word_50250 instruction) = 5.
Proof.
 unfold word_50250. rewrite size_extract. reflexivity.
Qed.
Definition word_50246 (instruction:bits) : bits := (cat (word_50250 instruction) (word_50251 instruction)).
Lemma size_word_50246 instruction : size (word_50246 instruction) = 12.
Proof.
 unfold word_50246. rewrite size_cat ?size_word_50250 ?size_word_50251. reflexivity.
Qed.
Definition word_50249 (instruction:bits) : bits := (extract 11 11 (word_50246 instruction)).
Lemma size_word_50249 instruction : size (word_50249 instruction) = 1.
Proof.
 unfold word_50249. rewrite size_extract. reflexivity.
Qed.
Definition word_50248 (instruction:bits) : bits := (extract 0 0 (word_50249 instruction)).
Lemma size_word_50248 instruction : size (word_50248 instruction) = 1.
Proof.
 unfold word_50248. rewrite size_extract. reflexivity.
Qed.
Definition word_50247 (instruction:bits) : bits := (if ~~is_zero (word_50248 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50247 instruction : size (word_50247 instruction) = 52.
Proof.
 unfold word_50247. destruct (~~is_zero (word_50248 instruction)); reflexivity.
Qed.
Definition word_50209 (instruction:bits) : bits := (cat (word_50246 instruction) (word_50247 instruction)).
Lemma size_word_50209 instruction : size (word_50209 instruction) = 64.
Proof.
 unfold word_50209. rewrite size_cat ?size_word_50246 ?size_word_50247. reflexivity.
Qed.
Definition word_50245 (instruction:bits) : bits := (extract 31 25 instruction).
Lemma size_word_50245 instruction : size (word_50245 instruction) = 7.
Proof.
 unfold word_50245. rewrite size_extract. reflexivity.
Qed.
Definition word_50244 (instruction:bits) : bits := (extract 11 7 instruction).
Lemma size_word_50244 instruction : size (word_50244 instruction) = 5.
Proof.
 unfold word_50244. rewrite size_extract. reflexivity.
Qed.
Definition word_50240 (instruction:bits) : bits := (cat (word_50244 instruction) (word_50245 instruction)).
Lemma size_word_50240 instruction : size (word_50240 instruction) = 12.
Proof.
 unfold word_50240. rewrite size_cat ?size_word_50244 ?size_word_50245. reflexivity.
Qed.
Definition word_50243 (instruction:bits) : bits := (extract 11 11 (word_50240 instruction)).
Lemma size_word_50243 instruction : size (word_50243 instruction) = 1.
Proof.
 unfold word_50243. rewrite size_extract. reflexivity.
Qed.
Definition word_50242 (instruction:bits) : bits := (extract 0 0 (word_50243 instruction)).
Lemma size_word_50242 instruction : size (word_50242 instruction) = 1.
Proof.
 unfold word_50242. rewrite size_extract. reflexivity.
Qed.
Definition word_50241 (instruction:bits) : bits := (if ~~is_zero (word_50242 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50241 instruction : size (word_50241 instruction) = 52.
Proof.
 unfold word_50241. destruct (~~is_zero (word_50242 instruction)); reflexivity.
Qed.
Definition word_50207 (instruction:bits) : bits := (cat (word_50240 instruction) (word_50241 instruction)).
Lemma size_word_50207 instruction : size (word_50207 instruction) = 64.
Proof.
 unfold word_50207. rewrite size_cat ?size_word_50240 ?size_word_50241. reflexivity.
Qed.
Definition word_50238 (instruction:bits) : bits := (extract 31 31 instruction).
Lemma size_word_50238 instruction : size (word_50238 instruction) = 1.
Proof.
 unfold word_50238. rewrite size_extract. reflexivity.
Qed.
Definition word_50237 (instruction:bits) : bits := (extract 7 7 instruction).
Lemma size_word_50237 instruction : size (word_50237 instruction) = 1.
Proof.
 unfold word_50237. rewrite size_extract. reflexivity.
Qed.
Definition word_50236 (instruction:bits) : bits := (cat (word_50237 instruction) (word_50238 instruction)).
Lemma size_word_50236 instruction : size (word_50236 instruction) = 2.
Proof.
 unfold word_50236. rewrite size_cat ?size_word_50237 ?size_word_50238. reflexivity.
Qed.
Definition word_50235 (instruction:bits) : bits := (extract 30 25 instruction).
Lemma size_word_50235 instruction : size (word_50235 instruction) = 6.
Proof.
 unfold word_50235. rewrite size_extract. reflexivity.
Qed.
Definition word_50234 (instruction:bits) : bits := (cat (word_50235 instruction) (word_50236 instruction)).
Lemma size_word_50234 instruction : size (word_50234 instruction) = 8.
Proof.
 unfold word_50234. rewrite size_cat ?size_word_50235 ?size_word_50236. reflexivity.
Qed.
Definition word_50239 (instruction:bits) : bits := (extract 11 8 instruction).
Lemma size_word_50239 instruction : size (word_50239 instruction) = 4.
Proof.
 unfold word_50239. rewrite size_extract. reflexivity.
Qed.
Definition word_50233 (instruction:bits) : bits := (cat ([:: false]) (word_50239 instruction)).
Lemma size_word_50233 instruction : size (word_50233 instruction) = 5.
Proof.
 unfold word_50233. rewrite size_cat ?size_word_50239. reflexivity.
Qed.
Definition word_50229 (instruction:bits) : bits := (cat (word_50233 instruction) (word_50234 instruction)).
Lemma size_word_50229 instruction : size (word_50229 instruction) = 13.
Proof.
 unfold word_50229. rewrite size_cat ?size_word_50233 ?size_word_50234. reflexivity.
Qed.
Definition word_50232 (instruction:bits) : bits := (extract 12 12 (word_50229 instruction)).
Lemma size_word_50232 instruction : size (word_50232 instruction) = 1.
Proof.
 unfold word_50232. rewrite size_extract. reflexivity.
Qed.
Definition word_50231 (instruction:bits) : bits := (extract 0 0 (word_50232 instruction)).
Lemma size_word_50231 instruction : size (word_50231 instruction) = 1.
Proof.
 unfold word_50231. rewrite size_extract. reflexivity.
Qed.
Definition word_50230 (instruction:bits) : bits := (if ~~is_zero (word_50231 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50230 instruction : size (word_50230 instruction) = 51.
Proof.
 unfold word_50230. destruct (~~is_zero (word_50231 instruction)); reflexivity.
Qed.
Definition word_50205 (instruction:bits) : bits := (cat (word_50229 instruction) (word_50230 instruction)).
Lemma size_word_50205 instruction : size (word_50205 instruction) = 64.
Proof.
 unfold word_50205. rewrite size_cat ?size_word_50229 ?size_word_50230. reflexivity.
Qed.
Definition word_50228 (instruction:bits) : bits := (extract 31 12 instruction).
Lemma size_word_50228 instruction : size (word_50228 instruction) = 20.
Proof.
 unfold word_50228. rewrite size_extract. reflexivity.
Qed.
Definition word_50224 (instruction:bits) : bits := (cat ([:: false; false; false; false; false; false; false; false; false; false; false; false]) (word_50228 instruction)).
Lemma size_word_50224 instruction : size (word_50224 instruction) = 32.
Proof.
 unfold word_50224. rewrite size_cat ?size_word_50228. reflexivity.
Qed.
Definition word_50227 (instruction:bits) : bits := (extract 31 31 (word_50224 instruction)).
Lemma size_word_50227 instruction : size (word_50227 instruction) = 1.
Proof.
 unfold word_50227. rewrite size_extract. reflexivity.
Qed.
Definition word_50226 (instruction:bits) : bits := (extract 0 0 (word_50227 instruction)).
Lemma size_word_50226 instruction : size (word_50226 instruction) = 1.
Proof.
 unfold word_50226. rewrite size_extract. reflexivity.
Qed.
Definition word_50225 (instruction:bits) : bits := (if ~~is_zero (word_50226 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50225 instruction : size (word_50225 instruction) = 32.
Proof.
 unfold word_50225. destruct (~~is_zero (word_50226 instruction)); reflexivity.
Qed.
Definition word_50203 (instruction:bits) : bits := (cat (word_50224 instruction) (word_50225 instruction)).
Lemma size_word_50203 instruction : size (word_50203 instruction) = 64.
Proof.
 unfold word_50203. rewrite size_cat ?size_word_50224 ?size_word_50225. reflexivity.
Qed.
Definition word_50222 (instruction:bits) : bits := (extract 31 31 instruction).
Lemma size_word_50222 instruction : size (word_50222 instruction) = 1.
Proof.
 unfold word_50222. rewrite size_extract. reflexivity.
Qed.
Definition word_50221 (instruction:bits) : bits := (extract 19 12 instruction).
Lemma size_word_50221 instruction : size (word_50221 instruction) = 8.
Proof.
 unfold word_50221. rewrite size_extract. reflexivity.
Qed.
Definition word_50220 (instruction:bits) : bits := (cat (word_50221 instruction) (word_50222 instruction)).
Lemma size_word_50220 instruction : size (word_50220 instruction) = 9.
Proof.
 unfold word_50220. rewrite size_cat ?size_word_50221 ?size_word_50222. reflexivity.
Qed.
Definition word_50219 (instruction:bits) : bits := (extract 20 20 instruction).
Lemma size_word_50219 instruction : size (word_50219 instruction) = 1.
Proof.
 unfold word_50219. rewrite size_extract. reflexivity.
Qed.
Definition word_50218 (instruction:bits) : bits := (cat (word_50219 instruction) (word_50220 instruction)).
Lemma size_word_50218 instruction : size (word_50218 instruction) = 10.
Proof.
 unfold word_50218. rewrite size_cat ?size_word_50219 ?size_word_50220. reflexivity.
Qed.
Definition word_50223 (instruction:bits) : bits := (extract 30 21 instruction).
Lemma size_word_50223 instruction : size (word_50223 instruction) = 10.
Proof.
 unfold word_50223. rewrite size_extract. reflexivity.
Qed.
Definition word_50217 (instruction:bits) : bits := (cat ([:: false]) (word_50223 instruction)).
Lemma size_word_50217 instruction : size (word_50217 instruction) = 11.
Proof.
 unfold word_50217. rewrite size_cat ?size_word_50223. reflexivity.
Qed.
Definition word_50213 (instruction:bits) : bits := (cat (word_50217 instruction) (word_50218 instruction)).
Lemma size_word_50213 instruction : size (word_50213 instruction) = 21.
Proof.
 unfold word_50213. rewrite size_cat ?size_word_50217 ?size_word_50218. reflexivity.
Qed.
Definition word_50216 (instruction:bits) : bits := (extract 20 20 (word_50213 instruction)).
Lemma size_word_50216 instruction : size (word_50216 instruction) = 1.
Proof.
 unfold word_50216. rewrite size_extract. reflexivity.
Qed.
Definition word_50215 (instruction:bits) : bits := (extract 0 0 (word_50216 instruction)).
Lemma size_word_50215 instruction : size (word_50215 instruction) = 1.
Proof.
 unfold word_50215. rewrite size_extract. reflexivity.
Qed.
Definition word_50214 (instruction:bits) : bits := (if ~~is_zero (word_50215 instruction) then ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) else ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])).
Lemma size_word_50214 instruction : size (word_50214 instruction) = 43.
Proof.
 unfold word_50214. destruct (~~is_zero (word_50215 instruction)); reflexivity.
Qed.
Definition word_50201 (instruction:bits) : bits := (cat (word_50213 instruction) (word_50214 instruction)).
Lemma size_word_50201 instruction : size (word_50201 instruction) = 64.
Proof.
 unfold word_50201. rewrite size_cat ?size_word_50213 ?size_word_50214. reflexivity.
Qed.
End DUTImmediatePayloadExpressions.
