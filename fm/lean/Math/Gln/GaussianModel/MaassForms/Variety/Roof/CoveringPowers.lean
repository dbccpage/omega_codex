import Gln.GaussianModel.MaassForms.Variety.Cut.Subspaces
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {V U U' C P X X' W : Sys Ω} {j j' : ℕ} {η η' g p w w' : ℝ}

def Weighs (k : SubField Ω) (w : ℝ) (U C : Sys Ω) : Prop :=
  ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ, 0 ≤ Λ → w * (U * M).hull k Λ ≤ C.rank * (C * M).hull k Λ

theorem Weighs.mono (h : Weighs k w U C) (l : w' ≤ w) : Weighs k w' U C := fun M m Λ z =>
  (mul_le_mul_of_nonneg_right l (Sys.hull_nonneg z)).trans (h M m Λ z)

theorem weighs_of_nonpos (l : w ≤ 0) : Weighs k w U C :=
  Weighs.mono (fun _ _ _ z => by simpa using mul_nonneg C.rank_nonneg (Sys.hull_nonneg z)) l

theorem Weighs.mul_left (h : Weighs k w U C) (o : P.Over k ⊤) : Weighs k (P.rank * w) (P * U) (P * C) := fun M m Λ z => by
  rw [Sys.rank_mul, mul_comm P, mul_comm P]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h _ (o.mul m) Λ z) P.rank_nonneg

theorem Weighs.sup {D E A B : Ω.Sub Unit} (h : Weighs k w U (sys D A)) (h' : Weighs k w' U (sys E B)) (d : k D) (e : k E) (l : A ⊔ D ≤ B) :
    Weighs k (w + w') U (sys (D ⊔ E) A) := fun M m Λ z => by
  have n : k (D ⊔ E) := Class.sup _ d e
  grw [add_mul, h M m Λ z, h' M m Λ z]
  simp only [Sys.rank_sys]
  refine le_trans (add_le_add le_rfl ?_) (Sys.hull_mul_add_quot d n m z le_sup_left A)
  rw [Sys.excess_mul_hull_mul e m z, Sys.excess_mul_hull_mul n m z]
  exact div_le_div_of_nonneg_right (Sys.unnormalizedHull_mul_mono z le_sup_right l M) M.rank_nonneg

def Keeps (k : SubField Ω) (V : Sys Ω) (j : ℕ) (η w : ℝ) (U X : Sys Ω) : Prop := ∃ C, Sys.IsCut k V j η C X ∧ Weighs k (w * X.rank) U C

theorem isCut_mono (h : Sys.IsCut k V j η C X) (l : η ≤ η') : Sys.IsCut k V j η' C X :=
  let ⟨J, C, N, A, b, c, e⟩ := h
  ⟨J, C, N, A, b, c.mono (mul_le_mul_of_nonneg_right l (exc_nonneg ..)), e⟩

theorem Keeps.mono (h : Keeps k V j η w U X) (e : η ≤ η') (l : w' ≤ w) : Keeps k V j η' w' U X :=
  h.imp fun _ h => ⟨isCut_mono h.1 e, h.2.mono (mul_le_mul_of_nonneg_right l X.rank_nonneg)⟩

inductive Split (k : SubField Ω) (V : Sys Ω) (j j' : ℕ) (η g w : ℝ) (U X X' : Sys Ω) : Prop
  | mk (S T : Set Site) (J : Fin j → Ω.Sub Unit) (J' : Fin j' → Ω.Sub Unit) (N A N' A' G D : Ω.Sub Unit)
    (cs : S.Countable) (ct : T.Countable) (knife : Knife k V (Sum.elim J J')) (left : sys N A = X) (right : sys N' A' = X')
    (cut : IsCut k (Sum.elim J J') (η * (X * X').rank) D (N ⊓ N') (A ⊔ A')) (le : D ≤ G) (share : exc G A ≤ g * X.rank)
    (weighs : Weighs k (w * (X * X').rank) U (sys D (A ⊔ A')))
    (on : Disjoint S T ∧ On S N ∧ On S A ∧ On S G ∧ On (S ∪ T)ᶜ N' ∧ On (S ∪ T)ᶜ A')
    (near : ∀ l, On S (J l) ∧ Indep N (J l) ∧ Indep A (J l)) (far : ∀ l, On T (J' l))

theorem Split.keeps (h : Split k V j j' η g w U X X') : Keeps k V (j + j') η w U (X * X') := by
  obtain ⟨S, T, J, J', N, A, N', A', G, D, -, -, b, rfl, rfl, c, -, -, h, ⟨_, n, a, _, _, _⟩, -, -⟩ := h
  rw [sys_mul n a (by sites) (by sites)] at c h ⊢
  rw [Sys.rank_sys] at c
  exact ⟨_, c.sys b (by simp), h⟩

theorem exists_factors {N A : Ω.Sub Unit} {R : Set Site} (c : R.Countable) (n : On Rᶜ N) (a : On Rᶜ A) (e : sys N A = W * X) :
    ∃ (M B M' B' : _) (S : Set Site), S.Countable ∧ Disjoint R S ∧ On S M ∧ On S B ∧ On (R ∪ S)ᶜ M' ∧ On (R ∪ S)ᶜ B' ∧
      sys M B = W ∧ sys M' B' = X ∧ M ⊓ M' = N ∧ B ⊔ B' = A := by
  obtain ⟨M, B, M', B', S, s, m, b, m', b', rfl, rfl⟩ := Sys.exists_pair W X
  obtain ⟨u, rfl, rfl⟩ := sys_eq_iff.1 (e.trans (sys_mul m b m' b')).symm
  obtain ⟨v, f, o⟩ := exists_perm_off_family (ι := fun _ => Unit) (κ := fun _ => Unit) c (X := ![perm u (M ⊓ M'), perm u (B ⊔ B')])
    (Fin.forall_fin_two.2 ⟨n, a⟩) fun i => perm u (![M, B, M', B'] i)
  simp only [← perm_mul] at o
  have off {Z : Ω.Sub Unit} (h : On Rᶜ (perm (v * u) Z)) (z : On Sᶜ Z) : On (R ∪ Rᶜ ∩ (v * u) '' S)ᶜ (perm (v * u) Z) :=
    On.mono (On.inter h (On.image z (v * u))) (by rw [Equiv.image_compl]; tauto_set)
  exact ⟨_, _, _, _, Rᶜ ∩ (v * u) '' S, (s.image _).mono Set.inter_subset_right, disjoint_compl_right.mono_right Set.inter_subset_left,
    On.inter (o 0) (On.image m _), On.inter (o 1) (On.image b _), off (o 2) m', off (o 3) b', sys_perm .., sys_perm ..,
    by simpa [perm_mul] using f 0, by simpa [perm_mul] using f 1⟩

theorem Split.shift (h : Split k V j j' η g w U X (W * X')) : Split k V j j' η g w U (X * W) X' := by
  obtain ⟨S, T, J, J', N, A, N', A', G, D, cs, ct, b, rfl, e, c, l, s, h, ⟨_, n, a, _, n', a'⟩, near, far⟩ := h
  obtain ⟨M, B, M', B', R, r, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ := exists_factors (cs.union ct) n' a' e
  refine ⟨S ∪ R, T, J, J', N ⊓ M, A ⊔ B, M', B', G ⊓ M, D, cs.union r, ct, b, (sys_mul n a (by sites) (by sites)).symm, rfl,
    by rwa [mul_assoc, inf_assoc, sup_assoc], le_inf l (c.le.trans (inf_le_right.trans inf_le_left)), ?_, by rwa [mul_assoc, sup_assoc],
    by and_intros <;> sites, fun l => ?_, far⟩
  · rw [Cut.excess_inf_sup_of_indep (by sites), Sys.rank_mul, ← mul_assoc, Sys.rank_sys M]
    exact mul_le_mul_of_nonneg_right s (exc_nonneg ..)
  · obtain ⟨_, _, _⟩ := near l
    refine ⟨?_, ?_, ?_⟩ <;> sites

theorem exists_cut_off {J : Fin j → Ω.Sub Unit} {N A} {R : Set Site} (h : Sys.IsCut k V j η C (sys N A)) (b : Knife k V J) (c : R.Countable)
    (n : On Rᶜ N) (a : On Rᶜ A) (o : ∀ l, On Rᶜ (J l) ∧ Indep N (J l) ∧ Indep A (J l)) :
    ∃ D, IsCut k J (η * exc N A) D N A ∧ sys D A = C ∧ On Rᶜ D := by
  obtain ⟨D, d, rfl⟩ := h.exists_on b (fun l => (o l).2.1) fun l => (o l).2.2
  obtain ⟨v, f, o⟩ := exists_perm_off_family (ι := fun _ => Unit) c (X := Sum.elim ![N, A] J)
    (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨n, a⟩, fun l => (o l).1⟩) fun _ : Unit => D
  simp at f
  exact ⟨perm v D, by simpa only [f] using d.perm v, by simpa only [f] using sys_perm v D A, o ()⟩

variable [Complete Ω]

theorem Weighs.of_mul (h : Weighs k w (U * P) C) (r : k.Rich) (u : k U.source) (o : P.Over k ⊤) : Weighs k w U C := by
  obtain l | l := le_total w 0
  · exact weighs_of_nonpos l
  refine fun M m Λ z => le_trans (mul_le_mul_of_nonneg_left ?_ l) (h M m Λ z)
  rw [mul_right_comm]
  exact Sys.hull_le_mul r (Sys.source_mem_mul u m.source) o z

theorem split_zero (r : k.Rich) (v : k V.source) (j j' U X X') : Split k V j j' 0 0 0 U X X' := by
  obtain ⟨N, A, N', A', S, s, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X X'
  obtain ⟨J, b, i⟩ := exists_knife (Fin j ⊕ Fin j') r v ![N, A]
  obtain ⟨S, s, t⟩ := Indep.exists_common (ι := fun _ => Unit) (κ := fun _ => Unit) (X := Sum.elim ![N, A] (J ∘ .inl)) (Y := J ∘ .inr)
    (Sum.forall.2 ⟨fun a _ => i a _, fun _ _ => b.indep _ _ (by simp)⟩)
  obtain ⟨S₁, _, cs, s⟩ := On.exists_countable_family s
  obtain ⟨T, _, ct, t⟩ := On.exists_countable_family t
  obtain ⟨M, B, R, -, _, _, _, e⟩ := (sys N' A').exists_off (cs.union ct)
  have free (l) : Indep N (J l) ∧ Indep A (J l) ∧ On (S₁ ∪ T) (J l) := ⟨i 0 l, i 1 l, l.rec (fun l => On.inl (s (.inr l))) fun l => On.inr (t l)⟩
  refine ⟨S₁, T, J ∘ .inl, J ∘ .inr, N, A, M, B, ⊥, ⊥, cs, ct, by simpa, rfl, e, ?_, le_rfl, by simp [exc], weighs_of_nonpos (by simp),
    ⟨by sites, s (.inl 0), s (.inl 1), by simp, by sites, by sites⟩, fun l => ⟨s (.inr l), i 0 _, i 1 _⟩, t⟩
  rw [Sum.elim_comp_inl_inr]
  refine ⟨Class.bot _, bot_le, fun l => ?_, fun l => ?_, ⊥, fun _ => Class.bot _, by simp [exc]⟩ <;> obtain ⟨_, _, _⟩ := free l <;> sites

theorem Split.add {δ} (h : Split k V j j' η g w U X X') (r : k.Rich) (x : X.Over k F) (x' : k X'.source) (u : k U.source) (p0 : 0 < p)
    (cut : Sys.IsCut k V j δ P X) (big : (g + p) * X.rank ≤ P.rank) (keeps : Keeps k V j' δ w' U' X') (e : U = U' ∨ g = 0 ∧ U = P * U') :
    Split k V j j' (η + 2 * δ) (g + p) (w + p * w') U X X' := by
  obtain ⟨S, T, J, J', N, A, N', A', G, D, cs, ct, b, rfl, rfl, c, l, s, h, ⟨_, n, a, _, n', a'⟩, near, far⟩ := h
  obtain ⟨kn, -, pos⟩ := Sys.over_sys.1 x
  have kn' : k N' := by obtain ⟨g, n, -⟩ := Sys.exists_perm N' A'; simpa [n] using x'
  obtain ⟨R, _, cr, o⟩ := On.exists_countable_family (ι := fun _ => Unit) (X := ![N', A']) (Fin.forall_fin_two.2 ⟨n', a'⟩)
  obtain ⟨_, _⟩ : On R N' ∧ On R A' := Fin.forall_fin_two.1 o
  obtain ⟨E, ce, rfl, oe⟩ := exists_cut_off (J := J) cut (b.comp Sum.inl_injective) (ct.union cr) (by sites) (by sites)
    fun l => ⟨by sites [(near l).1], (near l).2⟩
  simp only [Sys.rank_sys] at big s
  have room : p * exc N A ≤ exc E (A ⊔ G) := by linarith [Hulls.excess_sup_eq_add₅ E A G, excess_mono₃ (le_sup_left (a := E) (b := G)) (le_refl A)]
  have room0 := (mul_pos p0 pos).trans_le room
  obtain ⟨S₁, c₁, _⟩ := exists_on E
  obtain ⟨Q, q, _, rq⟩ := r.ample.exists_rk ((cs.union c₁).union (ct.union cr)) (by positivity) ((div_le_one room0).2 room)
  obtain ⟨S₂, _, c₂, o₂⟩ := On.exists_countable (S := (T ∪ R)ᶜ) (X := E ⊓ Q) (by sites)
  have rank : exc (E ⊓ Q) (A ⊔ G) = p * exc N A := by rw [Cut.excess_inf_of_indep (by sites) (by sites), rq]; field_simp
  have factor : sys (E ⊓ Q) (A ⊔ G) = sys E (A ⊔ G) * sys Q ⊥ := by rw [Cut.sys_mul (by sites), sup_bot_eq]
  replace ce := ce.sub (k.inf ce.const q) inf_le_left
  generalize E ⊓ Q = H at *
  obtain ⟨C, second, h'⟩ := keeps
  obtain ⟨C, cc, rfl, oc⟩ := exists_cut_off (J := J') second (b.comp Sum.inr_injective) (cs.union c₂) (by sites) (by sites)
    fun l => by refine ⟨?_, ?_, ?_⟩ <;> sites [far l]
  have both := ce.append cc kn kn' (S := S ∪ S₂) ⟨On.inr o₂, On.inl n, On.inl a, fun l => On.inl (near l).1⟩
    ⟨oc, by sites, by sites, fun l => by sites [far l]⟩
  refine ⟨S ∪ S₂, T, J, J', N, A, N', A', H ⊔ G, D ⊔ H ⊓ C, cs.union c₂, ct, b, rfl, rfl, (c.sup both).mono (le_of_eq (by simp; ring)),
    sup_le (le_sup_of_le_right l) (le_sup_of_le_left inf_le_left), by rw [Hulls.excess_sup_eq_add₅, rank, Sys.rank_sys]; linarith, ?_,
    by and_intros <;> sites, fun l => ⟨On.inl (near l).1, (near l).2⟩, far⟩
  rw [add_mul]
  refine h.sup (B := A ⊔ G ⊔ A') ?_ c.const both.const (by rw [sup_right_comm]; gcongr)
  have piece : (sys H (A ⊔ G)).Over k ⊤ := Sys.over_sys.2 ⟨ce.const, trivial, rank ▸ mul_pos p0 pos⟩
  rw [← Cut.sys_mul (by sites)]
  replace h' := (h'.mul_left piece).mono (w' := p * w' * (sys N A * sys N' A').rank) (le_of_eq (by simp [rank]; ring))
  obtain rfl | ⟨rfl, rfl⟩ := e
  · exact .of_mul (by rwa [mul_comm U]) r u piece
  · refine .of_mul (P := sys Q ⊥) ?_ r u (Sys.over_sys.2 ⟨q, trivial, by rw [excess_bot₂, rq]; positivity⟩)
    convert h' using 1
    rw [factor, sup_eq_left.2 (excess_eq_zero₂.1 (le_antisymm (by simpa using s) (exc_nonneg ..))), mul_right_comm]

theorem keeps_step {G : ℕ → Sys Ω} {p w : ℕ → ℝ} {L n : ℕ} (r : k.Rich) (v : k V.source) (x : X.Over k F) (x' : X'.Over k F) (o : W.Over k F)
    (u : k U.source) (p0 : ∀ i, 0 < p i) (l : L ≤ n)
    (cut : ∀ i ≤ L, Sys.IsCut k V j η (G i) (X * W ^ i) ∧ (∑ l ∈ range (i + 1), p l) * (X * W ^ i).rank ≤ (G i).rank)
    (first : Keeps k V j' η (w 0) U' (X' * W ^ n)) (rest : ∀ i < L, Keeps k V j' η (w (i + 1)) U (X' * W ^ (n - (i + 1))))
    (e : U = U' ∨ U = G 0 * U') : Keeps k V (j + j') (2 * (L + 1) * η) (∑ i ∈ range (L + 1), p i * w i) U (X * X' * W ^ n) := by
  suffices Split k V j j' (2 * (L + 1) * η) (∑ i ∈ range (L + 1), p i) (∑ i ∈ range (L + 1), p i * w i) U (X * W ^ L) (X' * W ^ (n - L)) by
    have := this.keeps
    rwa [mul_mul_mul_comm X, pow_mul_pow_sub _ l] at this
  induction L with
  | zero =>
    simpa using (split_zero r v j j' U _ _).add r (x.mul (o.pow 0)) (x'.mul (o.pow n)).source u (p0 0) (cut 0 le_rfl).1
      (by simpa using (cut 0 le_rfl).2) first (by simpa using e)
  | succ L i =>
    have h := i (by omega) (fun i h => cut i (by omega)) fun i h => rest i (by omega)
    rw [show n - L = n - (L + 1) + 1 by omega, pow_succ', mul_left_comm X'] at h
    replace h := h.shift
    rw [mul_assoc X, ← pow_succ] at h
    convert h.add r (x.mul (o.pow _)) (x'.mul (o.pow _)).source u (p0 (L + 1)) (cut _ le_rfl).1 (sum_range_succ p _ ▸ (cut _ le_rfl).2)
      (rest L (by omega)) (.inl rfl) using 1
    exacts [by push_cast; ring, sum_range_succ .., sum_range_succ ..]

theorem keeps_zero (r : k.Rich) (v : k V.source) (j U X) : Keeps k V j 0 0 U X := by simpa using (split_zero r v j 0 U X 1).keeps

theorem keeps_one (r : k.Rich) (x : X.Over k F) : Keeps k V 0 0 1 1 X := by
  refine ⟨X, ?_, .of_mul (fun _ _ _ _ => by simp) r (Sys.Over.one (F := F)).source x.top⟩
  exact ⟨![], _, _, _, ⟨nofun, nofun, nofun⟩, ⟨x.source, le_rfl, nofun, nofun, ![], by simp⟩, X.sys_source, X.sys_source⟩

end
end Maass.Roofs
