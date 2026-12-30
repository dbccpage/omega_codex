import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Equiv
variable {K K' : Lin} [Tensor K] [Tensor K'] {P P' : Type} {S S' F : Set Site} {N M C N' M' : K.Sub Unit} {A B A' B' : P → K.Sub Unit}
  {V X Y Z Q X' Y' : Samp K P} {e e' e₁ e₂ : P → ℝ} {n m : ℕ}

theorem exists_perm_pair [HasLim A] [HasLim B] [HasLim A'] [HasLim B'] (x : sampledSystem₂ N A = sampledSystem₂ N' A') (v : sampledSystem₂ M B = sampledSystem₂ M' B')
    (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (b : ∀ z, On Sᶜ (B z)) (n' : On S' N') (a' : ∀ z, On S' (A' z)) (m' : On S'ᶜ M')
    (b' : ∀ z, On S'ᶜ (B' z)) :
    ∃ u, perm u N = N' ∧ perm u M = M' ∧ (∀ z, perm u (N ⊓ A z) = N' ⊓ A' z) ∧ ∀ z, perm u (M ⊓ B z) = M' ⊓ B' z := by
  obtain ⟨⟨T, i, t, n, a⟩, T', i', t', m, b⟩ := And.intro (exists_countable_sites n a) (exists_countable_sites m b)
  obtain ⟨⟨g, eN, eA⟩, h, eM, eB⟩ := And.intro (sample_eq_iff.1 x) (sample_eq_iff.1 v)
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := T ∩ g ⁻¹' S') (T := T' ∩ h ⁻¹' S'ᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) g h
    (disjoint_compl_right.mono (Set.inter_subset_left.trans i) (Set.inter_subset_left.trans i'))
    ((disjoint_compl_right (a := S')).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  have k {g : Perm Site} {T S} {C D : K.Sub Unit} (p : ∀ s ∈ T ∩ g ⁻¹' S, u s = g s) (c : On T C) (d : On S D) (e : perm g C = D) : perm u C = D := by
    subst e; rw [on_perm] at d; exact On.congr (On.inter c d) p
  exact ⟨u, k p n n' eN, k q m m' eM, fun z => k p (Class.inf _ n (a z)) (Class.inf _ n' (a' z)) (eA z),
    fun z => k q (Class.inf _ m (b z)) (Class.inf _ m' (b' z)) (eB z)⟩

theorem sampled_inf_of_le [HasLim A] (l : C ≤ N) : sampledSystem₂ C (fun z => N ⊓ A z) = sampledSystem₂ C A := sampled_congr fun _ => by rw [← inf_assoc, inf_of_le_left l]

namespace Samp

def IsSpectator (Q : Samp K P) : Prop := ∀ z, Q.rank z = Q.size

@[simp] theorem isNonzeroSpace_sampled_bot (N : K.Sub Unit) : (sampledSystem₂ N fun _ : P => ⊥).IsSpectator := by simp [IsSpectator]
@[simp] theorem isSpectator_one : (1 : Samp K P).IsSpectator := isNonzeroSpace_sampled_bot _
theorem IsSpectator.mul (h : X.IsSpectator) (k : Y.IsSpectator) : (X * Y).IsSpectator := fun z => by simp [h z, k z]

def Step (V : Samp K P) (e : P → ℝ) (X Y : Samp K P) : Prop := Bdd e ∧ ∃ (S : Set Site) (N M C A B : _) (_ : HasLim A) (_ : HasLim B),
  On S N ∧ (∀ z, On S (A z)) ∧ On Sᶜ M ∧ (∀ z, On Sᶜ (B z)) ∧ C ≤ N ⊓ M ∧ (∀ z, exc C (A z ⊔ B z) ≤ e z) ∧ sampledSystem₂ M B = V ∧ sampledSystem₂ N A = X ∧ sampledSystem₂ C A = Y

theorem step_sampled_excess_sup [HasLim A] [HasLim B] (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (b : ∀ z, On Sᶜ (B z)) (l : C ≤ N ⊓ M) :
    Step (sampledSystem₂ M B) (fun z => exc C (A z ⊔ B z)) (sampledSystem₂ N A) (sampledSystem₂ C A) :=
  ⟨by fun_prop, S, N, M, C, A, B, ‹_›, ‹_›, n, a, m, b, l, fun _ => le_rfl, rfl, rfl, rfl⟩

namespace Step

theorem bdd (h : Step V e X Y) : Bdd e := h.1

theorem nonneg (h : Step V e X Y) (z) : 0 ≤ e z := by
  obtain ⟨-, S, N, M, C, A, B, _, _, -, -, -, -, -, k, -⟩ := h
  exact (exc_nonneg ..).trans (k z)

theorem mono (h : Step V e X Y) (le : ∀ z, e z ≤ e' z) (d : Bdd e' := by fun_prop) : Step V e' X Y := by
  obtain ⟨-, S, N, M, C, A, B, _, _, n, a, m, b, l, k, r⟩ := h
  exact ⟨d, S, N, M, C, A, B, ‹_›, ‹_›, n, a, m, b, l, fun z => (k z).trans (le z), r⟩

theorem exists_off [HasLim A] [HasLim B] (h : Step (sampledSystem₂ M B) e (sampledSystem₂ N A) Y) (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (b : ∀ z, On Sᶜ (B z))
    (f : F.Countable) (fn : On Fᶜ N) (fa : ∀ z, On Fᶜ (A z)) (fm : On Fᶜ M) (fb : ∀ z, On Fᶜ (B z)) :
    ∃ C ≤ N ⊓ M, On Fᶜ C ∧ (∀ z, exc C (A z ⊔ B z) ≤ e z) ∧ sampledSystem₂ C A = Y := by
  obtain ⟨C, l, k, rfl⟩ : ∃ C ≤ N ⊓ M, (∀ z, exc C (A z ⊔ B z) ≤ e z) ∧ sampledSystem₂ C A = Y := by
    obtain ⟨-, S', N', M', C, A', B', _, _, n', a', m', b', l, k, v, x, rfl⟩ := h
    obtain ⟨u, eN, eM, eA, eB⟩ := exists_perm_pair x v n' a' m' b' n a m b
    have i : perm u C ≤ N ⊓ M := by rwa [← eN, ← eM, ← Hom.map_inf, Emb.le_iff]
    refine ⟨_, i, fun z => ?_, ?_⟩
    · rw [← excess_inf_right_of_le₂ i, ← inf_inf_sup n (a z) m (b z), excess_inf_right_of_le₂ i, ← eA, ← eB, ← Hom.map_sup, Emb.excess_hom_eq, ← excess_inf_right_of_le₂ l,
        inf_inf_sup n' (a' z) m' (b' z), excess_inf_right_of_le₂ l]
      exact k z
    · rw [← sampled_inf_of_le (i.trans inf_le_left), ← sampled_inf_of_le (l.trans inf_le_left), ← sampled_perm u C]; simp only [eA]
  obtain ⟨⟨T, i, t, n, a⟩, T', i', t', m, b⟩ := And.intro (exists_countable_sites fn fa) (exists_countable_sites fm fb)
  obtain ⟨g, U, fix, -, -, d, o⟩ := exists_perm_fresh (t.union t') f C
  have p {X : K.Sub Unit} (h : On T X) := On.fixed (On.inl h) fix
  have q {X : K.Sub Unit} (h : On T' X) := On.fixed (On.inr h) fix
  refine ⟨perm g C, ?_, On.mono o (Set.union_subset (Set.union_subset i i') d.subset_compl_left), fun z => ?_, ?_⟩
  · rwa [← p n, ← q m, ← Hom.map_inf, Emb.le_iff]
  · rw [← p (a z), ← q (b z), ← Hom.map_sup, Emb.excess_hom_eq]; exact k z
  · rw [← sampled_perm g C]; simp only [p (a _)]

theorem mul_right (h : Step V e X Y) (Z : Samp K P) : Step V (fun z => e z * Z.rank z) (X * Z) (Y * Z) := by
  obtain ⟨_, S, N, M, C, A, B, _, _, n, a, m, b, l, k, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨T, i, t, n, a⟩, ⟨T', i', t', m, b⟩, U, u, c⟩ := And.intro (exists_countable_sites n a) (And.intro (exists_countable_sites m b) (exists_on C))
  obtain ⟨N', A', W, w, d, n', a', -, rfl⟩ := Z.exists_off (t.union (t'.union u))
  have := HasLim.of_on w a'
  rw [sampled_mul_of_disjoint d (On.inl n) (fun z => On.inl (a z)) n' a', sampled_mul_of_disjoint d (On.inr (On.inr c)) (fun z => On.inl (a z)) n' a']
  have j : T' ⊆ (T ∪ W)ᶜ := by sites
  refine (step_sampled_excess_sup (S := T ∪ W) (Class.inf _ (On.inl n) (On.inr n')) (fun z => Class.sup _ (On.inl (a z)) (On.inr (a' z))) (On.mono m j)
    (fun z => On.mono (b z) j) (by grw [l, inf_right_comm])).mono fun z => ?_
  grw [sup_right_comm, excess_inf_sup_of_on_compl₂ (S := T ∪ (T' ∪ U)) (On.inr (On.inr c)) (Class.sup _ (On.inl (a z)) (On.inr (On.inl (b z)))) (On.compl n' d)
    (On.compl (a' z) d), rank_sampledSystem, k z]
  simp

theorem isSub (h : Step V e X Y) (x : X.IsSub X') (y : Y'.IsSub Y) : Step V e X' Y' := by
  obtain ⟨N, N', A, _, i, rfl, rfl⟩ := x
  obtain ⟨⟨S, s, n', a⟩, T, t, n⟩ := And.intro (exists_common_sites N' A) (exists_on N)
  obtain ⟨M, B, U, u, d, m, b, -, rfl⟩ := V.exists_off (s.union t)
  have := HasLim.of_on u b
  obtain ⟨C, l, -, k, rfl⟩ := h.exists_off (On.inr n) (fun z => On.inl (a z)) (On.compl m d) (fun z => On.compl (b z) d) Set.countable_empty
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨C', j, rfl⟩ := isSub_iff.1 y
  exact (step_sampled_excess_sup (On.inl n') (fun z => On.inl (a z)) (On.compl m d) (fun z => On.compl (b z) d) (by grw [j, l, i])).mono
    (fun z => by grw [j, k z]) h.bdd

theorem exists_isSub (h : Step V e X Y) : ∃ Q : Samp K P, Q.IsSpectator ∧ Q.size = V.size ∧ Y.IsSub (X * Q) := by
  obtain ⟨-, S, N, M, C, A, B, _, _, n, a, m, b, l, k, rfl, rfl, rfl⟩ := h
  refine ⟨_, isNonzeroSpace_sampled_bot M, by simp, ?_⟩
  rw [sampledSystem_mul n a m fun _ => Class.bot _]; simpa using isSub_sampled_of_le l

protected theorem comp (h : Step V e X Y) (f : P' → P) : Step (V.comp f) (fun z => e (f z)) (X.comp f) (Y.comp f) := by
  obtain ⟨_, S, N, M, C, A, B, _, _, n, a, m, b, l, k, rfl, rfl, rfl⟩ := h
  have := HasLim.comp A f; have := HasLim.comp B f
  simp only [comp_sampled]; exact (step_sampled_excess_sup n (fun _ => a _) m (fun _ => b _) l).mono fun _ => k _

protected theorem map (h : Step V e X Y) (σ : SitedFieldEmbedding K K') : Step (V.map σ.toPoint) e (X.map σ.toPoint) (Y.map σ.toPoint) := by
  obtain ⟨d, S, N, M, C, A, B, _, _, n, a, m, b, l, k, rfl, rfl, rfl⟩ := h
  have o {S} {X : K.Sub Unit} : On S X → On S (σ X) := σ.toPoint.on
  have (A : P → K.Sub Unit) [HasLim A] : HasLim fun z => σ (A z) := .of_imp A fun _ _ => o
  simp only [map_sampled_toPoint]
  exact (step_sampled_excess_sup (o n) (fun z => o (a z)) (o m) (fun z => o (b z)) (by rwa [← Hom.map_inf, Emb.le_iff])).mono (fun z => by
    rw [← Hom.map_sup, Emb.excess_hom_eq]; exact k z) d

end Step

inductive Cuts (V : Samp K P) : ℕ → (P → ℝ) → Samp K P → Samp K P → Prop
  | zero {e : P → ℝ} {X Y : Samp K P} : Y.IsSub X → Bdd e → (∀ z, 0 ≤ e z) → Cuts V 0 e X Y
  | succ {n : ℕ} {e₁ e₂ e : P → ℝ} {X Y Z : Samp K P} :
    Cuts V n e₁ X Y → Step V e₂ Y Z → Bdd e → (∀ z, V.size * e₁ z + e₂ z ≤ e z) → Cuts V (n + 1) e X Z

namespace Cuts

protected theorem refl (V X : Samp K P) : Cuts V 0 (fun _ => 0) X X := zero (.refl X) (by fun_prop) (by simp)

theorem bdd (h : Cuts V n e X Y) : Bdd e := by cases h <;> assumption

theorem nonneg (h : Cuts V n e X Y) (z) : 0 ≤ e z := by
  induction h with
  | zero _ _ p => exact p z
  | succ _ s _ l ih => exact (add_nonneg (mul_nonneg V.size_nonneg ih) (s.nonneg z)).trans (l z)

theorem mono (h : Cuts V n e X Y) (le : ∀ z, e z ≤ e' z) (d : Bdd e' := by fun_prop) : Cuts V n e' X Y := by
  cases h with
  | zero i _ p => exact zero i d fun z => (p z).trans (le z)
  | succ h s _ l => exact succ h s d fun z => (l z).trans (le z)

theorem step (h : Cuts V n e₁ X Y) (s : Step V e₂ Y Z) : Cuts V (n + 1) (fun z => V.size * e₁ z + e₂ z) X Z :=
  succ h s (((Bdd.const _).mul h.bdd).add s.bdd) fun _ => le_rfl

theorem isSub (h : Cuts V n e X Y) (x : X.IsSub X') (y : Y'.IsSub Y) : Cuts V n e X' Y' := by
  induction h generalizing Y' with
  | zero i d p => exact zero (y.trans (i.trans x)) d p
  | succ _ s d l ih => exact succ (ih x (.refl _)) (s.isSub (.refl _) y) d l

protected theorem trans (h : Cuts V n e₁ X Y) (k : Cuts V m e₂ Y Z) : Cuts V (n + m) (fun z => V.size ^ m * e₁ z + e₂ z) X Z := by
  have := h.bdd
  induction k with
  | zero i d p => exact (h.isSub (.refl _) i).mono (by simpa)
  | succ _ s d l ih => exact succ (ih h) s (by fun_prop) fun z => by linear_combination l z

theorem mul_right (h : Cuts V n e X Y) (Z : Samp K P) : Cuts V n (fun z => e z * Z.rank z) (X * Z) (Y * Z) := by
  induction h with
  | zero i d p => exact zero (i.mul_right Z) (by fun_prop) fun z => mul_nonneg (p z) (by simp)
  | succ _ s d l ih => exact succ ih (s.mul_right Z) (by fun_prop) fun z => by nlinarith [l z, Z.rank_nonneg z]

theorem mul_left (h : Cuts V n e X Y) (Z : Samp K P) : Cuts V n (fun z => e z * Z.rank z) (Z * X) (Z * Y) := by
  simpa only [mul_comm Z] using h.mul_right Z

theorem exists_isSub (h : Cuts V n e X Y) : ∃ Q : Samp K P, Q.IsSpectator ∧ Q.size = V.size ^ n ∧ Y.IsSub (X * Q) := by
  induction h with
  | zero i => exact ⟨1, by simpa⟩
  | succ _ s _ _ ih =>
    obtain ⟨⟨Q, q, a, i⟩, Q', q', a', i'⟩ := And.intro ih s.exists_isSub
    exact ⟨_, q.mul q', by simp [a, a', pow_succ], mul_assoc _ Q Q' ▸ i'.trans (i.mul_right _)⟩

theorem rank_le (h : Cuts V n e X Y) (z) : Y.rank z ≤ V.size ^ n * X.rank z := by
  obtain ⟨Q, q, a, i⟩ := h.exists_isSub
  simpa [q z, a, mul_comm] using i.rank_le z

protected theorem comp (h : Cuts V n e X Y) (f : P' → P) : Cuts (V.comp f) n (fun z => e (f z)) (X.comp f) (Y.comp f) := by
  induction h with
  | zero i d p => exact zero (i.comp f) (d.comp f) fun _ => p _
  | succ _ s d l ih => exact succ ih (s.comp f) (d.comp f) fun _ => by simpa using l _

protected theorem map (h : Cuts V n e X Y) (σ : SitedFieldEmbedding K K') : Cuts (V.map σ.toPoint) n e (X.map σ.toPoint) (Y.map σ.toPoint) := by
  induction h with
  | zero i d p => exact zero (i.map σ) d p
  | succ _ s d l ih => exact succ ih (s.map σ) d (by simpa)

end Cuts
end Samp
end RankTwoForms
