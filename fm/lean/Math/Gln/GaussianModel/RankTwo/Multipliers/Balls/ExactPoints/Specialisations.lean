import Gln.GaussianModel.MaassForms.Classes.SubspacePairHulls
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser

namespace RankTwoForms.Exact
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Set Equiv

variable {R S U : Set Site} {Ω L : Lin} [Tensor Ω] [Tensor L] {ι κ : Type} [Finite ι] [Finite κ]

theorem exists_hotel (s : S.Countable) : ∃ R : Set Site, R.Countable ∧ Disjoint S R ∧
    ∀ U : Set Site, U.Countable → ∃ f : Site → Site, f.Injective ∧ (∀ s ∉ U ∪ R, f s = s) ∧ ∀ s ∈ U ∪ R, f s ∈ R := by
  classical
  obtain ⟨u, i, o⟩ := Site.exists_new ℕ s
  refine ⟨range u, countable_range u, by grind, fun U c => ?_⟩
  obtain ⟨f, j⟩ := countable_iff_exists_injOn.1 (c.union (countable_range u))
  refine ⟨fun s => if s ∈ U ∪ range u then u (f s) else s, fun a b h => ?_, by grind, by grind⟩
  dsimp only at h
  split_ifs at h with p q
  exacts [j p q (i h), by grind, by grind, h]

theorem exists_room (s : S.Countable) : ∃ R : Set Site, R.Countable ∧ Disjoint S R ∧
    ∀ U : Set Site, U.Countable → Disjoint S U → ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ g '' U ⊆ R := by
  obtain ⟨R, r, d, h⟩ := exists_hotel s
  refine ⟨R, r, d, fun U u e => ?_⟩
  obtain ⟨f, i, a, b⟩ := h U u
  obtain ⟨g, c⟩ := Site.exists_extend (s.union u) i.injOn
  exact ⟨g, by grind, by grind⟩

theorem exists_shift (s : S.Countable) (r : R.Countable) (d : Disjoint S R) : ∃ τ : Ω.Sub ι → Ω.Sub ι, ∀ X, On Rᶜ (τ X) ∧
    (∀ Y, τ (X ⊔ Y) = τ X ⊔ τ Y) ∧ ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ τ X = perm g X := by
  obtain ⟨T, -, e, h⟩ := exists_hotel (s.union r)
  obtain ⟨f, i, a, b⟩ := h R r
  choose U u o using exists_on (L := Ω) (ι := ι)
  choose g c using fun X => Site.exists_extend (s.union (u X)) i.injOn
  refine ⟨fun X => perm (g X) X, fun X => ⟨On.mono (On.image (o X) _) (by grind), fun Y => ?_, g X, by grind, rfl⟩⟩
  obtain ⟨p, q⟩ := Site.exists_extend (((u X).union (u Y)).union (u (X ⊔ Y))) i.injOn
  dsimp only
  rw [On.congr (h := p) (o X) (by grind), On.congr (h := p) (o Y) (by grind), On.congr (h := p) (o (X ⊔ Y)) (by grind), Hom.map_sup]

theorem exists_extend [Complete L] {P Q : Class Ω} (x : PSpec P L) (d : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, Q X → X ∈ closure {Y | P Y}) :
    ∃ y : PSpec Q L, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y : ℕ → Ω.Sub ι}, (∀ n, P (Y n)) → Tendsto Y atTop (𝓝 X) → Tendsto (fun n => x (Y n)) atTop (𝓝 (y X)) := by
  have t {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y : ℕ → Ω.Sub ι} (p : ∀ n, P (Y n)) (t : Tendsto Y atTop (𝓝 X)) :
      Tendsto (fun n => x (Y n)) atTop (𝓝 (limUnder (𝓝[{Y | P Y}] X) (x ·))) := by
    have t : Tendsto Y atTop (𝓝[{Y | P Y}] X) := tendsto_nhdsWithin_iff.2 ⟨t, .of_forall p⟩
    have := t.neBot
    exact (tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1
      ((cauchy_nhds.mono' t.neBot nhdsWithin_le_nhds).map_of_le x.lipschitzOn.uniformContinuousOn inf_le_right))).comp t
  refine ⟨⟨fun X => limUnder (𝓝[{Y | P Y}] X) (x ·), fun q => ?_, fun {ι κ _ _ f X X'} q q' l => ?_⟩, t⟩ <;>
    obtain ⟨Y, p, a⟩ := mem_closure_iff_seq_limit.1 (d q)
  · exact tendsto_nhds_unique (((continuous_rk.tendsto _).comp (t p a)).congr fun n => x.rk_eq (p n)) ((continuous_rk.tendsto _).comp a)
  obtain ⟨Y', p', a'⟩ := mem_closure_iff_seq_limit.1 (d q')
  have c {L : Lin} [Tensor L] {Y : ℕ → L.Sub ι} {Y' : ℕ → L.Sub κ} {X X'} (a : Tendsto Y atTop (𝓝 X)) (b : Tendsto Y' atTop (𝓝 X')) :
      Tendsto (fun n => exc (Y n) ((Y' n).comap f)) atTop (𝓝 (exc X (X'.comap f))) :=
    ((Continuous.tendsto (f := fun p : L.Sub ι × L.Sub κ => exc p.1 (p.2.comap f)) (by fun_prop) _).comp (a.prodMk_nhds b) :)
  refine excess_eq_zero₂.1 (le_antisymm (le_of_le_of_eq ?_ (excess_eq_zero₂.2 l)) (exc_nonneg ..))
  exact le_of_tendsto_of_tendsto' (c (t p a) (t p' a')) (c a a') fun n =>
    (excess_mono₃ le_rfl (x.comap_le f (p' n))).trans (x.exc_value_le₂ (p n) (P.comap (p' n)))

variable [Complete Ω] {k : SubField Ω} {N A X : Ω.Sub ι} {N' A' : Ω.Sub κ} {Λ : ℝ}

theorem perm_minimiser (n : k N) (l : 0 ≤ Λ) (g A) : perm g (minimiser k Λ N A) = minimiser k Λ (perm g N) (perm g A) :=
  ((isMinimiser n l A).perm g).le_minimiser.antisymm <| by
    simpa using (perm g).mono ((isMinimiser (k.perm_mem g n) l (perm g A)).perm g⁻¹).le_minimiser

theorem minimiser_le_comap {f : Mat ι κ} (n : k N) (n' : k N') (l : 0 ≤ Λ) (h : N ≤ N'.comap f) (a : A ≤ A'.comap f) :
    minimiser k Λ N A ≤ (minimiser k Λ N' A').comap f := by
  have m := isMinimiser n l A
  have m' := isMinimiser n' l A'
  generalize minimiser k Λ N A = K at m
  have e := m.unnormalisedHull_self l le_rfl a
  have x : exc (K.map f) A' ≤ exc K (A'.comap f) := (excess_mono₃ le_rfl (map_le_iff.2 le_rfl)).trans (excess_map_le₃ f ..)
  rw [← map_le_iff, ← minimiser_eq_self (k.map (f := f) m.mem) l (A := A') (by grw [Pairs.hull_map l, e, x])]
  exact minimiser_mono (k.map m.mem) n' l le_rfl (map_le_iff.2 (m.le.trans h)) le_rfl

theorem rawHull_le_excess_minimiser (n : k N) (l : 0 ≤ Λ) :
    rawHull k (2 * Λ) X A ≤ exc X (minimiser k (2 * Λ) N A) + 2 * (rawHull k (2 * Λ) N A - rawHull k Λ N A) := by
  have m := isMinimiser (Λ := 2 * Λ) n (by positivity) A
  linarith [m.tangent l, rawHull_le (N := X) (A := A) m.nonneg m.mem]

end RankTwoForms.Exact
