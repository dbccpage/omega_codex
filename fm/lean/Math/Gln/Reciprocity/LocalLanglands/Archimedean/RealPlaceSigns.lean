import Gln.Reciprocity.LocalLanglands.Archimedean.RealPlacesSum

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.Inf
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI cf)
variable {k : Fld} [NumberField k]

theorem twist {D} (B : Base D) {χ : Hecke k} (U : UH χ) {d} {κ : D.Z → LocalLanglandsTheory.Mat d} (hκ : IsAttachedParameter (isobaricOfHecke χ) D κ) {A : Isob k} {n} {ρ : D.Z → LocalLanglandsTheory.Mat n}
    (h : IsAttachedParameter A D ρ) : ∃ (m : ℕ) (r : D.Z → LocalLanglandsTheory.Mat m), IsAttachedParameter (twI χ A) D r ∧ ∀ g, D.H (inc k) g → (r g).trace = (ρ g).trace * (κ g).trace := by
  obtain ⟨r, a, b⟩ := (B.reps k).mul n d _ _ ⟨ρ, h.2.1, fun _ _ => rfl⟩ ⟨κ, hκ.2.1, fun _ _ => rfl⟩
  have c := (B.chars B.prerequisites₃).1 k χ A U h.1
  exact ⟨_, r, ((B.lawsA k).ten _ _ _ ρ κ r A _ _ h hκ a b c.2.1).2 c.2.2.2.1, b⟩

theorem twice {D} (B : Base D) : ∃ t : RP k → ℝ, Function.Injective t ∧ ∀ (A : Isob k) n (ρ : D.Z → LocalLanglandsTheory.Mat n), IsAttachedParameter A D ρ →
    ∃ (A' : Isob k) (m : ℕ) (r : D.Z → LocalLanglandsTheory.Mat m), IsAttachedParameter A' D r ∧ ∀ (w : RP k) (s : ℝ), tR (realParameter A' w) s = tR (realParameter A w) s * exp ((t w * s : ℝ) * I) ∧
      ∀ x (u : ℂˣ), D.emb (inc k) x = w.1.embedding → ‖(u : ℂ)‖ = Real.exp s →
        (r (x⁻¹ * (D.j * D.ι u) * x)).trace = (ρ (x⁻¹ * (D.j * D.ι u) * x)).trace * exp ((t w * s : ℝ) * I) := by
  obtain ⟨χ, z, U, inj, hz⟩ := (B.lawsA k).sep
  obtain ⟨e, t, ht⟩ := rec_tw B.prerequisites₃.tate χ U
  obtain ⟨κ, hκ⟩ := (B.lawsA k).par (isobaricOfHecke χ) ((B.chars B.prerequisites₃).1 k χ 0 U fun _ h => by simp at h).1
  have i1 : ∀ τ, isobaricInfinityType₂ (isobaricOfHecke χ) τ = {z τ} := fun τ => (Multiset.singleton_bind _ _).trans (hz τ)
  have k1 : ∀ x (u : ℂˣ) ζ, (u : ℂ) = exp ζ → (κ (x⁻¹ * D.ι u * x)).trace =
      exp (z (D.emb (inc k) x) * ζ - conj (z (D.emb (inc k) x)) * conj ζ) := fun x u ζ hu => by
    rw [(B.lawsA k).inf _ κ _ hκ x u ζ hu, i1, Multiset.map_singleton, Multiset.sum_singleton]
  have zt : ∀ w : RP k, z w.1.embedding = t w * I := by
    intro w
    obtain ⟨x, hx⟩ := B.weil.embAll k (inc k) w.1.embedding
    obtain ⟨m, r, a, b⟩ := twist B U hκ hκ
    have i2 : isobaricInfinityType₂ (twI χ (isobaricOfHecke χ)) w.1.embedding = (isobaricInfinityType₂ (isobaricOfHecke χ) w.1.embedding).map (· + t w * I) := by
      rw [isobaricInfinityType_eq, isobaricInfinityType_eq, pE_real_eq_resRC_recR₂, pE_real_eq_resRC_recR₂, ht, restrict_tensor₃, pz, pz, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun a _ => ?_
      simp only [Function.comp, ofReal_zero]; ring
    refine add_left_cancel (a := z w.1.embedding) (ex_inj _ _ fun ζ => ?_)
    have c := (B.lawsA k).inf _ r _ a x (Units.mk0 _ (exp_ne_zero ζ)) ζ rfl
    rw [b _ (H_i D _ x _), k1 x _ ζ rfl, hx, i2, i1, Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_singleton, ← exp_add] at c
    rw [← c, map_add]; congr 1; ring
  refine ⟨fun w => 4 * t w, fun w w' h => ?_, fun A n ρ h => ?_⟩
  · have : t w = t w' := by simpa using h
    have := inj ((zt w).trans (by rw [this, zt]) : z w.1.embedding = z w'.1.embedding)
    refine Subtype.ext ?_
    rw [← InfinitePlace.mk_embedding w.1, this, InfinitePlace.mk_embedding]
  · obtain ⟨m, r, a, b⟩ := twist B U hκ h
    obtain ⟨m', r', a', b'⟩ := twist B U hκ a
    refine ⟨_, m', r', a', fun w s => ⟨?_, fun x u hx hu => ?_⟩⟩
    · have : exp (((4 * t w * s : ℝ) : ℂ) * I) = exp (s * (2 * (t w * I))) * exp (s * (2 * (t w * I))) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [ht, tR_tenP₂, ht, tR_tenP₂, this]
      cases e w <;> simp [mul_assoc]
    · have H := H_j D _ x u (real_X B hx)
      obtain ⟨u', hu', q⟩ := j_sq D x u s hu
      rw [b' _ H, b _ H, mul_assoc (Matrix.trace (ρ _)), ← sq, ← tr_sq (n := AutomorphicTensorProduct.rank (isobaricOfHecke χ)) rfl, ← hκ.2.1.mul _ _ H H, q, k1 x u' _ hu', hx, zt, ex_eq]
      have : 2 * ((t w : ℂ) * I * (2 * s + Real.pi * I)).im = 4 * t w * s := by simp; ring
      rw [this]

end LocalLanglandsTheory.Inf

open LocalLanglandsTheory LocalLanglandsTheory.Inf in
theorem LocalLanglandsTheory.s_outer : LocalLanglandsTheory.St_outer := by
  intro _ loc dv D B k _ A n ρ h x u hx
  obtain ⟨t, inj, ht⟩ := twice (k := k) B
  obtain ⟨f, fc, fn, s, rfl⟩ := ray u
  rw [B.weil.real] at hx
  let w : AutomorphicRepresentationsGL.RP k := ⟨InfinitePlace.mk (D.emb (inc k) x), InfinitePlace.isReal_mk_iff.2 hx⟩
  have hw : D.emb (inc k) x = w.1.embedding := (InfinitePlace.embedding_mk_eq_of_isReal hx).symm
  have : ∀ v : AutomorphicRepresentationsGL.RP k, ∃ y, D.emb (inc k) y = v.1.embedding ∧ (v = w → y = x) := fun v => by
    by_cases e : v = w
    · exact ⟨x, e ▸ hw, fun _ => rfl⟩
    · obtain ⟨y, hy⟩ := B.weil.embAll k (inc k) v.1.embedding
      exact ⟨y, hy, fun e' => absurd e' e⟩
  choose X hX hXw using this
  have key : ∀ (m : ℕ) (A : AutomorphicTensorProduct.Isob k) n (ρ : D.Z → LocalLanglandsTheory.Mat n), IsAttachedParameter A D ρ → ∀ s, ∑ v, ((ρ ((X v)⁻¹ * (D.j * D.ι (f s)) * X v)).trace - tR (realParameter A v) s) *
      exp ((t v * s : ℝ) * I) ^ m = 0 := by
    intro m
    induction m with
    | zero =>
      intro A n ρ h s
      simp only [pow_zero, mul_one, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 (sum_real loc dv B X hX A ρ h _ s (fn s))
    | succ m ih =>
      intro A n ρ h s
      obtain ⟨A', n', r, a, b⟩ := ht A n ρ h
      rw [← ih A' n' r a s]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [(b v s).1, (b v s).2 _ _ (hX v) (fn s)]; ring
  have := eq_zero_of_vandermonde_exp_sum t inj (fun v s => (ρ ((X v)⁻¹ * (D.j * D.ι (f s)) * X v)).trace - tR (realParameter A v) s) (fun v => by
    refine Continuous.sub (Continuous.matrix_trace ?_) (tR_cont _)
    have := D.ι_cont
    exact h.2.1.cont.comp_continuous (by fun_prop) fun s => H_j D _ _ _ (real_X B (hX v))) (fun m => key m A n ρ h) w
  have := sub_eq_zero.1 (congrFun this s)
  rw [hXw w rfl] at this
  rw [this, hw, characterOnNontrivialCoset_eq A w _ s (fn s)]
