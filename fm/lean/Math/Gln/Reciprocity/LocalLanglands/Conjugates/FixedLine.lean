import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions

set_option autoImplicit false

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open AutomorphicComparison (Rp)
open AutomorphicRepresentationsGL (IsAutC rationalityField)

variable {H : Type} [Group H] {ρ ρ' : Rp H} {K : Subgroup H} {Φ : H → ℂ} {y : ρ.Y} {l : ρ.Y →ₗ[ℂ] ℂ}

theorem top_of_mem (hρ : SymplecticTransfer.Irred ρ.π) (h : l y = 1) (W : Submodule ℂ ρ.Y) (hW : ∀ g, ∀ z ∈ W, ρ.π g z ∈ W) (hy : y ∈ W) : W = ⊤ :=
  (hρ.2 W hW).resolve_left fun e => by
    rw [e, Submodule.mem_bot] at hy
    simp [hy] at h

theorem eq_of_coeff (hρ : SymplecticTransfer.Irred ρ.π) (h : l y = 1) {z z' : ρ.Y} (e : ∀ g, l (ρ.π g z) = l (ρ.π g z')) : z = z' := by
  have m (z) : z ∈ ⨅ g, LinearMap.ker (l ∘ₗ ρ.π g) ↔ ∀ g, l (ρ.π g z) = 0 := by simp
  rcases hρ.2 (⨅ g, LinearMap.ker (l ∘ₗ ρ.π g)) fun g z hz => (m _).2 fun g' => by simpa using (m _).1 hz (g' * g) with t | t
  · rw [← sub_eq_zero, ← Submodule.mem_bot ℂ, ← t, m]
    simp [e]
  · simpa [h] using (m y).1 (t ▸ Submodule.mem_top) 1

theorem exists_coeff (hρ : SymplecticTransfer.Irred ρ.π) (h : l y = 1) (γ : ℂ ≃+* ℂ) {y' : ρ'.Y} {l' : ρ'.Y →ₗ[ℂ] ℂ} (e : ∀ g, l' (ρ'.π g y') = γ (l (ρ.π g y))) (z : ρ.Y) :
    ∃ z', ∀ g, l' (ρ'.π g z') = γ (l (ρ.π g z)) := by
  let W : Submodule ℂ ρ.Y :=
    { carrier := {z | ∃ z', ∀ g, l' (ρ'.π g z') = γ (l (ρ.π g z))}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simp [ha, hb]⟩
      smul_mem' := fun c _ ⟨a, ha⟩ => ⟨γ c • a, by simp [ha]⟩ }
  exact (top_of_mem hρ h W (fun g _ ⟨a, ha⟩ => ⟨ρ'.π g a, fun g' => by simpa using ha (g' * g)⟩) ⟨y', e⟩).ge (Submodule.mem_top (x := z))

theorem IsLine.unique {Φ' : H → ℂ} (h : IsLine ρ K Φ) (h' : IsLine ρ K Φ') : Φ' = Φ := by
  obtain ⟨y, l, h1, hy, hl, e⟩ := h
  obtain ⟨y', l', h1', hy', hl', e'⟩ := h'
  obtain ⟨c, rfl⟩ := (hy y').1 ((hy' y').2 ⟨1, (one_smul _ _).symm⟩)
  obtain ⟨d, rfl⟩ := (hl l').1 ((hl' l').2 ⟨1, (one_smul _ _).symm⟩)
  funext g
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h1, mul_one] at h1' e'
  rw [e', e, ← mul_assoc, h1', one_mul]

def pull (γ : ℂ ≃+* ℂ) (e : ρ.Y ≃+ ρ'.Y) (he : ∀ (c : ℂ) z, e (c • z) = γ c • e z) (l' : ρ'.Y →ₗ[ℂ] ℂ) : ρ.Y →ₗ[ℂ] ℂ where
  toFun z := γ.symm (l' (e z))
  map_add' := by simp
  map_smul' := by simp [he]

theorem IsLine.aut {γ : ℂ ≃+* ℂ} (h : IsLine ρ K Φ) (a : IsAutC γ ρ ρ') : IsLine ρ' K (γ ∘ Φ) := by
  obtain ⟨y, l, h1, hy, hl, e1⟩ := h
  obtain ⟨e, he, hg⟩ := a
  obtain ⟨l₁, p⟩ : ∃ l₁ : ρ'.Y →ₗ[ℂ] ℂ, ∀ z, l₁ (e z) = γ (l z) :=
    ⟨pull γ.symm e.symm (fun c z => e.injective (by simp [he])) l, fun z => congrArg (fun t => γ (l t)) (e.symm_apply_apply z)⟩
  refine ⟨e y, l₁, by simp [p, h1], e.surjective.forall.2 fun z => ?_, fun l' => ⟨fun f => ?_, ?_⟩, fun g => by simp [← hg, p, e1]⟩
  · simp only [← hg, e.injective.eq_iff, hy]
    rw [γ.surjective.exists (p := fun c => e z = c • e y)]
    simp only [← he, e.injective.eq_iff]
  · obtain ⟨c, hc⟩ := (hl (pull γ e he l')).1 fun k hk z => congrArg γ.symm (by rw [hg, f k hk])
    refine ⟨γ c, LinearMap.ext (e.surjective.forall.2 fun z => ?_)⟩
    rw [γ.symm_apply_eq.1 (LinearMap.congr_fun hc z)]
    simp [p]
  · rintro ⟨c, rfl⟩ k hk
    exact e.surjective.forall.2 fun z => by simp [← hg, p, (hl l).2 ⟨1, (one_smul _ _).symm⟩ k hk]

theorem IsLine.isAutC {γ : ℂ ≃+* ℂ} (hρ : SymplecticTransfer.Irred ρ.π) (hρ' : SymplecticTransfer.Irred ρ'.π) (h : IsLine ρ K Φ) (h' : IsLine ρ' K (γ ∘ Φ)) : IsAutC γ ρ ρ' := by
  obtain ⟨y, l, h1, -, -, e1⟩ := h
  obtain ⟨y', l', h1', -, -, e1'⟩ := h'
  have t (g) : l' (ρ'.π g y') = γ (l (ρ.π g y)) := by rw [← e1', ← e1]; rfl
  choose e he using exists_coeff hρ h1 γ t
  choose e' he' using exists_coeff hρ' h1' γ.symm (y' := y) (l' := l) fun g => by simp [t]
  exact ⟨⟨⟨e, e', fun z => eq_of_coeff hρ h1 (by simp [he, he']), fun z => eq_of_coeff hρ' h1' (by simp [he, he'])⟩,
    fun a b => eq_of_coeff hρ' h1' (by simp [he])⟩, fun c z => eq_of_coeff hρ' h1' (z := e _) (z' := _ • e _) (by simp [he]),
    fun g z => eq_of_coeff hρ' h1' (z := e _) (z' := ρ'.π _ (e _)) fun g' => by simpa [he] using (he z (g' * g)).symm⟩

theorem IsLine.definedOver (hρ : SymplecticTransfer.Irred ρ.π) (h : IsLine ρ K Φ) : IsDefinedOver ρ (rationalityField ρ) := by
  classical
  obtain ⟨y, l, h1, hy, -, -⟩ := h
  obtain ⟨I, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun g => ρ.π g y
  have s : Submodule.span ℂ (Set.range fun g => ρ.π g y) = ⊤ := top_of_mem hρ h1 _
    (fun g _ hz => (Submodule.span_le (p := Submodule.comap (ρ.π g) (.span ℂ (Set.range fun g => ρ.π g y)))).2 (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨g * k, by simp⟩) hz)
    (Submodule.subset_span ⟨1, by simp⟩)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis I ℂ ρ.Y, ∀ i, b i = ρ.π (a i) y := ⟨.mk hi (hs.trans s).ge, Module.Basis.mk_apply _ _⟩
  refine ⟨I, b, fun g i j => IntermediateField.subset_adjoin _ _ fun σ ⟨e, he, hg⟩ => ?_⟩
  obtain ⟨t, ht⟩ := (hy (e y)).1 fun k hk => by rw [← hg, (hy y).2 ⟨1, (one_smul _ _).symm⟩ k hk]
  have t0 : t ≠ 0 := fun e0 => by
    rw [e0, zero_smul, e.map_eq_zero_iff] at ht
    simp [ht] at h1
  have eb (i) : e (b i) = t • b i := by rw [hb, hg, ht, map_smul]
  have r (z) : b.repr (e z) j = t * σ (b.repr z j) := by
    obtain ⟨c, rfl⟩ := b.repr.symm.surjective z
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd, mul_add]
    | single i c => by_cases q : i = j <;> simp [he, eb, q, mul_comm]
  refine mul_left_cancel₀ t0 ?_
  rw [← r, hg, eb]
  simp

theorem line : St_line := fun _ _ _ _ _ hρ h => ⟨fun _ => h.unique, fun _ _ hρ' => ⟨h.aut, h.isAutC hρ hρ'⟩, h.definedOver hρ⟩

end LocalLanglandsTheory.ConjugatesUnderAutComplex
