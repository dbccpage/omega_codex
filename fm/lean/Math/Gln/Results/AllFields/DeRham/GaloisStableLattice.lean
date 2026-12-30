import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.StableLattice

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{0}}

theorem allFin_of_iso (e : X ≅ Y) (fin : EtaleCohomologyTheory.AllFin p X) : EtaleCohomologyTheory.AllFin p Y := fun n i => by
  have := fin n i
  refine Finite.of_injective (β := EtaleCohomologyTheory.TorsionEtaleCohomology p X n i) (EtaleCohomologyTheory.ConstantSheafCohomology.pull e.hom (EtaleCohomologyTheory.Zn p n) i)
    (Function.LeftInverse.injective (g := EtaleCohomologyTheory.ConstantSheafCohomology.pull e.inv (EtaleCohomologyTheory.Zn p n) i) fun x => ?_)
  have h := LinearMap.congr_fun (EtaleCohomologyTheory.ConstantSheafCohomology.pull_comp (M := EtaleCohomologyTheory.Zn p n) e.inv e.hom i) x
  rw [e.inv_hom_id, EtaleCohomologyTheory.ConstantSheafCohomology.pull_id] at h
  exact h.symm

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [EtaleCohomologyTheory.IsQuasiCompactSeparated X] (f : X ⟶ Spec (.of K))

theorem exists_fixed (M : ModuleCat.{0} ℤ_[p]) (i : ℕ) (x : EtaleCohomologyTheory.ConstantSheafCohomology (bc f (algebraMap K Ω)) M i) :
    ∃ S : Finset Ω, ∀ γ : Gal(Ω/K), (∀ s ∈ S, γ s = s) → EtaleCohomologyTheory.ConstantSheafCohomology.pull (galMap f (algebraMap K Ω) (γ : Ω →+* Ω)) M i x = x := by
  obtain ⟨E, T, π, y, rfl, hπ⟩ := EtaleCohomologyTheory.ConstantSheafCohomology.descend (K := Ω) f M i x
  have := E.2
  obtain ⟨S, hS⟩ := Finite.exists_finset E.1
  refine ⟨S, fun γ hγ => ?_⟩
  have key : (γ : Ω →+* Ω).comp (algebraMap E.1 Ω) = algebraMap E.1 Ω := RingHom.ext (hS γ hγ)
  have e := hπ (galMap f (algebraMap K Ω) (γ : Ω →+* Ω)) (𝟙 _)
    ((EtaleCohomologyTheory.galMap_fst _ _ _ (Finite.fix γ)).trans (Category.id_comp _).symm) (by
      rw [← Category.assoc, EtaleCohomologyTheory.galMap_snd _ _ _ (Finite.fix γ), Category.assoc, EtaleCohomologyTheory.spm_comp_spm_eq_spm_comp, key, Category.id_comp])
  rw [Category.id_comp] at e
  exact (LinearMap.congr_fun (EtaleCohomologyTheory.ConstantSheafCohomology.pull_comp _ π i) y).symm.trans (congrArg (fun c => EtaleCohomologyTheory.ConstantSheafCohomology.pull c M i y) e)

theorem exists_level (fin : EtaleCohomologyTheory.AllFin p (bc f (algebraMap K Ω))) (i n : ℕ) :
    ∃ S : Finset Ω, ∀ γ : Gal(Ω/K), (∀ s ∈ S, γ s = s) → ∀ t : EtaleCohomologyTheory.IntegralAdicCohomology p (bc f (algebraMap K Ω)) i,
      ∃ s, integralCohomologyPullback p (galMap f (algebraMap K Ω) (γ : Ω →+* Ω)) i t - t = (p : ℤ_[p]) ^ n • s := by
  classical
  have := fin n i
  have := Fintype.ofFinite (EtaleCohomologyTheory.TorsionEtaleCohomology p (bc f (algebraMap K Ω)) n i)
  choose S hS using fun x : EtaleCohomologyTheory.TorsionEtaleCohomology p (bc f (algebraMap K Ω)) n i => exists_fixed f (EtaleCohomologyTheory.Zn p n) i x
  refine ⟨Finset.univ.biUnion S, fun γ hγ t => fin.ker i n _ ?_⟩
  have e := hS (t.1 n) γ fun s hs => hγ s (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hs⟩)
  exact sub_eq_zero.2 ((EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply _ i n t).trans e)

theorem exists_basis (fin : EtaleCohomologyTheory.AllFin p (bc f (algebraMap K Ω))) (i : ℕ) :
    ∃ (r : ℕ) (ρ : Gal(Ω/K) →* Matrix (Fin r) (Fin r) ℤ_[p]) (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f (algebraMap K Ω)) i))
      (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (bc f (algebraMap K Ω)) i), Continuous ρ ∧
      (∀ g : Gal(Ω/K), LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i) =
        (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧ LinearIndependent ℤ_[p] x ∧
      ∀ (g : Gal(Ω/K)) l, integralCohomologyPullback p (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i (x l) = ∑ c, ρ g c l • x c := by
  have := fin.fg i
  obtain ⟨r, x, ρ, b, li, cont, hx, hb⟩ := exists_lattice (SimpleWeightsOverQp.galAct p Ω f i) fun n => by
    obtain ⟨S, hS⟩ := exists_level f fin i n
    filter_upwards [eventually_fixes (K := K) S] with g hg t
    exact hS g hg t
  exact ⟨r, ρ, b, x, cont, hb, li, hx⟩

theorem exists_continuous (fin : EtaleCohomologyTheory.AllFin p (bc f (algebraMap K Ω))) (i : ℕ) :
    ∃ (r : ℕ) (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl p)), IsCohomology f i ρ ∧ Continuous ρ := by
  obtain ⟨r, R, b, -, cont, hb, -⟩ := exists_basis f fin i
  obtain ⟨ρ, hρ⟩ := Finite.exists_of_basis b
  refine ⟨r, ρ, ⟨b, hρ⟩, Finite.continuous_of_entries ρ fun s t => ?_⟩
  refine ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp (continuous_subtype_val.comp (cont.matrix_elem s t))).congr fun g => ?_
  rw [hρ, hb]
  rfl

theorem exists_basis_model (fin : EtaleCohomologyTheory.AllFin p (bc f (algebraMap K Ω))) {A : Type} [CommRing A] {f₀ : Y ⟶ Spec (.of A)} {j : X ⟶ Y} {a : A →+* K}
    (square : IsPullback j f f₀ (spectrumMap₂ a)) {φ : A →+* Ω} (comp : (algebraMap K Ω).comp a = φ) (i : ℕ) : EtaleCohomologyTheory.AllFin p (bc f₀ φ) ∧
    ∃ (r : ℕ) (ρ : Gal(Ω/K) →* Matrix (Fin r) (Fin r) ℤ_[p]) (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f (algebraMap K Ω)) i))
      (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (bc f₀ φ) i), Continuous ρ ∧
      (∀ g : Gal(Ω/K), LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i) =
        (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧ LinearIndependent ℤ_[p] x ∧
      ∀ (g : Gal(Ω/K)) l, integralCohomologyPullback p (galMap f₀ φ (g : Ω →+* Ω)) i (x l) = ∑ c, ρ g c l • x c := by
  obtain ⟨r, ρ, b, x, cont, hb, li, hx⟩ := exists_basis f fin i
  obtain ⟨e, he⟩ := exists_iso square comp
  obtain ⟨y, ly, hy⟩ := SimpleWeightsOverQp.transport e (fun g : Gal(Ω/K) => galMap f (algebraMap K Ω) (g : Ω →+* Ω))
    (fun g : Gal(Ω/K) => galMap f₀ φ (g : Ω →+* Ω)) (fun g => by
      have h' : (g : Ω →+* Ω).comp φ = φ := by rw [← comp, ← RingHom.comp_assoc, Finite.fix g]
      rw [galMap_eq_along (Finite.fix g), galMap_eq_along h']
      exact he _ _ _) x li ρ hx
  exact ⟨allFin_of_iso e fin, r, ρ, b, y, cont, hb, ly, hy⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
