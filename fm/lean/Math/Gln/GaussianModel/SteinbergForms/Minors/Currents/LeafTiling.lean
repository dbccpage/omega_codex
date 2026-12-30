import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.DiagonalCocycle
import Gln.GaussianModel.SteinbergForms.Minors.Nets.IntersectionNumbers
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.Defs

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergForms.Lam Set Filter Topology
open SteinbergForms.Hs (pt over_pt normStabiliser)
open scoped NNReal MatrixGroups Pointwise

variable [Datum] {ι : Type}

variable (ι) in
abbrev Spot := Pos (ι × Fin 2) (Fin (m + 1))

variable {S S' : Set ((ι × Fin 2) × Fin (m + 1))} {γ δ : ι → Γ} {z : ι → Hs₂} {p q : Spot ι} {g : ι → LeafGroup} {Z : Set (ι → LeafGroup)}

def mats : (ι → Γ) →* ι × Fin 2 → SL(m + 1, ℚ_[ℓ]) := .mk' (fun γ j => Γ.toSL (γ j.1) j.2) fun _ _ => by ext1; simp

theorem mats_apply (γ : ι → Γ) (j) : mats γ j = Γ.toSL (γ j.1) j.2 := rfl

theorem toSL_smul (γ : Γ) (z : Hs₂) (i) : (γ • z) i = Γ.toSL γ i • z i := (congrArg (· • z i) (Γ.toGL_toSL γ i)).symm

theorem mats_smul (γ : ι → Γ) (z : ι → Hs₂) (j : ι × Fin 2) : (γ • z) j.1 j.2 = mats γ j • z j.1 j.2 := toSL_smul ..

def fixes (S : Set ((ι × Fin 2) × Fin (m + 1))) : Subgroup (ι → Γ) := (faceStabiliser S).comap mats

theorem fixes_anti (h : S ⊆ S') : fixes S' ≤ fixes S := Subgroup.comap_mono (faceStabiliser_anti h)

theorem fixes_of_deep (h : ∀ a, Γ.toSL (γ a) ∈ deep) (S) : γ ∈ fixes S := mem_faceStabiliser.2 fun j k _ => SteinbergForms.Hs.normStabiliser_le_stab k (h j.1 j.2 trivial)

def Above (z : ι → Hs₂) (p : Spot ι) : Prop := ∀ j, (z j.1 j.2).Over (p j)

def Spot.pts (p : Spot ι) : ι → Hs₂ := fun a i => pt (p (a, i))

theorem above_pts (p : Spot ι) : Above p.pts p := fun _ => over_pt _

theorem Above.smul (h : Above z p) (k : γ ∈ fixes p.face) : Above (γ • z) p := fun j => mats_smul γ z j ▸ (h j).smul (mem_faceStabiliser.1 k j)

theorem Above.unique (h : Above (γ • z) p) (k : Above (δ • z) q) : q = p ∧ δ * γ⁻¹ ∈ fixes q.face := by
  replace k : Above ((δ * γ⁻¹) • γ • z) q := by simpa [mul_smul]
  simp only [Above, mats_smul (δ * γ⁻¹)] at k
  exact ⟨funext fun j => (h j).unique (k j), mem_faceStabiliser.2 fun j _ => (h j).mem_stab (k j)⟩

theorem exists_above_smul (z : ι → Hs₂) : ∃ (γ : ι → Γ) (p : _), Above (γ • z) p := by
  choose δ p h using fun a i => (z a i).exists_smul_over
  obtain ⟨_, -, k⟩ := Γ.exists_compact_G deep.mem_nhds_one
  choose γ _ k using fun a => k 1 (δ a)⁻¹
  exact ⟨γ, fun j => p j.1 j.2, fun j => by
    simpa [toSL_smul, mul_smul] using (h j.1 j.2).smul fun i _ => SteinbergForms.Hs.normStabiliser_le_stab i (k j.1 j.2 trivial)⟩

def IsTile (Z : Set (ι → LeafGroup)) : Prop :=
  MeasurableSet Z ∧ ∀ ⦃p q r : Spot ι⦄ ⦃α β γ g⦄, α ∈ fixes p.face → β ∈ fixes q.face → γ ∈ fixes r.face → g ∈ Z → (α * β * γ) • g ∈ Z → α * β * γ = 1

theorem IsTile.eq (h : IsTile Z) (a : γ ∈ fixes p.face) (b : δ ∈ fixes q.face) (s : γ • g ∈ Z) (t : δ • g ∈ Z) : γ = δ := by
  simpa [mul_inv_eq_one] using h.2 (one_mem (fixes p.face)) a (inv_mem b) t (by simpa [mul_smul])

theorem IsTile.inter (h : IsTile Z) {A} (k : MeasurableSet A) : IsTile (Z ∩ A) := ⟨h.1.inter k, fun _ _ _ _ _ _ _ a b c s t => h.2 a b c s.1 t.1⟩

def sweep (S : Set ((ι × Fin 2) × Fin (m + 1))) (Z : Set (ι → LeafGroup)) : Set (ι → LeafGroup) := {g | ∃ γ ∈ fixes S, γ • g ∈ Z}

theorem smul_mem_sweep (h : γ ∈ fixes S) : γ • g ∈ sweep S Z ↔ g ∈ sweep S Z :=
  ⟨fun ⟨_, a, b⟩ => ⟨_, mul_mem a h, by rwa [mul_smul]⟩, fun ⟨_, a, b⟩ => ⟨_, mul_mem a (inv_mem h), by simpa [mul_smul]⟩⟩

theorem IsTile.mem_fixes (h : IsTile Z) (s : p.face ⊆ S) (k : δ * γ⁻¹ ∈ fixes q.face) : γ • g ∈ sweep S Z → δ • g ∈ sweep S Z → δ * γ⁻¹ ∈ fixes S :=
  fun ⟨α, a, x⟩ ⟨β, b, y⟩ => (mul_mem_cancel_left b).1 <| by
    rwa [mul_inv_eq_one.1 (h.2 (fixes_anti s b) k (fixes_anti s (inv_mem a)) x (by simpa [mul_smul]))]

instance : ContinuousConstSMul (ι → Γ) (ι → LeafGroup) := ⟨fun γ => continuous_pi fun a => (continuous_apply a).const_smul (γ a)⟩

variable [Fintype ι]

theorem measurableSet_sweep (h : MeasurableSet Z) (S) : MeasurableSet (sweep S Z) := by
  simp only [sweep, ofPred_exists]
  exact .iUnion fun γ => (MeasurableSet.const _).inter (h.preimage (continuous_const_smul γ).measurable)

theorem exists_chambers {K} (c : IsCompact K) : ∃ s : Finset (ι → Γ), (∀ δ ∈ s, mats δ ∈ K) ∧ ∀ γ, mats γ ∈ K → ∃ δ ∈ fixes univ, δ * γ ∈ s := by
  let L : Subgroup (ι × Fin 2 → SL(m + 1, ℚ_[ℓ])) := .pi univ fun _ => normStabiliser (region _ 1)
  obtain ⟨s, sub, n, e⟩ := ((finite_cosets (L := L) (isOpen_set_pi finite_univ fun _ _ => SteinbergForms.Hs.isOpen_fixer le_rfl) c.inv).subset
    (t := (fun γ => ↑(mats γ)⁻¹) '' (mats ⁻¹' K)) (image_subset_iff.2 fun _ h => ⟨_, by simpa, rfl⟩)).exists_subset_finite_image_eq le_rfl
  refine ⟨n.toFinset, by simpa using! sub, fun γ k => ?_⟩
  obtain ⟨δ, h, e⟩ := e.ge ⟨γ, k, rfl⟩
  exact ⟨δ * γ⁻¹, mem_faceStabiliser.2 fun j i _ => SteinbergForms.Hs.normStabiliser_le_stab i (by simpa using QuotientGroup.eq.1 e j trivial), by simpa⟩

theorem exists_above_finset (R) : ∃ s : Finset (ι → Γ), ∀ z ∈ region (ι → Hs₂) R, ∃ γ ∈ s, ∃ p, Above (γ • z) p := by
  obtain ⟨K, c, k⟩ := exists_isCompact (m := m) (R + 1)
  refine (exists_chambers (ι := ι) (isCompact_univ_pi fun _ => c)).imp fun s h z r => ?_
  obtain ⟨γ, p, a⟩ := exists_above_smul z
  obtain ⟨δ, f, s⟩ := h.2 γ fun j _ => k _ _ (region_mono R.le_succ (mem_region_pi.1 (mem_region_pi.1 r j.1) j.2))
    (mats_smul γ z j ▸ region_mono (by omega) (a j).mem_region)
  exact ⟨_, s, p, mul_smul δ γ z ▸ a.smul (fixes_anti (subset_univ _) f)⟩

theorem exists_tile (g : ι → LeafGroup) : ∃ Z ∈ 𝓝 g, IsTile Z := by
  obtain ⟨K, c, k⟩ : ∃ K, IsCompact K ∧ ∀ {p : Spot ι} {γ}, γ ∈ fixes p.face → mats γ ∈ K := ⟨_, isCompact_univ_pi fun _ => isCompact_iUnion SteinbergForms.Hs.isCompact_stab,
    fun {p _} h j _ => mem_iUnion.2 ((p j).exists_ne_zero.imp (mem_faceStabiliser.1 h j))⟩
  obtain ⟨C, d, n⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  have f (a) : ∀ᶠ x : _ × _ in 𝓝 (g, g), ∀ γ, mats γ ∈ K * K * K → γ • x.1 = x.2 → γ a = 1 := by
    have t : Tendsto (fun x : (ι → LeafGroup) × (ι → LeafGroup) => x.2 a * (x.1 a)⁻¹) (𝓝 (g, g)) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [t n, (finite_toGc d (((c.mul c).mul c).image (f := fun δ i => δ (a, i)) (by fun_prop))).eventually_all.2 fun γ _ =>
      eventually_imp_distrib_left.2 fun z : γ ≠ 1 => t.eventually_ne ((map_ne_one_iff _ Γ.toGc_injective).2 z).symm] with x u v γ w e
    replace e : x.2 a * (x.1 a)⁻¹ = Γ.toGc (γ a) := by simp [← e, smul_G]
    exact not_imp_not.1 (v _ ⟨e ▸ u, _, w, rfl⟩) e
  obtain ⟨Z, ⟨z, o⟩, h⟩ := (nhds_basis_opens g).prod_self.eventually_iff.1 (nhds_prod_eq (x := g) (y := g) ▸ eventually_all.2 f)
  exact ⟨Z, o.mem_nhds z, o.measurableSet, fun _ _ _ _ _ _ _ a b c s t => funext fun i =>
    h (mk_mem_prod s t) i _ (by rw [map_mul, map_mul]; exact mul_mem_mul (mul_mem_mul (k a) (k b)) (k c)) rfl⟩

theorem exists_tiles (S : Set ((ι × Fin 2) × Fin (m + 1))) : ∃ (k : ℕ) (Z : Fin k → _), (∀ j, IsTile (Z j)) ∧ ∀ g, ∃! j, g ∈ sweep S (Z j) := by
  choose U n t using exists_tile (ι := ι)
  obtain ⟨C, c, h⟩ := Γ.exists_compact_G deep.mem_nhds_one
  obtain ⟨s, -, cover⟩ := (isCompact_univ_pi fun _ : ι => c.image G.continuous_toGc).elim_nhds_subcover U fun g _ => n g
  let Z (j) := U (s.equivFin.symm j)
  refine ⟨_, fun j => Z j ∩ ⋂ i < j, (sweep S (Z i))ᶜ, fun j => (t _).inter (.biInter (to_countable _) fun _ _ => (measurableSet_sweep (t _).1 S).compl), fun g => ?_⟩
  have e (j) : g ∈ sweep S (Z j ∩ ⋂ i < j, (sweep S (Z i))ᶜ) ↔ g ∈ sweep S (Z j) ∧ ∀ i < j, g ∉ sweep S (Z i) :=
    ⟨fun ⟨γ, a, b, c⟩ => ⟨⟨γ, a, b⟩, by simpa [smul_mem_sweep a] using c⟩, fun ⟨⟨γ, a, b⟩, c⟩ => ⟨γ, a, b, by simpa [smul_mem_sweep a]⟩⟩
  obtain ⟨j, a, b⟩ := wellFounded_lt.has_min {j | g ∈ sweep S (Z j)} <| by
    obtain ⟨g, rfl⟩ := G.toGc_surjective.comp_left g
    choose γ a b using fun a => h (g a) 1
    obtain ⟨x, u, v⟩ := mem_iUnion₂.1 (@cover (γ • (G.toGc ∘ g)) fun i _ => ⟨_, a i, by simp [smul_G]⟩)
    exact ⟨s.equivFin ⟨x, u⟩, γ, fixes_of_deep (by simpa using b) S, by simpa [Z]⟩
  simp only [e]
  exact ⟨j, ⟨a, fun i l k => b i k l⟩, fun i k => le_antisymm (not_lt.1 (k.2 j · a)) (not_lt.1 (b i k.1))⟩

end SteinbergForms.Minors
