import Gln.GaussianModel.Ramanujan.FormalSchemes.Coverings.Fractions
import Gln.GaussianModel.Ramanujan.FormalSchemes.Coverings.LocalSections
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Coefficients

namespace RamanujanBound.Formal.Cover

open Filter Topology TensorProduct Variety Space
open MvPowerSeries (nat_le_order coeff_of_lt_order)

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p}

def Sections (_ : 𝔛.Model) (Γ Λ : Type) : Type := 𝔛.Z → Γ → 𝔛.SeriesOver Λ

variable (M : 𝔛.Model) (Γ Λ : Type) [Ring Λ] [Algebra k Λ]

noncomputable instance : Ring (Sections M Γ Λ) := inferInstanceAs (Ring (𝔛.Z → Γ → 𝔛.SeriesOver Λ))

section

variable {M Γ Λ}

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] [Algebra k Λ]

theorem mul_apply (Φ Ψ : Sections M Γ Λ) (y γ) : (Φ * Ψ) y γ = Φ y γ * Ψ y γ := rfl

theorem sum_apply {ι : Type} (t : Finset ι) (Φ : ι → Sections M Γ Λ) (y γ) : (∑ i ∈ t, Φ i) y γ = ∑ i ∈ t, Φ i y γ :=
  map_sum (AddMonoidHom.mk' (fun Φ : Sections M Γ Λ => Φ y γ) fun _ _ => rfl) ..

end

noncomputable instance : Algebra M.X.A (Sections M Γ Λ) :=
  RingHom.toAlgebra' (S := Sections M Γ Λ) (RingHom.pi fun y => RingHom.pi fun _ : Γ => (𝔛.scalar Λ).comp (M.taylor y).toRingHom)
    fun _ _ => funext₂ fun _ _ => scalar_comm _ _

variable {Λ}

noncomputable def seriesAt (y : 𝔛.Z) : M.X.A ⊗[k] Λ →ₐ[k] 𝔛.SeriesOver Λ :=
  Algebra.TensorProduct.lift ((MvPowerSeries.mapAlgHom (Algebra.ofId k Λ)).comp (M.taylor y))
    ⟨MvPowerSeries.C, fun _ => MvPowerSeries.algebraMap_apply.symm⟩ fun _ _ => scalar_comm _ _

@[simp] theorem seriesAt_tmul (y a) (r : Λ) : seriesAt M y (a ⊗ₜ r) = 𝔛.scalar Λ (M.taylor y a) * .C r := rfl

noncomputable def toSections : M.X.A ⊗[k] Λ →ₐ[M.X.A] Sections M Γ Λ where
  toRingHom := RingHom.pi fun y => RingHom.pi fun _ : Γ => (seriesAt M y).toRingHom
  commutes' a := funext₂ fun y _ => show seriesAt M y (a ⊗ₜ 1) = 𝔛.scalar Λ (M.taylor y a) by simp

theorem coeff_seriesAt (y α i) (b : M.X.A ⊗[k] Λ) :
    (M.taylor y ((M.X.constBasis Λ).coord i b)).coeff α = (Module.Basis.ofVectorSpace k Λ).coord i ((seriesAt M y b).coeff α) := by
  induction b with
  | tmul a r => simp [constBasis, ← Algebra.smul_def, mul_comm]
  | add _ _ a b => simp only [map_add, a, b]

variable {M Γ}

@[simp] theorem toSections_apply (b : M.X.A ⊗[k] Λ) (y γ) : toSections M Γ b y γ = seriesAt M y b := rfl

variable [Group Γ] (C : M.X.Covering Γ)

variable (Λ) in
def null (ξ : M.X.Point) (γ : Γ) (m : ℕ) : Submodule M.X.A (Sections M Γ Λ) where
  carrier := {Φ | ∀ᶠ y in comap M.pt (𝓝 ξ), m ≤ (Φ y (γ * link C ξ (M.pt y))).order}
  zero_mem' := Eventually.of_forall (f := comap M.pt (𝓝 ξ)) fun _ => le_top.trans (MvPowerSeries.order_zero (R := Λ)).ge
  add_mem' a b := by
    simp only [Set.mem_ofPred_eq] at a b ⊢
    filter_upwards [a, b] with _ a b using le_order_add a b
  smul_mem' _ _ a := by
    simp only [Set.mem_ofPred_eq] at a ⊢
    filter_upwards [a] with _ a using le_order_mul_left _ a

variable {C} {ξ η : M.X.Point} {γ : Γ} {m n : ℕ} {Φ : Sections M Γ Λ} {g : M.X.G}

theorem mem_null : Φ ∈ null Λ C ξ γ m ↔ ∀ᶠ y in comap M.pt (𝓝 ξ), m ≤ (Φ y (γ * link C ξ (M.pt y))).order := .rfl

theorem null_mul (h : Φ ∈ null Λ C ξ γ m) (Ψ) : Φ * Ψ ∈ null Λ C ξ γ m := mem_null.2 ((mem_null.1 h).mono fun _ => le_order_mul_right _)

theorem mul_null (Ψ) (h : Φ ∈ null Λ C ξ γ m) : Ψ * Φ ∈ null Λ C ξ γ m := mem_null.2 ((mem_null.1 h).mono fun _ => le_order_mul_left _)

theorem null_anti (l : m ≤ n) : null Λ C ξ γ n ≤ null Λ C ξ γ m := fun _ h => mem_null.2 ((mem_null.1 h).mono fun _ => (Nat.cast_le.2 l).trans)

variable (C) in
def IsSection (g : M.X.G) (Φ : Sections M Γ Λ) : Prop := ∀ x γ, 𝔛.IsGermOver (M.weight g) x fun y => Φ y (γ * link C (M.pt x) (M.pt y))

variable (e : C.I = M.I)
include e

theorem null_of_le (z : ξ ∈ C.Z) (l : ξ ≤ η) : null Λ C η (γ * C.move ξ η) m ≤ null Λ C ξ γ m := fun Φ h => by
  refine mem_null.2 <| ((link_of_le C z l).comap M.pt).mp (((mem_null.1 h).filter_mono (comap_mono (Point.le_iff_specializes.1 l))).mono fun y a b => ?_)
  rwa [← b (e.le.trans (pt_mem M y)), ← mul_assoc]

variable (Λ) in
theorem eventually_null (N : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ ξ ∈ C.Z, ∀ γ g, ∀ b ∈ M.X.constDeg Λ g,
    toSections M Γ b ∈ null Λ C ξ γ m → b ∈ ξ.near (C.I ^ N • ⊤) := by
  filter_upwards [eventually_near M N] with m H ξ z γ g b hb h
  rw [← (M.X.constBasis Λ).linearCombination_repr b, e]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨s, hs, h⟩ := H ξ (e.ge.trans z) g _ (coord_mem i hb) <| (mem_null.1 h).mono fun y l => nat_le_order fun α d => by
    rw [coeff_seriesAt, coeff_of_lt_order (f := seriesAt M y b) (lt_of_lt_of_le (Nat.cast_lt.2 d) l), map_zero]
  exact ⟨s, hs, (smul_assoc s.val _ (M.X.constBasis Λ i)).subst (Submodule.smul_mem_smul h trivial)⟩

theorem IsSection.exists_fraction (h : IsSection C g Φ) (z : ξ ∈ C.Z) (γ : Γ) (m : ℕ) :
    ∃ s : M.X.Form, s.val ∉ ξ.ideal ∧ ∃ b ∈ M.X.constDeg Λ (g + s.deg), s.val • Φ - toSections M Γ b ∈ null Λ C ξ γ m := by
  obtain ⟨x, l⟩ := exists_le_pt M (e.ge.trans z)
  let δ := γ * C.move ξ (M.pt x)
  have mem {Ψ : Sections M Γ Λ} (h : ∀ᶠ y in 𝓝 x, m ≤ (Ψ y (δ * link C (M.pt x) (M.pt y))).order) : Ψ ∈ null Λ C ξ γ m :=
    null_of_le e z l (mem_null.2 <| h.filter_mono (M.isEmbedding.nhds_eq_comap x).ge)
  obtain ⟨G, hG, close⟩ := h x δ m
  let up : (𝔛.Z → 𝔛.SeriesOver Λ) →+ Sections M Γ Λ := .mk' (fun G y _ => G y) fun _ _ => rfl
  suffices ∃ s : M.X.Form, s.val ∉ ξ.ideal ∧ ∃ b ∈ M.X.constDeg Λ (g + s.deg), s.val • up G - toSections M Γ b ∈ null Λ C ξ γ m by
    obtain ⟨s, hs, b, hb, h⟩ := this
    exact ⟨s, hs, b, hb, by simpa [smul_sub] using add_mem (Submodule.smul_mem _ s.val (mem (Ψ := Φ - up G) close)) h⟩
  clear close
  induction hG using AddSubmonoid.closure_induction with
  | zero => exact ⟨1, ξ.ideal.one_notMem, 0, zero_mem _, by simp⟩
  | add G H _ _ u v =>
    obtain ⟨s, hs, a, ha, u⟩ := u
    obtain ⟨t, ht, b, hb, v⟩ := v
    refine ⟨s * t, ξ.isPrime.mul_notMem hs ht, t.val • a + s.val • b,
      add_mem ((M.X.const Λ).smul_mem' t.mem ha (by simp; abel)) ((M.X.const Λ).smul_mem' s.mem hb (by simp; abel)), ?_⟩
    convert add_mem (Submodule.smul_mem _ t.val u) (Submodule.smul_mem _ s.val v) using 1
    simp only [map_add, map_smul, Form.val_mul]
    module
  | mem G h =>
    obtain ⟨r, f, hf, rfl⟩ := h
    obtain ⟨s, hs, a, ha, h⟩ := Cover.exists_fraction M hf m
    refine ⟨s, mt (@l _) hs, a ⊗ₜ r, tmul_mem_constDeg ha r, mem ?_⟩
    filter_upwards [(M.opens s).isOpen.mem_nhds (M.mem_opens.2 hs)] with y hy
    convert le_order_mul_left (.C r) ((le_order (h y hy)).trans (MvPowerSeries.le_order_map (algebraMap k Λ))) using 2
    change 𝔛.scalar Λ (M.taylor y s.val) * (.C r * 𝔛.scalar Λ (f y)) - 𝔛.scalar Λ (M.taylor y a) * .C r = _
    rw [scalar_left_comm, (scalar_comm _ (.C r)).eq, map_sub, map_mul, mul_sub]

end RamanujanBound.Formal.Cover
