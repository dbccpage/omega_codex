import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
section

namespace PhiModuleTheory.X.AdditiveMapsKillingSubmodule
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem card_torsion (c m : ℕ) :
    Nat.card {y : ZMod (p ^ m) // p ^ c • y = 0} ≤ p ^ c := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  rcases le_or_gt m c with h | h
  · calc Nat.card {y : ZMod (p ^ m) // p ^ c • y = 0} ≤ Nat.card (ZMod (p ^ m)) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = p ^ m := by simp [Nat.card_eq_fintype_card, ZMod.card]
      _ ≤ p ^ c := Nat.pow_le_pow_right hp h
  · have key : ∀ y : {y : ZMod (p ^ m) // p ^ c • y = 0},
        p ^ (m - c) ∣ y.1.val := by
      rintro ⟨y, hy⟩
      have h1 : ((p ^ c * y.val : ℕ) : ZMod (p ^ m)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        simpa [nsmul_eq_mul] using hy
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 : p ^ m = p ^ c * p ^ (m - c) := by rw [← pow_add]; congr 1; omega
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp c) ((Eq.dvd h2.symm).trans h1)
    let F : {y : ZMod (p ^ m) // p ^ c • y = 0} → Fin (p ^ c) := fun y =>
      ⟨y.1.val / p ^ (m - c), by
        have h2 : p ^ m = p ^ c * p ^ (m - c) := by rw [← pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp _), ← h2]
        exact ZMod.val_lt _⟩
    have hF : Function.Injective F := by
      intro x y hxy
      have h3 : x.1.val / p ^ (m - c) = y.1.val / p ^ (m - c) := congrArg Fin.val hxy
      have h4 : x.1.val = y.1.val := by
        rw [← Nat.div_mul_cancel (key x), ← Nat.div_mul_cancel (key y), h3]
      exact Subtype.ext (ZMod.val_injective _ h4)
    simpa using Nat.card_le_card_of_injective F hF

theorem map_smul_zmod {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (m : ℕ)
    (φ : M →+ ZMod (p ^ m)) (a : ℤ_[p]) (x : M) :
    φ (a • x) = PadicInt.toZModPow m a * φ x := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  set c := (PadicInt.toZModPow (p := p) m a).val with hc
  have h1 : a - (c : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hc, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨b, hb⟩ := h1
  have h2 : a = (c : ℤ_[p]) + (p : ℤ_[p]) ^ m * b := by rw [← hb]; ring
  have h3 : a • x = c • x + p ^ m • (b • x) := by
    conv_lhs => rw [h2]
    rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [h3, map_add, map_nsmul, map_nsmul]
  have h4 : (PadicInt.toZModPow (p := p) m a) = (c : ZMod (p ^ m)) := by
    rw [hc, ZMod.natCast_zmod_val]
  rw [h4]
  simp [nsmul_eq_mul]

def Kill {M : Type} [AddCommGroup M] (R : Set M) (m : ℕ) : Type :=
  {φ : M →+ ZMod (p ^ m) // ∀ x ∈ R, φ x = 0}

theorem ext_basis {M J : Type} [AddCommGroup M] [Module ℤ_[p] M] [Fintype J]
    (b : Module.Basis J ℤ_[p] M) (m : ℕ) (φ ψ : M →+ ZMod (p ^ m)) (h : ∀ i, φ (b i) = ψ (b i)) :
    φ = ψ := by
  ext x
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul_zmod, map_smul_zmod, h]

theorem count_kill {M J : Type} [AddCommGroup M] [Module ℤ_[p] M] [Fintype J]
    (b : Module.Basis J ℤ_[p] M) (R : Submodule ℤ_[p] M) :
    ∃ (n C : ℕ) (v : Fin n → M), (R : Set M) ⊆ Submodule.span ℤ_[p] (Set.range v) ∧
      n ≤ Fintype.card J ∧ ∀ m, Finite (Kill (p := p) (R : Set M) m) ∧
        Nat.card (Kill (p := p) (R : Set M) m) ≤ C * (p ^ m) ^ (Fintype.card J - n) := by
  classical
  obtain ⟨n, ⟨bM, bN, f, a, snf⟩⟩ := Submodule.smithNormalForm b R
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ha : ∀ j, a j ≠ 0 := by
    intro j h0
    have := snf j
    rw [h0, zero_smul] at this
    exact bN.ne_zero j (Subtype.ext this)
  let cc : ℕ := ∑ j, (a j).valuation
  have hdiv : ∀ j, p ^ cc • bM (f j) ∈ R := by
    intro j
    have h1 : (a j).valuation ≤ cc :=
      Finset.single_le_sum (f := fun j => (a j).valuation) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    obtain ⟨u, v, hv, hu⟩ : ∃ (u : ℤ_[p]ˣ) (v : ℕ), v ≤ cc ∧ a j = u * (p : ℤ_[p]) ^ v :=
      ⟨_, _, h1, PadicInt.unitCoeff_spec (ha j)⟩
    have h3 : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (cc - v) * a j = (p : ℤ_[p]) ^ cc := by
      have h5 : (p : ℤ_[p]) ^ cc = (p : ℤ_[p]) ^ (cc - v) * (p : ℤ_[p]) ^ v := by
        rw [← pow_add]; congr 1; omega
      have h6 : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by simp
      rw [hu, h5]
      linear_combination ((p : ℤ_[p]) ^ (cc - v) * (p : ℤ_[p]) ^ v) * h6
    have h4 : p ^ cc • bM (f j) = (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (cc - v)) • (bN j : M) := by
      rw [snf j, smul_smul, h3, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rw [h4]
    exact R.smul_mem _ (bN j).2
  refine ⟨n, (p ^ cc) ^ n, fun j => (bN j : M), ?_, ?_, fun m => ?_⟩
  · intro x hx
    have := bN.sum_repr ⟨x, hx⟩
    have h2 := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · simpa using Fintype.card_le_of_injective f f.injective
  have : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  let J' := {i // i ∉ Set.range f}
  let Y := {y : ZMod (p ^ m) // p ^ cc • y = 0}
  let F : Kill (p := p) (R : Set M) m → (J' → ZMod (p ^ m)) × (Fin n → Y) := fun φ =>
    (fun i => φ.1 (bM i.1), fun j => ⟨φ.1 (bM (f j)), by rw [← map_nsmul]; exact φ.2 _ (hdiv j)⟩)
  have hF : Function.Injective F := by
    intro φ ψ h
    refine Subtype.ext (ext_basis bM m _ _ fun i => ?_)
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) j)
    · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
  refine ⟨Finite.of_injective F hF, ?_⟩
  have hJ : Nat.card J' = Fintype.card J - n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_range]
    simp
  calc _ ≤ Nat.card ((J' → ZMod (p ^ m)) × (Fin n → Y)) := Nat.card_le_card_of_injective F hF
    _ = (p ^ m) ^ Nat.card J' * Nat.card Y ^ n := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun]
      simp [Nat.card_eq_fintype_card, ZMod.card]
    _ ≤ (p ^ m) ^ (Fintype.card J - n) * (p ^ cc) ^ n := by
      rw [hJ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_torsion cc m) n)
    _ = _ := mul_comm _ _

end
end PhiModuleTheory.X.AdditiveMapsKillingSubmodule
end
section

open scoped Matrix

namespace PhiModuleTheory.X.PairingDualBound
open PadicHodge
noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {ι : Type} [Fintype ι] [DecidableEq ι]

def pair : (ι → E) →ₗ[ℚ_[p]] (ι → E) →ₗ[ℚ_[p]] ℚ_[p] :=
  LinearMap.mk₂ ℚ_[p] (fun f x => Algebra.trace ℚ_[p] E (f ⬝ᵥ x))
    (fun a b x => by simp [add_dotProduct])
    (fun c a x => by simp [smul_dotProduct])
    (fun a x y => by simp [dotProduct_add])
    (fun c a x => by simp [dotProduct_smul])

theorem pair_apply (f x : ι → E) : pair f x = Algebra.trace ℚ_[p] E (f ⬝ᵥ x) := rfl

theorem pair_eq_zero (f : ι → E) (h : ∀ x, pair f x = 0) : f = 0 := by
  funext i
  have h1 : ∀ y : E, Algebra.trace ℚ_[p] E (f i * y) = 0 := by
    intro y
    have := h (Pi.single i y)
    simpa [pair_apply, dotProduct_single] using this
  have hn := traceForm_nondegenerate ℚ_[p] E
  exact hn.1 (f i) fun y => by simpa [Algebra.traceForm_apply] using h1 y

theorem pair_surj : Function.Surjective (pair (p := p) (E := E) (ι := ι)) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 ?_
  · exact (Subspace.dual_finrank_eq).symm
  · rw [injective_iff_map_eq_zero]
    intro f hf
    exact pair_eq_zero f fun x => by rw [hf]; rfl

variable (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E)

def cyclotomicCoinvariantSpan : Submodule ℚ_[p] (ι → E) :=
  Submodule.span ℚ_[p] {y | ∃ g ∈ H, ∃ x, y = ρ g *ᵥ x - cyclotomicCharacterCoeffField E g • x}

theorem dual_bound : Module.finrank ℚ_[p] (ι → E) ≤ Module.finrank ℚ_[p] (cyclotomicCoinvariantSpan H ρ) +
    Module.finrank ℚ_[p] E * Module.finrank E (dInv H ρ) := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (cyclotomicCoinvariantSpan H ρ)
  have h2 : (cyclotomicCoinvariantSpan H ρ).dualAnnihilator ≤ ((dInv H ρ).restrictScalars ℚ_[p]).map pair := by
    intro a ha
    obtain ⟨f, rfl⟩ := pair_surj a
    refine ⟨f, ?_, rfl⟩
    intro g hg
    rw [Submodule.mem_dualAnnihilator] at ha
    have h3 : f ᵥ* ρ g - cyclotomicCharacterCoeffField E g • f = 0 := by
      refine pair_eq_zero _ fun x => ?_
      have h4 := ha (ρ g *ᵥ x - cyclotomicCharacterCoeffField E g • x) (Submodule.subset_span ⟨g, hg, x, rfl⟩)
      rw [pair_apply] at h4 ⊢
      rw [dotProduct_sub, Matrix.dotProduct_mulVec] at h4
      rw [sub_dotProduct]
      simpa [dotProduct_smul, smul_dotProduct] using h4
    exact sub_eq_zero.1 h3
  have h5 := (Submodule.finrank_mono h2).trans (Submodule.finrank_map_le _ _)
  have h6 : Module.finrank ℚ_[p] ((dInv H ρ).restrictScalars ℚ_[p]) =
      Module.finrank ℚ_[p] E * Module.finrank E (dInv H ρ) := by
    rw [Module.finrank_mul_finrank ℚ_[p] E (dInv H ρ)]
    rfl
  omega

end
end PhiModuleTheory.X.PairingDualBound
end
section

open scoped Matrix

namespace PhiModuleTheory.X.CardFinrankBound
open PadicHodge
noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def up (E : PadicCoeffField p) : OE E →+* E where
  toFun x := ⟨x.1, x.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem up_val (x : OE E) : ((up E x : E) : Qp p) = x.1 := rfl

theorem up_inj : Function.Injective (up E) := fun a b h =>
  Subtype.ext (congrArg (fun y : E => (y : Qp p)) h)

open Classical in
def dn (x : E) : OE E := if h : ‖(x : Qp p)‖ ≤ 1 then ⟨x.1, x.2, h⟩ else 0

theorem up_dn {x : E} (h : ‖(x : Qp p)‖ ≤ 1) : up E (dn x) = x := by
  rw [dn, dif_pos h]; rfl

theorem dn_up (x : OE E) : dn (up E x) = x := up_inj (up_dn x.2.2)

theorem up_smul (a : ℤ_[p]) (x : OE E) : up E (a • x) = a • up E x := rfl

theorem algClosure_norm_prime_lt_one : ‖(p : Qp p)‖ < 1 := npQ (p := p) ▸ norm_p_lt
theorem algClosure_norm_prime_pos : 0 < ‖(p : Qp p)‖ := npQ (p := p) ▸ norm_p_padicComplex_pos

theorem scale (B : ℝ) : ∃ c : ℕ, ‖(p : Qp p)‖ ^ c * B ≤ 1 := by
  rcases le_or_gt B 0 with h | h
  · exact ⟨0, by simp; linarith⟩
  · obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (div_pos one_pos h) (algClosure_norm_prime_lt_one (p := p))
    exact ⟨c, ((lt_div_iff₀ h).1 hc).le⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def wv (E : PadicCoeffField p) (ι : Type) : (ι → OE E) →ₗ[ℤ_[p]] (ι → E) where
  toFun x i := up E (x i)
  map_add' _ _ := by funext i; simp
  map_smul' a x := by funext i; exact up_smul a (x i)

theorem wv_injective : Function.Injective (wv E ι) := fun _ _ h =>
  funext fun i => up_inj (congrFun h i)

theorem wv_dn_of_norm_le_one {y : ι → E} (h : ∀ i, ‖(y i : Qp p)‖ ≤ 1) : wv E ι (fun i => dn (y i)) = y :=
  funext fun i => up_dn (h i)

variable (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E)

def rT (g : Γ p) : Matrix ι ι (OE E) := (ρ g).map dn

def chi (g : Γ p) : ℤ_[p] := ((cyclotomicCharacter (Qp p) p g.toRingEquiv).val : ℤ_[p])

theorem cyclotomicCoeff_smul_eq (g : Γ p) (x : ι → E) : cyclotomicCharacterCoeffField E g • x = chi g • x := by
  funext i
  show algebraMap ℚ_[p] E (chi g : ℚ_[p]) * x i = chi g • x i
  apply Subtype.ext
  have h1 : ((chi g • x i : E) : Qp p) = chi g • (x i : Qp p) := rfl
  rw [h1, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

variable {H ρ}

theorem entry_le (hs : IsCongruentOneModP H ρ) {g : Γ p} (hg : g ∈ H) (i j : ι) : ‖(ρ g i j : Qp p)‖ ≤ 1 := by
  have h1 := hs g hg i j
  have h2 : ρ g i j = (ρ g - 1) i j + (1 : Matrix ι ι E) i j := by simp
  rw [h2, IntermediateField.coe_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans (algClosure_norm_prime_lt_one (p := p)).le) ?_)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    simp
  · rw [Matrix.one_apply_ne hij]
    simp

theorem map_integralModel_eq (hs : IsCongruentOneModP H ρ) {g : Γ p} (hg : g ∈ H) : (rT ρ g).map (up E) = ρ g := by
  ext i j
  simp only [rT, Matrix.map_apply]
  rw [up_dn (entry_le hs hg i j)]

theorem map_up_inj : Function.Injective fun M : Matrix ι ι (OE E) => M.map (up E) :=
  Matrix.map_injective up_inj

theorem integralModel_mul (hs : IsCongruentOneModP H ρ) (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) {a b : Γ p}
    (ha : a ∈ H) (hb : b ∈ H) : rT ρ (a * b) = rT ρ a * rT ρ b := by
  apply map_up_inj
  show (rT ρ (a * b)).map (up E) = (rT ρ a * rT ρ b).map (up E)
  rw [Matrix.map_mul, map_integralModel_eq hs (H.mul_mem ha hb), map_integralModel_eq hs ha, map_integralModel_eq hs hb, hm a ha b hb]

theorem integralModel_one (hs : IsCongruentOneModP H ρ) (h1 : ρ 1 = 1) : rT ρ 1 = 1 := by
  apply map_up_inj
  show (rT ρ 1).map (up E) = (1 : Matrix ι ι (OE E)).map (up E)
  rw [map_integralModel_eq hs H.one_mem, h1, Matrix.map_one _ (map_zero _) (map_one _)]

theorem wv_rT_mulVec (hs : IsCongruentOneModP H ρ) {g : Γ p} (hg : g ∈ H) (x : ι → OE E) :
    wv E ι (rT ρ g *ᵥ x) = ρ g *ᵥ wv E ι x := by
  conv_rhs => rw [← map_integralModel_eq hs hg]
  funext i
  exact RingHom.map_mulVec (up E) (rT ρ g) x i

theorem exists_integralModel_eq_one_add_prime_smul (hs : IsCongruentOneModP H ρ) {g : Γ p} (hg : g ∈ H) :
    ∃ X : Matrix ι ι (OE E), rT ρ g = 1 + (p : OE E) • X := by
  have hp0 : (p : Qp p) ≠ 0 := norm_pos_iff.1 algClosure_norm_prime_pos
  have hpE : ((p : E) : Qp p) = p := by simp
  have hpE0 : (p : E) ≠ 0 := fun h => hp0 (by rw [← hpE, h]; rfl)
  refine ⟨((ρ g - 1).map fun x => (p : E)⁻¹ * x).map dn, ?_⟩
  apply map_up_inj
  show (rT ρ g).map (up E) = _
  rw [map_integralModel_eq hs hg]
  ext i j
  have hle : ‖(((p : E)⁻¹ * (ρ g - 1) i j : E) : Qp p)‖ ≤ 1 := by
    rw [IntermediateField.coe_mul, norm_mul, IntermediateField.coe_inv, norm_inv, hpE,
      inv_mul_le_iff₀ algClosure_norm_prime_pos, mul_one]
    exact hs g hg i j
  have h2 : (ρ g) i j = (1 : Matrix ι ι E) i j + (p : E) * ((p : E)⁻¹ * (ρ g - 1) i j) := by
    rw [mul_inv_cancel_left₀ hpE0]; simp
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
    map_natCast, Matrix.one_apply]
  rw [up_dn hle, h2]
  simp [Matrix.one_apply]

variable (H ρ)

def TwistedAugmentationSpan : Submodule ℤ_[p] (ι → OE E) :=
  Submodule.span ℤ_[p] {y | ∃ g ∈ H, ∃ x, y = rT ρ g *ᵥ x - chi g • x}

variable {H ρ}
variable [FiniteDimensional ℚ_[p] E]

theorem exists_scale (y : ι → E) : ∃ (c : ℕ) (x : ι → OE E), (p : ℚ_[p]) ^ c • y = wv E ι x := by
  obtain ⟨c, hc⟩ := scale (p := p) (∑ i, ‖(y i : Qp p)‖)
  have h : ∀ i, ‖(((p : ℚ_[p]) ^ c • y) i : Qp p)‖ ≤ 1 := by
    intro i
    have h1 : ((((p : ℚ_[p]) ^ c • y) i : E) : Qp p) = (p : Qp p) ^ c * (y i : Qp p) := by
      simp [Algebra.smul_def]
    rw [h1, norm_mul, norm_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)) hc
    exact Finset.single_le_sum (f := fun i => ‖(y i : Qp p)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact ⟨c, _, (wv_dn_of_norm_le_one h).symm⟩

theorem card_le_finrank {J : Type} [Fintype J] (b : Module.Basis J ℤ_[p] (ι → OE E)) :
    Fintype.card J ≤ Fintype.card ι * Module.finrank ℚ_[p] E := by
  have h1 : LinearIndependent ℤ_[p] (wv E ι ∘ b) :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 wv_injective)
  have h2 : LinearIndependent ℚ_[p] (wv E ι ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 h1
  have h3 := h2.fintype_card_le_finrank
  simpa [Module.finrank_pi_fintype] using h3

theorem rank_bound (hs : IsCongruentOneModP H ρ) {n : ℕ} (v : Fin n → ι → OE E)
    (hv : (TwistedAugmentationSpan H ρ : Set (ι → OE E)) ⊆ Submodule.span ℤ_[p] (Set.range v)) :
    Fintype.card ι * Module.finrank ℚ_[p] E ≤ n + Module.finrank ℚ_[p] E * Module.finrank E (dInv H ρ) := by
  have h1 := PairingDualBound.dual_bound H ρ
  have h2 : PairingDualBound.cyclotomicCoinvariantSpan H ρ ≤ Submodule.span ℚ_[p] (Set.range (wv E ι ∘ v)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, x, rfl⟩
    obtain ⟨c, x', hc⟩ := exists_scale x
    have hp0 : ((p : ℚ_[p]) ^ c) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h3 : (p : ℚ_[p]) ^ c • (ρ g *ᵥ x - cyclotomicCharacterCoeffField E g • x) = wv E ι (rT ρ g *ᵥ x' - chi g • x') := by
      rw [map_sub, map_smul, wv_rT_mulVec hs hg, ← hc, cyclotomicCoeff_smul_eq, smul_sub, Matrix.mulVec_smul, smul_comm]
    have h4 : rT ρ g *ᵥ x' - chi g • x' ∈ Submodule.span ℤ_[p] (Set.range v) :=
      hv (Submodule.subset_span ⟨g, hg, x', rfl⟩)
    have h5 : ∀ y ∈ Submodule.span ℤ_[p] (Set.range v),
        wv E ι y ∈ Submodule.span ℚ_[p] (Set.range (wv E ι ∘ v)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul a b _ hb =>
        rw [map_smul, ← algebraMap_smul ℚ_[p] a]
        exact Submodule.smul_mem _ _ hb
    have h6 := Submodule.smul_mem _ ((p : ℚ_[p]) ^ c)⁻¹ (h5 _ h4)
    rwa [← h3, smul_smul, inv_mul_cancel₀ hp0, one_smul] at h6
  have h3 : Module.finrank ℚ_[p] (PairingDualBound.cyclotomicCoinvariantSpan H ρ) ≤ n :=
    (Submodule.finrank_mono h2).trans ((finrank_range_le_card (R := ℚ_[p]) (wv E ι ∘ v)).trans (by simp))
  have h4 : Module.finrank ℚ_[p] (ι → E) = Fintype.card ι * Module.finrank ℚ_[p] E := by
    simp [Module.finrank_pi_fintype]
  omega

end
end PhiModuleTheory.X.CardFinrankBound
end
section

namespace PhiModuleTheory.X.QuotientRankRootsOfUnity
open PadicHodge
noncomputable section

theorem quot_rank {L S : Type} [AddCommGroup L] [AddCommGroup S] (i : L →+ S)
    (hi : Function.Injective i) (U₀ : AddSubgroup L) {k : ℕ}
    (e : (S ⧸ i.range) ≃+ (Fin k → ℤ)) (hf : Module.Finite ℤ (L ⧸ U₀))
    (hr : Module.finrank ℤ (L ⧸ U₀) = 1) :
    Module.Finite ℤ (S ⧸ U₀.map i) ∧ Module.finrank ℤ (S ⧸ U₀.map i) = k + 1 := by
  have hle : U₀.map i ≤ i.range := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  let ψ0 : (S ⧸ U₀.map i) →+ (Fin k → ℤ) :=
    QuotientAddGroup.lift _ (e.toAddMonoidHom.comp (QuotientAddGroup.mk' i.range)) (fun x hx => by
      have : (x : S ⧸ i.range) = 0 := (QuotientAddGroup.eq_zero_iff x).2 (hle hx)
      show e (x : S ⧸ i.range) = 0
      rw [this, map_zero])
  let ψ : (S ⧸ U₀.map i) →ₗ[ℤ] (Fin k → ℤ) := ψ0.toIntLinearMap
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e.symm y)
    refine ⟨(s : S ⧸ U₀.map i), ?_⟩
    show e (s : S ⧸ i.range) = y
    rw [hs]; simp
  let j0 : (L ⧸ U₀) →+ (S ⧸ U₀.map i) :=
    QuotientAddGroup.map U₀ (U₀.map i) i (fun x hx => ⟨x, hx, rfl⟩)
  let j : (L ⧸ U₀) →ₗ[ℤ] (S ⧸ U₀.map i) := j0.toIntLinearMap
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      intro h
      have h1 : ((i x : S) : S ⧸ U₀.map i) = 0 := h
      rw [QuotientAddGroup.eq_zero_iff] at h1 ⊢
      obtain ⟨y, hy, hyx⟩ := h1
      rwa [← hi hyx]
  have hrange : LinearMap.range j = LinearMap.ker ψ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientAddGroup.induction_on with
      | H x =>
        show e ((i x : S) : S ⧸ i.range) = 0
        have : ((i x : S) : S ⧸ i.range) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
        rw [this, map_zero]
    · induction y using QuotientAddGroup.induction_on with
      | H s =>
        intro h
        have h1 : e (s : S ⧸ i.range) = 0 := h
        have h2 : (s : S ⧸ i.range) = 0 := by simpa using h1
        obtain ⟨x, rfl⟩ := (QuotientAddGroup.eq_zero_iff _).1 h2
        exact ⟨(x : L ⧸ U₀), rfl⟩
  let eK : (L ⧸ U₀) ≃ₗ[ℤ] LinearMap.ker ψ :=
    (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hrange)
  let eQ := ψ.quotKerEquivOfSurjective hψ
  haveI : Module.Finite ℤ (LinearMap.ker ψ) := Module.Finite.equiv eK
  haveI : Module.Finite ℤ ((S ⧸ U₀.map i) ⧸ LinearMap.ker ψ) := Module.Finite.equiv eQ.symm
  have hfin : Module.Finite ℤ (S ⧸ U₀.map i) := Module.Finite.of_submodule_quotient (LinearMap.ker ψ)
  refine ⟨hfin, ?_⟩
  have h1 := (LinearMap.ker ψ).finrank_quotient_add_finrank
  rw [eQ.finrank_eq, ← eK.finrank_eq, hr] at h1
  simpa using h1.symm

variable {p : ℕ} [Fact p.Prime]

theorem exists_prim (m : ℕ) : ∃ ζ : Qp p, IsPrimitiveRoot ζ (p ^ m) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  have : NeZero ((p ^ m : ℕ) : Qp p) := ⟨by exact_mod_cast (pow_pos hp m).ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem pow_inj_zmod {ζ : Qp p} {m : ℕ} (h : IsPrimitiveRoot ζ (p ^ m)) {a b : ℕ} (e : ζ ^ a = ζ ^ b) :
    (a : ZMod (p ^ m)) = b := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h0 : ζ ≠ 0 := h.ne_zero (pow_pos hp m).ne'
  have key : ∀ {a b : ℕ}, ζ ^ a = ζ ^ b → a ≤ b → (a : ZMod (p ^ m)) = b := by
    intro a b e hab
    have h1 : ζ ^ (b - a) = 1 := by
      have h2 : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, e]
      exact mul_left_cancel₀ (pow_ne_zero _ h0) h2
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.modEq_iff_dvd' hab).2 (h.dvd_of_pow_eq_one _ h1)
  rcases le_total a b with hab | hab
  · exact key e hab
  · exact (key e.symm hab).symm

open CardFinrankBound in
theorem exists_injective_hom_to_cyclotomic_maps {H N : Subgroup (Γ p)} {Q S A : Type} [Group Q] [AddCommGroup S] [AddCommGroup A]
    (π : H →* Q) (ρS : Representation ℤ Q S) (i : Additive (fixedFieldUnits N) →+ S)
    (hi : Function.Injective i)
    (hc : ∀ (g : H) (x y : fixedFieldUnits N), ((y : (Qp p)ˣ) : Qp p) = g.1 ((x : (Qp p)ˣ) : Qp p) →
      i (Additive.ofMul y) = ρS (π g) (i (Additive.ofMul x)))
    {k : ℕ} (e : (S ⧸ i.range) ≃+ (Fin k → ℤ)) (τ : Representation ℤ Q A) (m : ℕ)
    (hA : ∀ a : A, p ^ m • a = 0) :
    ∃ F : EquivariantLinearMap τ ρS → {φ : A →+ ZMod (p ^ m) //
        ∀ (g : H) x, φ (τ (π g) x) = PadicInt.toZModPow m (CardFinrankBound.chi g.1) * φ x}, Function.Injective F := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hne : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) m
  have hy : ∀ (f : EquivariantLinearMap τ ρS) (x : A), ∃ (y : fixedFieldUnits N) (a : ZMod (p ^ m)),
      f.1 x = i (Additive.ofMul y) ∧ ((y : (Qp p)ˣ) : Qp p) = ζ ^ a.val := by
    intro f x
    have h1 : p ^ m • f.1 x = 0 := by
      rw [← map_nsmul, hA, map_zero]
    have h2 : e ((f.1 x : S) : S ⧸ i.range) = 0 := by
      have h3 : p ^ m • e ((f.1 x : S) : S ⧸ i.range) = 0 := by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, h1]; simp
      funext t
      have h4 := congrFun h3 t
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_zero] at h4
      exact h4.resolve_left (pow_pos hp m).ne'
    have h5 : ((f.1 x : S) : S ⧸ i.range) = 0 := by simpa using h2
    obtain ⟨l, hl⟩ := (QuotientAddGroup.eq_zero_iff _).1 h5
    have h6 : p ^ m • l = 0 := hi (by rw [map_nsmul, hl, h1, map_zero])
    have h7 : (Additive.toMul l) ^ p ^ m = 1 := h6
    have h8 : (((Additive.toMul l : fixedFieldUnits N) : (Qp p)ˣ) : Qp p) ^ p ^ m = 1 := by
      have := congrArg (fun y : fixedFieldUnits N => ((y : (Qp p)ˣ) : Qp p)) h7
      simpa using this
    obtain ⟨t, ht, ht2⟩ := hζ.eq_pow_of_pow_eq_one h8
    refine ⟨Additive.toMul l, (t : ZMod (p ^ m)), hl.symm, ?_⟩
    rw [ZMod.val_natCast_of_lt ht, ht2]
  choose Y a hY1 hY2 using hy
  have hYi : ∀ {y y' : fixedFieldUnits N}, i (Additive.ofMul y) = i (Additive.ofMul y') → y = y' :=
    fun h => Additive.ofMul.injective (hi h)
  have hadd : ∀ f x x', a f (x + x') = a f x + a f x' := by
    intro f x x'
    have h1 : Y f (x + x') = Y f x * Y f x' := by
      apply hYi
      rw [← hY1, map_add, hY1, hY1, ofMul_mul, map_add]
    have h2 : ζ ^ (a f (x + x')).val = ζ ^ ((a f x).val + (a f x').val) := by
      rw [← hY2, h1, pow_add, ← hY2, ← hY2]
      simp
    simpa using pow_inj_zmod hζ h2
  have hpow : ∀ f x, (((Y f x : fixedFieldUnits N) : (Qp p)ˣ) : Qp p) ^ p ^ m = 1 := by
    intro f x
    rw [hY2, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hequi : ∀ f (g : H) x, a f (τ (π g) x) = PadicInt.toZModPow m (CardFinrankBound.chi g.1) * a f x := by
    intro f g x
    set c := PadicInt.toZModPow (p := p) m (CardFinrankBound.chi g.1) with hcdef
    have hs : g.1 (((Y f x : fixedFieldUnits N) : (Qp p)ˣ) : Qp p) = (((Y f x : fixedFieldUnits N) : (Qp p)ˣ) : Qp p) ^ c.val :=
      cyclotomicCharacter.spec p g.1.toRingEquiv _ (hpow f x)
    have h1 : Y f (τ (π g) x) = (Y f x) ^ c.val := by
      apply hYi
      rw [← hY1, f.2, hY1, hc g (Y f x) ((Y f x) ^ c.val) (by rw [hs]; simp)]
    have h2 : ζ ^ (a f (τ (π g) x)).val = ζ ^ ((a f x).val * c.val) := by
      rw [← hY2, h1, pow_mul, ← hY2]
      simp
    have h3 := pow_inj_zmod hζ h2
    simpa [mul_comm] using h3
  refine ⟨fun f => ⟨AddMonoidHom.mk' (a f) (hadd f), hequi f⟩, ?_⟩
  intro f f' h
  have h1 : ∀ x, a f x = a f' x := fun x =>
    DFunLike.congr_fun (congrArg Subtype.val h) x
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have h2 : Y f x = Y f' x := by
    apply Subtype.ext
    apply Units.ext
    rw [hY2, hY2, h1]
  rw [hY1, hY1, h2]

end
end PhiModuleTheory.X.QuotientRankRootsOfUnity
end
section

open scoped Matrix

namespace PhiModuleTheory.X.BoundedLatticeNorm
open PadicHodge CardFinrankBound
noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem coe_smul_eq (c : ℚ_[p]) (y : E) : ((c • y : E) : Qp p) = algebraMap ℚ_[p] (Qp p) c * y := by
  rw [← Algebra.smul_def]; rfl

theorem norm_qsmul (c : ℚ_[p]) (y : E) : ‖((c • y : E) : Qp p)‖ = ‖c‖ * ‖(y : Qp p)‖ := by
  rw [coe_smul_eq, norm_mul]
  congr 1
  exact PadicAlgCl.norm_extends p c

theorem norm_prime_padic_eq_norm_prime_algClosure : ‖(p : ℚ_[p])‖ = ‖(p : Qp p)‖ := by
  rw [← PadicAlgCl.norm_extends p (p : ℚ_[p])]
  simp

theorem exists_sep {K X Y : Type} [Field K] [AddCommGroup Y] [Module K Y] (n : ℕ) :
    ∀ W : Submodule K (X → Y), FiniteDimensional K W → Module.finrank K W ≤ n →
      ∃ s : Finset X, ∀ w ∈ W, (∀ x ∈ s, w x = 0) → w = 0 := by
  classical
  induction n with
  | zero =>
    intro W _ h
    have : W = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact ⟨∅, fun w hw _ => by simpa [this] using hw⟩
  | succ n ih =>
    intro W _ h
    by_cases hW : W = ⊥
    · exact ⟨∅, fun w hw _ => by simpa [hW] using hw⟩
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hw0
    let W' := W ⊓ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : X => Y) x)
    have hlt : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun e => hx ?_
      have : w ∈ W' := by rw [e]; exact hw
      exact this.2
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨s, hs⟩ := ih W' inferInstance (by omega)
    refine ⟨insert x s, fun v hv h0 => hs v ⟨hv, ?_⟩ fun y hy => h0 y (Finset.mem_insert_of_mem hy)⟩
    exact h0 x (Finset.mem_insert_self _ _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem continuityCondition_add {H : Subgroup (Γ p)} {f₁ f₂ : Γ p → ι → E} (h₁ : TendsToZeroAtOneOn H f₁) (h₂ : TendsToZeroAtOneOn H f₂) :
    TendsToZeroAtOneOn H (f₁ + f₂) := by
  intro ε hε
  obtain ⟨U₁, o₁, u₁⟩ := h₁ ε hε
  obtain ⟨U₂, o₂, u₂⟩ := h₂ ε hε
  refine ⟨U₁ ⊓ U₂, o₁.inter o₂, fun g hg hU i => ?_⟩
  show ‖(((f₁ g i + f₂ g i : E)) : Qp p)‖ ≤ ε
  rw [IntermediateField.coe_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u₁ g hg hU.1 i) (u₂ g hg hU.2 i))

theorem continuityCondition_smul {H : Subgroup (Γ p)} {f : Γ p → ι → E} (c : ℚ_[p]) (h : TendsToZeroAtOneOn H f) : TendsToZeroAtOneOn H (c • f) := by
  intro ε hε
  have h0 : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨U, o, u⟩ := h (ε / (‖c‖ + 1)) (div_pos hε h0)
  refine ⟨U, o, fun g hg hU i => ?_⟩
  show ‖((c • f g i : E) : Qp p)‖ ≤ ε
  rw [norm_qsmul]
  have h1 := u g hg hU i
  rw [le_div_iff₀ h0] at h1
  nlinarith [norm_nonneg ((f g i : E) : Qp p), norm_nonneg c]

def ContinuousCocycleSubmodule₂ (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E) : Submodule ℚ_[p] (Γ p → ι → E) where
  carrier := {f | IsContinuousCocycleOn H ρ f}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => by simp,
    fun ε hε => ⟨⊤, isOpen_univ, fun g _ _ i => by simpa using hε.le⟩⟩
  add_mem' {a b} ha hb := ⟨fun g hg => by simp [ha.1 g hg, hb.1 g hg],
    fun x hx y hy => by
      simp only [Pi.add_apply, ha.2.1 x hx y hy, hb.2.1 x hx y hy, Matrix.mulVec_add]
      abel, continuityCondition_add ha.2.2 hb.2.2⟩
  smul_mem' c f hf := ⟨fun g hg => by simp [hf.1 g hg],
    fun x hx y hy => by
      simp only [Pi.smul_apply, hf.2.1 x hx y hy, Matrix.mulVec_smul, smul_add], continuityCondition_smul c hf.2.2⟩

variable {H : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι E}

theorem bdd (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) {f : Γ p → ι → E} (hf : IsContinuousCocycleOn H ρ f) :
    ∃ B : ℝ, ∀ g i, ‖(f g i : Qp p)‖ ≤ B := by
  obtain ⟨U, hU, hUf⟩ := hf.2.2 1 one_pos
  have ho : IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := hr.op.inter hU
  have : Finite (Γ p ⧸ (H ⊓ U)) := (H ⊓ U).quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (Γ p ⧸ (H ⊓ U))
  refine ⟨1 + ∑ q : Γ p ⧸ (H ⊓ U), ∑ i, ‖(f q.out i : Qp p)‖, fun g i => ?_⟩
  have hsum : ∀ (q : Γ p ⧸ (H ⊓ U)) (i : ι), ‖(f q.out i : Qp p)‖ ≤
      ∑ q : Γ p ⧸ (H ⊓ U), ∑ i, ‖(f q.out i : Qp p)‖ := fun q i =>
    (Finset.single_le_sum (f := fun i => ‖(f q.out i : Qp p)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun q : Γ p ⧸ (H ⊓ U) => ∑ i, ‖(f q.out i : Qp p)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ q))
  have hnn : 0 ≤ ∑ q : Γ p ⧸ (H ⊓ U), ∑ i, ‖(f q.out i : Qp p)‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hg : g ∈ H
  · set q : Γ p ⧸ (H ⊓ U) := QuotientGroup.mk g with hq
    set r := q.out with hrr
    have h1 : r⁻¹ * g ∈ H ⊓ U := QuotientGroup.eq.1 (by rw [hrr, hq, QuotientGroup.out_eq'])
    have h2 : r ∈ H := by
      have := H.mul_mem hg (H.inv_mem h1.1)
      simpa using this
    have h3 : g = r * (r⁻¹ * g) := by group
    have h4 := hf.2.1 r h2 _ h1.1
    rw [← h3] at h4
    have hb : ∀ j, ‖(f (r⁻¹ * g) j : Qp p)‖ ≤ 1 := fun j => hUf _ h1.1 h1.2 j
    have h5 : ρ r *ᵥ f (r⁻¹ * g) = wv E ι (rT ρ r *ᵥ fun j => dn (f (r⁻¹ * g) j)) := by
      rw [wv_rT_mulVec hs h2, wv_dn_of_norm_le_one hb]
    rw [h4, h5]
    show ‖(((f r i + up E ((rT ρ r *ᵥ fun j => dn (f (r⁻¹ * g) j)) i) : E)) : Qp p)‖ ≤ _
    rw [IntermediateField.coe_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · linarith [hsum q i]
    · have := ((rT ρ r *ᵥ fun j => dn (f (r⁻¹ * g) j)) i).2.2
      rw [up_val]
      linarith
  · rw [hf.1 g hg]
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero]
    linarith

variable [FiniteDimensional ℚ_[p] E]

set_option synthInstance.maxHeartbeats 200000 in
theorem lattice (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) {κ : Type} [Fintype κ] (z : κ → Γ p → ι → E)
    (hz : ∀ k, IsContinuousCocycleOn H ρ (z k)) (hl : LinearIndependent ℚ_[p] z) :
    ∃ (J : Type) (_ : Fintype J) (β : J → Γ p → ι → E), Fintype.card κ ≤ Fintype.card J ∧
      (∀ j, IsContinuousCocycleOn H ρ (β j)) ∧ (∀ j g i, ‖(β j g i : Qp p)‖ ≤ 1) ∧
      ∀ (c : J → ℤ_[p]) (m : ℕ), (∀ g i, ‖(((∑ j, c j • β j) g i : E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ m) →
        ∀ j, (p : ℤ_[p]) ^ m ∣ c j := by
  classical
  let W : Submodule ℚ_[p] (Γ p → ι → E) := Submodule.span ℚ_[p] (Set.range z)
  have hWZ : W ≤ ContinuousCocycleSubmodule₂ H ρ := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hz k)
  haveI : FiniteDimensional ℚ_[p] W := FiniteDimensional.span_of_finite _ (Set.finite_range z)
  let Zl : Submodule ℤ_[p] (Γ p → ι → E) :=
    { carrier := {f | f ∈ W ∧ ∀ g i, ‖(f g i : Qp p)‖ ≤ 1}
      zero_mem' := ⟨W.zero_mem, fun g i => by simp⟩
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun g i => by
        show ‖((a g i + b g i : E) : Qp p)‖ ≤ 1
        rw [IntermediateField.coe_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha.2 g i) (hb.2 g i))⟩
      smul_mem' := fun c f hf => ⟨by
        rw [← algebraMap_smul ℚ_[p] c]; exact W.smul_mem _ hf.1, fun g i => by
        have h1 : ((c • f) g i) = (c : ℚ_[p]) • f g i := by
          show c • f g i = _
          rw [← algebraMap_smul ℚ_[p] c]; rfl
        rw [h1, norm_qsmul]
        exact mul_le_one₀ (by simpa using c.2) (norm_nonneg _) (hf.2 g i)⟩ }
  obtain ⟨s, hsep⟩ := exists_sep (Module.finrank ℚ_[p] W) W inferInstance le_rfl
  let Lm : Zl →ₗ[ℤ_[p]] (s → ι → OE E) :=
    { toFun := fun f x i => dn (f.1 x.1 i)
      map_add' := fun a b => by
        funext x i
        apply up_inj
        have h1 := (a + b).2.2 x.1 i
        rw [Pi.add_apply, Pi.add_apply, map_add, up_dn h1, up_dn (a.2.2 x.1 i), up_dn (b.2.2 x.1 i)]
        rfl
      map_smul' := fun c a => by
        funext x i
        apply up_inj
        have h1 := (c • a).2.2 x.1 i
        show up E (dn ((c • a).1 x.1 i)) = up E (c • dn (a.1 x.1 i))
        rw [up_dn h1, up_smul, up_dn (a.2.2 x.1 i)]
        rfl }
  have hLm : Function.Injective Lm := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine Subtype.ext (hsep f.1 f.2.1 fun x hx => ?_)
    funext i
    have h1 := congrFun (congrFun hf ⟨x, hx⟩) i
    have h2 : dn (f.1 x i) = 0 := h1
    rw [← up_dn (f.2.2 x i), h2, map_zero]
    rfl
  haveI : Module.Finite ℤ_[p] Zl := Module.Finite.of_injective Lm hLm
  haveI : Module.IsTorsionFree ℤ_[p] Zl := .of_smul_eq_zero fun a f h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    refine Or.inr (Subtype.ext ?_)
    have h1 : (a : ℚ_[p]) • f.1 = 0 := by
      have h2 : a • f.1 = 0 := congrArg Subtype.val h
      rw [← algebraMap_smul ℚ_[p] a] at h2
      exact h2
    exact (smul_eq_zero.1 h1).resolve_left (by simpa using ha)
  haveI : Module.Free ℤ_[p] Zl := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ_[p] Zl
  have hsc : ∀ k, ∃ c : ℕ, ∀ g i, ‖(p : Qp p) ^ c * (z k g i : Qp p)‖ ≤ 1 := by
    intro k
    obtain ⟨B, hB⟩ := bdd hr hs (hz k)
    obtain ⟨c, hc⟩ := scale (p := p) B
    refine ⟨c, fun g i => ?_⟩
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (hB g i) (pow_nonneg (norm_nonneg _) _)).trans hc
  choose c hc using hsc
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let u : κ → ℚ_[p]ˣ := fun k => (Units.mk0 _ hp0) ^ c k
  have hu : ∀ k, ((u k : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) ^ c k := fun k => by simp [u]
  have hl2 : LinearIndependent ℚ_[p] (u • z) := hl.units_smul u
  let z' : κ → Zl := fun k => ⟨(u • z) k, by
    show (u k) • z k ∈ W
    exact W.smul_of_tower_mem _ (Submodule.subset_span ⟨k, rfl⟩), fun g i => by
    have h1 : (u • z) k g i = (p : ℚ_[p]) ^ c k • z k g i := by
      rw [← hu]; rfl
    have h2 := hc k g i
    rw [h1, coe_smul_eq]
    simpa using h2⟩
  have hl3 : LinearIndependent ℤ_[p] z' := by
    have h1 : LinearIndependent ℤ_[p] (u • z) := hl2.restrict_scalars (by
      intro a b h
      have h2 : (a : ℚ_[p]) = b := by simpa [Algebra.smul_def] using h
      exact Subtype.ext h2)
    exact LinearIndependent.of_comp Zl.subtype h1
  refine ⟨Module.Free.ChooseBasisIndex ℤ_[p] Zl, inferInstance, fun j => (b j).1, ?_,
    fun j => hWZ (b j).2.1, fun j => (b j).2.2, ?_⟩
  · rw [← Module.finrank_eq_card_chooseBasisIndex]
    exact hl3.fintype_card_le_finrank
  intro a m hm j
  let F : Zl := ∑ j, a j • b j
  have hF : (F : Γ p → ι → E) = ∑ j, a j • (b j).1 := by simp [F]
  have hne : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ hp0
  have hin : ((p : ℚ_[p]) ^ m)⁻¹ • F.1 ∈ Zl := ⟨W.smul_mem _ F.2.1, fun g i => by
    have h1 : (((p : ℚ_[p]) ^ m)⁻¹ • F.1) g i = ((p : ℚ_[p]) ^ m)⁻¹ • F.1 g i := rfl
    rw [h1, norm_qsmul, norm_inv, norm_pow, norm_prime_padic_eq_norm_prime_algClosure,
      inv_mul_le_iff₀ (pow_pos algClosure_norm_prime_pos _), mul_one, hF]
    exact hm g i⟩
  let F' : Zl := ⟨_, hin⟩
  have hFF : F = (p : ℤ_[p]) ^ m • F' := by
    apply Subtype.ext
    show F.1 = (p : ℤ_[p]) ^ m • (((p : ℚ_[p]) ^ m)⁻¹ • F.1)
    rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ m), smul_smul]
    have : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ m) = (p : ℚ_[p]) ^ m := by simp
    rw [this, mul_inv_cancel₀ hne, one_smul]
  have h1 : b.repr F j = a j := congrFun (b.repr_sum_self a) j
  have h2 : b.repr F = (p : ℤ_[p]) ^ m • b.repr F' :=
    (congrArg b.repr hFF).trans (LinearEquiv.map_smul _ _ _)
  rw [← h1, h2, Finsupp.smul_apply]
  exact ⟨b.repr F' j, rfl⟩

end
end PhiModuleTheory.X.BoundedLatticeNorm
end
section

open scoped Matrix

namespace PhiModuleTheory.X.OpenKernelQuotientIndex
open PadicHodge CardFinrankBound
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem smul_val {M B : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup B] (m : ℕ)
    (hB : ∀ y : B, p ^ m • y = 0) (φ : M →+ B) (a : ℤ_[p]) (x : M) :
    φ (a • x) = (PadicInt.toZModPow (p := p) m a).val • φ x := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  set c := (PadicInt.toZModPow (p := p) m a).val with hc
  have h1 : a - (c : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hc, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨b, hb⟩ := h1
  have h2 : a = (c : ℤ_[p]) + (p : ℤ_[p]) ^ m * b := by rw [← hb]; ring
  have h3 : a • x = c • x + p ^ m • (b • x) := by
    conv_lhs => rw [h2]
    rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [h3, map_add, map_nsmul, map_nsmul, hB, add_zero]

theorem card_quot {M B J : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup B] [Fintype J]
    (b : Module.Basis J ℤ_[p] M) (m : ℕ) (hB : ∀ y : B, p ^ m • y = 0) (φ : M →+ B)
    (hφ : Function.Surjective φ) : Finite B ∧ Nat.card B ≤ (p ^ m) ^ Fintype.card J := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  let G : (J → ZMod (p ^ m)) → B := fun c => ∑ j, (c j).val • φ (b j)
  have hG : Function.Surjective G := by
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    refine ⟨fun j => PadicInt.toZModPow m (b.repr x j), ?_⟩
    conv_rhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun j _ => (smul_val m hB φ _ _).symm
  refine ⟨Finite.of_surjective G hG, ?_⟩
  calc Nat.card B ≤ Nat.card (J → ZMod (p ^ m)) := Nat.card_le_card_of_surjective G hG
    _ = _ := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := J), Nat.card_eq_fintype_card, ZMod.card]

theorem pow_one_add {R : Type} [Ring R] (m : ℕ) (Y : R) (h : (p : R) ^ m = 0) :
    (1 + (p : R) * Y) ^ p ^ m = 1 := by
  have h1 : ((p : Polynomial ℤ)) ∣ (1 + (p : Polynomial ℤ) * Polynomial.X) - 1 :=
    ⟨Polynomial.X, by ring⟩
  obtain ⟨G, hG⟩ := dvd_sub_pow_of_dvd_sub h1 m
  have h2 := congrArg (Polynomial.aeval Y) hG
  simp only [one_pow, map_sub, map_pow, map_add, map_one, map_mul, map_natCast,
    Polynomial.aeval_X] at h2
  rw [sub_eq_iff_eq_add] at h2
  rw [h2, pow_succ, h, zero_mul, zero_mul, zero_add]

variable {E : PadicCoeffField p}

abbrev IntegersModPrimePow₂ (E : PadicCoeffField p) (m : ℕ) : Type := OE E ⧸ Ideal.span {(p : OE E) ^ m}

abbrev rd (m : ℕ) : OE E →+* IntegersModPrimePow₂ E m := Ideal.Quotient.mk _

theorem reduction_eq_zero_iff_norm_le {m : ℕ} {x : OE E} : rd m x = 0 ↔ ‖(x : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ m := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, p_pow_dvd_integers_iff_norm_le, npQ]

theorem integersModPrimePow_prime_pow_eq_zero (m : ℕ) : (p : IntegersModPrimePow₂ E m) ^ m = 0 := by
  have : rd m ((p : OE E) ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_pow, map_natCast] at this
  exact this

theorem torsion_integersModPrimePow (m : ℕ) (y : IntegersModPrimePow₂ E m) : p ^ m • y = 0 := by
  rw [nsmul_eq_mul, Nat.cast_pow, integersModPrimePow_prime_pow_eq_zero, zero_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def latticeModPrimePowReduction (ι : Type) (m : ℕ) : (ι → OE E) →+ (ι → IntegersModPrimePow₂ E m) where
  toFun x i := rd m (x i)
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp

theorem latticeModPrimePowReduction_surjective (m : ℕ) : Function.Surjective (latticeModPrimePowReduction (E := E) ι m) := fun y =>
  ⟨fun i => (Ideal.Quotient.mk_surjective (y i)).choose,
    funext fun i => (Ideal.Quotient.mk_surjective (y i)).choose_spec⟩

theorem torsion_A (m : ℕ) (y : ι → IntegersModPrimePow₂ E m) : p ^ m • y = 0 :=
  funext fun i => torsion_integersModPrimePow m (y i)

theorem finite_integersModPrimePow [FiniteDimensional ℚ_[p] E] (m : ℕ) : Finite (IntegersModPrimePow₂ E m) := by
  have b := Module.Free.chooseBasis ℤ_[p] (OE E)
  let φ : OE E →+ IntegersModPrimePow₂ E m :=
    { toFun := rd m, map_zero' := map_zero _, map_add' := map_add _ }
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  exact (card_quot (B := IntegersModPrimePow₂ E m) b m (fun y => torsion_integersModPrimePow m y) φ hφ).1

variable {H : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι E}

def t0 (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : H →* Matrix ι ι (IntegersModPrimePow₂ E m) where
  toFun g := (rT ρ g.1).map (rd m)
  map_one' := by
    show (rT ρ 1).map (rd m) = 1
    rw [integralModel_one hs hr.one, Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' a b := by
    show (rT ρ (a.1 * b.1)).map (rd m) = _
    rw [integralModel_mul hs hr.mul a.2 b.2, Matrix.map_mul]

theorem t0_pow (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) (g : H) : (t0 hr hs m g) ^ p ^ m = 1 := by
  obtain ⟨X, hX⟩ := exists_integralModel_eq_one_add_prime_smul hs g.2
  have h1 : t0 hr hs m g = 1 + (p : Matrix ι ι (IntegersModPrimePow₂ E m)) * X.map (rd m) := by
    show (rT ρ g.1).map (rd m) = _
    rw [hX]
    have h2 : (p : OE E) • X = (p : Matrix ι ι (OE E)) * X := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    rw [h2]
    have h3 := map_add (RingHom.mapMatrix (rd (E := E) m) : Matrix ι ι (OE E) →+* Matrix ι ι (IntegersModPrimePow₂ E m)) 1 ((p : Matrix ι ι (OE E)) * X)
    rw [map_mul, map_natCast, map_one] at h3
    exact h3
  rw [h1]
  refine pow_one_add m _ ?_
  have h2 : (p : Matrix ι ι (IntegersModPrimePow₂ E m)) ^ m = algebraMap (IntegersModPrimePow₂ E m) (Matrix ι ι (IntegersModPrimePow₂ E m)) ((p : IntegersModPrimePow₂ E m) ^ m) := by
    simp
  rw [h2, integersModPrimePow_prime_pow_eq_zero, map_zero]

abbrev ReducedImageGroup (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : Subgroup (Matrix ι ι (IntegersModPrimePow₂ E m))ˣ :=
  (t0 hr hs m).toHomUnits.range

def pm (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : H →* ReducedImageGroup hr hs m := (t0 hr hs m).toHomUnits.rangeRestrict

theorem toReducedImageGroup_surjective (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : Function.Surjective (pm hr hs m) :=
  MonoidHom.rangeRestrict_surjective _

theorem toReducedImageGroup_val (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) (g : H) :
    (pm hr hs m g).1.val = t0 hr hs m g := rfl

theorem pgroup (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : IsPGroup p (ReducedImageGroup hr hs m) := by
  intro q
  obtain ⟨g, rfl⟩ := toReducedImageGroup_surjective hr hs m q
  refine ⟨m, ?_⟩
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, toReducedImageGroup_val, t0_pow]
  rfl

def tau (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : Representation ℤ (ReducedImageGroup hr hs m) (ι → IntegersModPrimePow₂ E m) where
  toFun q := (Matrix.mulVecLin q.1.val).restrictScalars ℤ
  map_one' := by
    apply LinearMap.ext
    intro x
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    simp [Matrix.mulVec_mulVec]

theorem reducedAction_toReducedImageGroup (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) (g : H) (x : ι → OE E) :
    tau hr hs m (pm hr hs m g) (latticeModPrimePowReduction ι m x) = latticeModPrimePowReduction ι m (rT ρ g.1 *ᵥ x) := by
  funext i
  exact (RingHom.map_mulVec (rd m) (rT ρ g.1) x i).symm

def ReductionKernelSubgroup (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : Subgroup (Γ p) := (pm hr hs m).ker.map H.subtype

theorem reductionKernel_le (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : ReductionKernelSubgroup hr hs m ≤ H := by
  rintro _ ⟨g, _, rfl⟩
  exact g.2

theorem toReducedImageGroup_eq_one_iff (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) (g : H) :
    pm hr hs m g = 1 ↔ g.1 ∈ ReductionKernelSubgroup hr hs m := by
  constructor
  · intro h
    exact ⟨g, h, rfl⟩
  · rintro ⟨g', h, e⟩
    rw [Subtype.ext (a1 := g') (a2 := g) e] at h
    exact h

theorem isOpen_nm (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) :
    IsOpen (ReductionKernelSubgroup hr hs m : Set (Γ p)) := by
  obtain ⟨U, hU, h⟩ := hr.ct (‖(p : Qp p)‖ ^ m) (pow_pos algClosure_norm_prime_pos m)
  refine Subgroup.isOpen_mono (H₁ := H ⊓ U) (fun g hg => ?_) (hr.op.inter hU)
  refine (toReducedImageGroup_eq_one_iff hr hs m ⟨g, hg.1⟩).1 ?_
  apply Subtype.ext
  apply Units.ext
  show t0 hr hs m ⟨g, hg.1⟩ = 1
  show (rT ρ g).map (rd m) = 1
  ext i j
  have h1 := h g hg.1 hg.2 (i, j)
  have h2 : rd m (rT ρ g i j - (1 : Matrix ι ι (OE E)) i j) = 0 := by
    rw [reduction_eq_zero_iff_norm_le]
    have h3 : up E (rT ρ g i j - (1 : Matrix ι ι (OE E)) i j) = (ρ g - 1) i j := by
      rw [map_sub]
      have h4 : up E (rT ρ g i j) = ρ g i j := up_dn (entry_le hs hg.1 i j)
      have h5 : up E ((1 : Matrix ι ι (OE E)) i j) = (1 : Matrix ι ι E) i j := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      rw [h4, h5, Matrix.sub_apply]
    rw [← up_val, h3]
    exact h1
  rw [map_sub, sub_eq_zero] at h2
  rw [Matrix.map_apply, h2]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

theorem index_reductionKernel [FiniteDimensional ℚ_[p] E] (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) :
    (ReductionKernelSubgroup hr hs m).index = H.index * Nat.card (ReducedImageGroup hr hs m) := by
  have h1 := Subgroup.relIndex_mul_index (reductionKernel_le hr hs m)
  have h2 : (ReductionKernelSubgroup hr hs m).subgroupOf H = (pm hr hs m).ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (toReducedImageGroup_eq_one_iff hr hs m g).symm
  have h3 : (ReductionKernelSubgroup hr hs m).relIndex H = Nat.card (ReducedImageGroup hr hs m) := by
    rw [Subgroup.relIndex, h2, Subgroup.index_ker, MonoidHom.range_eq_top.2 (toReducedImageGroup_surjective hr hs m)]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [← h1, h3, mul_comm]

end
end PhiModuleTheory.X.OpenKernelQuotientIndex
end
section

open scoped Matrix

namespace PhiModuleTheory.X.KillingSubmoduleInduction
open PadicHodge CardFinrankBound BoundedLatticeNorm OpenKernelQuotientIndex
noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι E}

def IntegralValuedFunctions (E : PadicCoeffField p) (ι : Type) : Submodule ℤ_[p] (Γ p → ι → E) where
  carrier := {f | ∀ g i, ‖(f g i : Qp p)‖ ≤ 1}
  zero_mem' g i := by simp
  add_mem' {a b} ha hb g i := by
    show ‖((a g i + b g i : E) : Qp p)‖ ≤ 1
    rw [IntermediateField.coe_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha g i) (hb g i))
  smul_mem' c f hf g i := by
    have h1 : ((c • f) g i) = (c : ℚ_[p]) • f g i := by
      show c • f g i = _
      rw [← algebraMap_smul ℚ_[p] c]; rfl
    rw [h1, norm_qsmul]
    exact mul_le_one₀ (by simpa using c.2) (norm_nonneg _) (hf g i)

def fT (f : Γ p → ι → E) (g : Γ p) : ι → OE E := fun i => dn (f g i)

theorem wv_fT_eq_of_mem_il {f : Γ p → ι → E} (hi : f ∈ IntegralValuedFunctions E ι) (g : Γ p) : wv E ι (fT f g) = f g :=
  wv_dn_of_norm_le_one (hi g)

theorem fT_mul_cocycle (hs : IsCongruentOneModP H ρ) {f : Γ p → ι → E} (hf : IsContinuousCocycleOn H ρ f) (hi : f ∈ IntegralValuedFunctions E ι) {a b : Γ p}
    (ha : a ∈ H) (hb : b ∈ H) : fT f (a * b) = fT f a + rT ρ a *ᵥ fT f b := by
  apply wv_injective
  rw [wv_fT_eq_of_mem_il hi, map_add, wv_rT_mulVec hs ha, wv_fT_eq_of_mem_il hi, wv_fT_eq_of_mem_il hi]
  exact hf.2.1 a ha b hb

abbrev Coc (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : Type :=
  {z : H → (ι → IntegersModPrimePow₂ E m) // (∀ g h, z (g * h) = z g + tau hr hs m (pm hr hs m g) (z h)) ∧
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g : H, g.1 ∈ U → z g = 0}

def reducedCocycle (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) (f : Γ p → ι → E) (hf : IsContinuousCocycleOn H ρ f) (hi : f ∈ IntegralValuedFunctions E ι) :
    Coc hr hs m :=
  ⟨fun g => latticeModPrimePowReduction ι m (fT f g.1), fun g h => by
    show latticeModPrimePowReduction ι m (fT f (g.1 * h.1)) = _
    rw [fT_mul_cocycle hs hf hi g.2 h.2, map_add, reducedAction_toReducedImageGroup], by
    obtain ⟨U, hU, h⟩ := hf.2.2 (‖(p : Qp p)‖ ^ m) (pow_pos algClosure_norm_prime_pos m)
    refine ⟨U, hU, fun g hg => ?_⟩
    funext i
    show rd m (dn (f g.1 i)) = 0
    rw [reduction_eq_zero_iff_norm_le, ← up_val, up_dn (hi g.1 i)]
    exact h g.1 g.2 hg i⟩

def fam {J : Type} [Fintype J] {m : ℕ} (β : J → Γ p → ι → E) (c : J → ZMod (p ^ m)) : Γ p → ι → E :=
  ∑ j, (((c j).val : ℕ) : ℤ_[p]) • β j

theorem fam_Z {J : Type} [Fintype J] {m : ℕ} {β : J → Γ p → ι → E} (hβ : ∀ j, IsContinuousCocycleOn H ρ (β j))
    (c : J → ZMod (p ^ m)) : IsContinuousCocycleOn H ρ (fam β c) :=
  (ContinuousCocycleSubmodule₂ H ρ).sum_mem fun j _ => by
    rw [← algebraMap_smul ℚ_[p]]
    exact (ContinuousCocycleSubmodule₂ H ρ).smul_mem _ (hβ j)

theorem fam_I {J : Type} [Fintype J] {m : ℕ} {β : J → Γ p → ι → E}
    (hi : ∀ j g i, ‖(β j g i : Qp p)‖ ≤ 1) (c : J → ZMod (p ^ m)) : fam β c ∈ IntegralValuedFunctions E ι :=
  (IntegralValuedFunctions E ι).sum_mem fun j _ => (IntegralValuedFunctions E ι).smul_mem _ (hi j)

theorem fam_inj (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) {J : Type} [Fintype J] {m : ℕ} {β : J → Γ p → ι → E}
    (hβ : ∀ j, IsContinuousCocycleOn H ρ (β j)) (hi : ∀ j g i, ‖(β j g i : Qp p)‖ ≤ 1)
    (hsat : ∀ (c : J → ℤ_[p]) (m : ℕ),
      (∀ g i, ‖(((∑ j, c j • β j) g i : E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ m) → ∀ j, (p : ℤ_[p]) ^ m ∣ c j) :
    Function.Injective fun c : J → ZMod (p ^ m) =>
      reducedCocycle hr hs m (fam β c) (fam_Z hβ c) (fam_I hi c) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  intro c c' h
  have hsum : (∑ j, ((((c j).val : ℕ) : ℤ_[p]) - (((c' j).val : ℕ) : ℤ_[p])) • β j) = fam β c - fam β c' := by
    simp only [fam, sub_smul, Finset.sum_sub_distrib]
  have hd := hsat (fun j => (((c j).val : ℕ) : ℤ_[p]) - (((c' j).val : ℕ) : ℤ_[p])) m (by
    intro g i
    rw [hsum]
    have h0 : ((fam β c - fam β c') g i) = fam β c g i - fam β c' g i := rfl
    rw [h0]
    by_cases hg : g ∈ H
    · have h1 : latticeModPrimePowReduction ι m (fT (fam β c) g) = latticeModPrimePowReduction ι m (fT (fam β c') g) :=
        congrFun (congrArg Subtype.val h) ⟨g, hg⟩
      have h2 : rd m (fT (fam β c) g i - fT (fam β c') g i) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrFun h1 i
      rw [reduction_eq_zero_iff_norm_le] at h2
      have h3 : ((fT (fam β c) g i - fT (fam β c') g i : OE E) : Qp p) =
          ((fam β c g i - fam β c' g i : E) : Qp p) := by
        rw [← up_val, map_sub, fT, fT, up_dn (fam_I hi c g i), up_dn (fam_I hi c' g i)]
      rwa [← h3]
    · rw [(fam_Z hβ c).1 g hg, (fam_Z hβ c').1 g hg]
      simpa using pow_nonneg (norm_nonneg (p : Qp p)) m)
  funext j
  have h1 := hd j
  have h2 : (((c j).val : ℕ) : ℤ_[p]) - (((c' j).val : ℕ) : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact_mod_cast h1
  rw [RingHom.mem_ker, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, sub_eq_zero] at h2
  exact h2

abbrev Phi (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) : Type :=
  {φ : (ι → IntegersModPrimePow₂ E m) →+ ZMod (p ^ m) // ∀ (g : H) x,
    φ (tau hr hs m (pm hr hs m g) x) = PadicInt.toZModPow m (CardFinrankBound.chi g.1) * φ x}

theorem kill_span {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {m : ℕ} (ψ : M →+ ZMod (p ^ m))
    (s : Set M) (h : ∀ y ∈ s, ψ y = 0) : ∀ x ∈ Submodule.span ℤ_[p] s, ψ x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact map_zero ψ
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul a b _ hb => rw [AdditiveMapsKillingSubmodule.map_smul_zmod, hb, mul_zero]

theorem kill_of (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) (m : ℕ) (φ : Phi hr hs m) :
    ∀ x ∈ (TwistedAugmentationSpan H ρ : Set (ι → OE E)), (φ.1.comp (latticeModPrimePowReduction ι m)) x = 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (ι → OE E) →+ ZMod (p ^ m), ψ = φ.1.comp (latticeModPrimePowReduction ι m) := ⟨_, rfl⟩
  have hval : ∀ x, ψ x = φ.1 (latticeModPrimePowReduction ι m x) := fun x => by rw [hψ]; rfl
  rw [← hψ]
  refine kill_span ψ _ ?_
  rintro _ ⟨g, hg, x, rfl⟩
  have h1 := φ.2 ⟨g, hg⟩ (latticeModPrimePowReduction ι m x)
  rw [reducedAction_toReducedImageGroup, ← hval, ← hval] at h1
  rw [map_sub, AdditiveMapsKillingSubmodule.map_smul_zmod, h1, sub_self]

theorem step [FiniteDimensional ℚ_[p] E] (h1 : CountingLemmaIntegralGroupRing p) (h2 : Unt p) (h3 : TateModuleOfLocalWeilGroup p)
    (hr : IsContinuousRepOn H ρ) (hs : IsCongruentOneModP H ρ) {J J' : Type} [Fintype J] [Fintype J']
    (b : Module.Basis J' ℤ_[p] (ι → OE E)) {β : J → Γ p → ι → E}
    (hβ : ∀ j, IsContinuousCocycleOn H ρ (β j)) (hi : ∀ j g i, ‖(β j g i : Qp p)‖ ≤ 1)
    (hsat : ∀ (c : J → ℤ_[p]) (m : ℕ),
      (∀ g i, ‖(((∑ j, c j • β j) g i : E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ m) → ∀ j, (p : ℤ_[p]) ^ m ∣ c j)
    (m : ℕ) (hK : Finite (AdditiveMapsKillingSubmodule.Kill (p := p) (TwistedAugmentationSpan H ρ : Set (ι → OE E)) m)) :
    (p ^ m) ^ Fintype.card J ≤ ((p ^ m) ^ Fintype.card J') ^ (H.index + 1) *
      Nat.card (AdditiveMapsKillingSubmodule.Kill (p := p) (TwistedAugmentationSpan H ρ : Set (ι → OE E)) m) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hne : NeZero (p ^ m) := ⟨(pow_pos hp m).ne'⟩
  have hOb := finite_integersModPrimePow (E := E) m
  have hcA := card_quot (B := ι → IntegersModPrimePow₂ E m) b m (torsion_A (E := E) (ι := ι) m) (latticeModPrimePowReduction ι m) (latticeModPrimePowReduction_surjective m)
  have hA : Finite (ι → IntegersModPrimePow₂ E m) := hcA.1
  have hQf : Finite (ReducedImageGroup hr hs m) := by
    have : Finite (Matrix ι ι (IntegersModPrimePow₂ E m)) := inferInstanceAs (Finite (ι → ι → IntegersModPrimePow₂ E m))
    exact Finite.of_injective (fun q : ReducedImageGroup hr hs m => q.1.val)
      fun a b h => Subtype.ext (Units.ext h)
  letI : Fintype (ReducedImageGroup hr hs m) := Fintype.ofFinite _
  obtain ⟨S, _, ρS, i, hNB, hinj, hcomp, ⟨e⟩, hF⟩ := h3 H (ReductionKernelSubgroup hr hs m) (ReducedImageGroup hr hs m) (pm hr hs m)
    hr.op (isOpen_nm hr hs m) (reductionKernel_le hr hs m) (toReducedImageGroup_surjective hr hs m) (toReducedImageGroup_eq_one_iff hr hs m) (pgroup hr hs m)
  obtain ⟨F, hFi⟩ := hF (ι → IntegersModPrimePow₂ E m) (tau hr hs m)
  obtain ⟨U₀, ⟨eU⟩, hfin, hrk⟩ := h2 (ReductionKernelSubgroup hr hs m) (isOpen_nm hr hs m)
  obtain ⟨hU1, hU2⟩ := QuotientRankRootsOfUnity.quot_rank i hinj U₀ e hfin hrk
  have hq : 0 < Fintype.card (ReducedImageGroup hr hs m) := Fintype.card_pos
  have hd : (ReductionKernelSubgroup hr hs m).index + Module.finrank ℤ (S ⧸ U₀.map i) =
      (H.index + 1) * Fintype.card (ReducedImageGroup hr hs m) := by
    rw [hU2, index_reductionKernel, Nat.card_eq_fintype_card, Nat.sub_add_cancel hq, add_mul, one_mul]
  obtain ⟨fa, fb, hle⟩ := h1 (ReducedImageGroup hr hs m) S (ι → IntegersModPrimePow₂ E m) ρS (tau hr hs m) (H.index + 1)
    (ReductionKernelSubgroup hr hs m).index m (U₀.map i) (pgroup hr hs m) hNB
    ⟨(AddSubgroup.equivMapOfInjective U₀ i hinj).symm.trans eU⟩ hU1 hd (torsion_A m)
  obtain ⟨G, hG⟩ := QuotientRankRootsOfUnity.exists_injective_hom_to_cyclotomic_maps (pm hr hs m) ρS i hinj hcomp e (tau hr hs m) m (torsion_A m)
  have c1 : (p ^ m) ^ Fintype.card J ≤ Nat.card (EquivariantLinearMap ρS (tau hr hs m)) := by
    have h4 := Nat.card_le_card_of_injective _ (hFi.comp (fam_inj hr hs (m := m) hβ hi hsat))
    rwa [Nat.card_fun, Nat.card_eq_fintype_card (α := J), Nat.card_eq_fintype_card (α := ZMod (p ^ m)),
      ZMod.card] at h4
  let P : Phi hr hs m → AdditiveMapsKillingSubmodule.Kill (p := p) (TwistedAugmentationSpan H ρ : Set (ι → OE E)) m :=
    fun φ => ⟨φ.1.comp (latticeModPrimePowReduction ι m), kill_of hr hs m φ⟩
  have hP : Function.Injective P := by
    intro φ ψ h
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := latticeModPrimePowReduction_surjective (E := E) (ι := ι) m y
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  have c2 : Nat.card (EquivariantLinearMap (tau hr hs m) ρS) ≤
      Nat.card (AdditiveMapsKillingSubmodule.Kill (p := p) (TwistedAugmentationSpan H ρ : Set (ι → OE E)) m) :=
    Nat.card_le_card_of_injective _ (hP.comp hG)
  calc _ ≤ _ := c1
    _ ≤ _ := hle
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hcA.2 _) c2

end
end PhiModuleTheory.X.KillingSubmoduleInduction

namespace PhiModuleTheory.X
open PadicHodge CardFinrankBound

theorem cocycle_finrank_bound_of_count_units_tate (p : ℕ) [Fact p.Prime] (h1 : CountingLemmaIntegralGroupRing p) (h2 : Unt p) (h3 : TateModuleOfLocalWeilGroup p) : EulerCharacteristicInequality p := by
  intro E _ ι _ _ H ρ hr hs κ _ z hz hl
  obtain ⟨J, _, β, hc, hβ, hi, hsat⟩ := BoundedLatticeNorm.lattice hr hs z hz hl
  let b := Module.Free.chooseBasis ℤ_[p] (ι → OE E)
  obtain ⟨n, C, v, hv, -, hK⟩ := AdditiveMapsKillingSubmodule.count_kill b (TwistedAugmentationSpan H ρ)
  have r1 := card_le_finrank b
  have r2 := rank_bound hs v hv
  have key : ∀ m, (p ^ m) ^ Fintype.card J ≤ ((p ^ m) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] (ι → OE E))) ^ (H.index + 1) *
      (C * (p ^ m) ^ (Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] (ι → OE E)) - n)) := fun m =>
    (KillingSubmoduleInduction.step h1 h2 h3 hr hs b hβ hi hsat m (hK m).1).trans (Nat.mul_le_mul_left _ (hK m).2)
  generalize Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] (ι → OE E)) = D at r1 key
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hle : Fintype.card J ≤ D * (H.index + 1) + (D - n) := by
    by_contra hlt
    push_neg at hlt
    have h4 := key C
    have h5 : (p ^ C) ^ (D * (H.index + 1) + (D - n) + 1) ≤ (p ^ C) ^ Fintype.card J :=
      Nat.pow_le_pow_right (pow_pos (by omega) _) hlt
    have h6 := h5.trans h4
    have h7 : 0 < (p ^ C) ^ (D * (H.index + 1) + (D - n)) := pow_pos (pow_pos (by omega) _) _
    have h8 : (p ^ C) ^ (D * (H.index + 1) + (D - n)) * p ^ C ≤ (p ^ C) ^ (D * (H.index + 1) + (D - n)) * C := by
      calc _ = (p ^ C) ^ (D * (H.index + 1) + (D - n) + 1) := by rw [pow_succ]
        _ ≤ _ := h6
        _ = _ := by rw [pow_add, ← pow_mul]; ring
    have h9 := Nat.le_of_mul_le_mul_left h8 h7
    exact absurd h9 (not_le.2 (Nat.lt_pow_self hp1))
  have h5 : D - n ≤ Module.finrank ℚ_[p] E * Module.finrank E (dInv H ρ) := by omega
  have h6 : D * (H.index + 1) ≤ Fintype.card ι * Module.finrank ℚ_[p] E * (H.index + 1) :=
    Nat.mul_le_mul_right _ r1
  calc Fintype.card κ ≤ Fintype.card J := hc
    _ ≤ _ := hle
    _ ≤ Fintype.card ι * Module.finrank ℚ_[p] E * (H.index + 1) +
        Module.finrank ℚ_[p] E * Module.finrank E (dInv H ρ) := by omega
    _ = _ := by ring

end PhiModuleTheory.X
end
