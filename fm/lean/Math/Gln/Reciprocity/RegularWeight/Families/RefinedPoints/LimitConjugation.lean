import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationStable
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
section

open scoped Matrix
open PadicHodge Filter

noncomputable section
namespace ChangeOfWeight
namespace ConjugateRefinedLimit
variable {p : ℕ} [Fact p.Prime]

theorem exists_norm_mul_mul_entry_le {ι : Type} [Fintype ι] (A B : Matrix ι ι (Qp p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ Y : Matrix ι ι (Qp p), (∀ a b, ‖Y a b‖ ≤ d) → ∀ a b, ‖(A * Y * B) a b‖ ≤ ε := by
  set K : ℝ := ∑ a, ∑ b, ∑ i, ∑ j, ‖A a i‖ * ‖B j b‖ + 1 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ ∑ a, ∑ b, ∑ i, ∑ j, ‖A a i‖ * ‖B j b‖ := by positivity
    linarith
  refine ⟨ε / K, div_pos hε hK0, fun Y hY a b => ?_⟩
  have e1 : (A * Y * B) a b = ∑ j, ∑ i, A a i * Y i j * B j b := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [e1]
  have hab : ∑ i, ∑ j, ‖A a i‖ * ‖B j b‖ ≤ K - 1 := by
    rw [hK]
    have h1 : ∑ i, ∑ j, ‖A a i‖ * ‖B j b‖ ≤ ∑ b', ∑ i, ∑ j, ‖A a i‖ * ‖B j b'‖ :=
      Finset.single_le_sum (f := fun b' => ∑ i, ∑ j, ‖A a i‖ * ‖B j b'‖) (fun _ _ => by positivity)
        (Finset.mem_univ b)
    have h2 : ∑ b', ∑ i, ∑ j, ‖A a i‖ * ‖B j b'‖ ≤ ∑ a', ∑ b', ∑ i, ∑ j, ‖A a' i‖ * ‖B j b'‖ :=
      Finset.single_le_sum (f := fun a' => ∑ b', ∑ i, ∑ j, ‖A a' i‖ * ‖B j b'‖) (fun _ _ => by positivity)
        (Finset.mem_univ a)
    linarith
  calc ‖∑ j, ∑ i, A a i * Y i j * B j b‖ ≤ ∑ j, ∑ i, ‖A a i‖ * ‖B j b‖ * (ε / K) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => ?_))
        rw [norm_mul, norm_mul]
        have := hY i j
        have h0 : 0 ≤ ‖A a i‖ := norm_nonneg _
        have h0' : 0 ≤ ‖B j b‖ := norm_nonneg _
        nlinarith [mul_nonneg h0 h0']
    _ = (∑ i, ∑ j, ‖A a i‖ * ‖B j b‖) * (ε / K) := by
        rw [Finset.sum_comm, Finset.sum_mul]; simp only [Finset.sum_mul]
    _ ≤ K * (ε / K) := by
        apply mul_le_mul_of_nonneg_right _ (div_pos hε hK0).le; linarith
    _ = ε := by field_simp
theorem limPts_conj₂ {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} {m M N : ℕ}
    {ρ ρ₂ : Γ p → Matrix (Fin N) (Fin N) (Qp p)} {w s : Γ p → Fin N → ℤ} {A : ℕ → Qp p} (X : GL (Fin N) (Qp p))
    (hc : ∀ g ∈ H, ρ₂ g = X.val * ρ g * (X⁻¹).val) (hi : ∀ g ∈ H, ∀ a b, ‖ρ₂ g a b‖ ≤ 1)
    (h : Classicality.LimPts H f T π m M ρ w s A) : Classicality.LimPts H f T π m M ρ₂ w s A := by
  obtain ⟨r, k, α, hk, hR, hcv, hA⟩ := h
  have diff : ∀ n g, g ∈ H → (X * r n g * X⁻¹).val - ρ₂ g = X.val * ((r n g).val - ρ g) * (X⁻¹).val := by
    intro n g hg
    rw [hc g hg, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul]
  obtain ⟨d, hd, hdY⟩ := exists_norm_mul_mul_entry_le X.val (X⁻¹).val (ε := 1) one_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hcv d hd)
  refine ⟨fun n g => X * r (n + N₀) g * X⁻¹, fun n => k (n + N₀), fun n => α (n + N₀),
    hk.comp (tendsto_add_atTop_nat N₀), fun n => ?_, fun ε hε => ?_,
    fun i hi' => (hA i hi').comp (tendsto_add_atTop_nat N₀)⟩
  · refine Classicality.refinedPointConjStable_holds p H f N _ _ (r (n + N₀)) X (hR _) fun g hg a b => ?_
    have h1 := hdY ((r (n + N₀) g).val - ρ g) (fun a b => by rw [Matrix.sub_apply]; exact hN₀ (n + N₀) (by omega) g hg a b) a b
    rw [← diff _ g hg, Matrix.sub_apply] at h1
    have h2 := IsUltrametricDist.norm_add_le_max ((X * r (n + N₀) g * X⁻¹).val a b - ρ₂ g a b) (ρ₂ g a b)
    rw [sub_add_cancel] at h2
    exact h2.trans (max_le h1 (hi g hg a b))
  · obtain ⟨d', hd', hdY'⟩ := exists_norm_mul_mul_entry_le X.val (X⁻¹).val hε
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually (hcv d' hd')] with n hn g hg a b
    have h1 := hdY' ((r (n + N₀) g).val - ρ g) (fun a b => by rw [Matrix.sub_apply]; exact hn g hg a b) a b
    rwa [← diff _ g hg, Matrix.sub_apply] at h1
end ConjugateRefinedLimit
end ChangeOfWeight
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace ConjugateRefinedLimit
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_lt_one₃ : ‖(p : Qp p)‖ < 1 := by
  rw [show ((p : ℕ) : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) by simp, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem norm_prime_pos : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem matrix_map_integers_val_inj {ι : Type} {E : PadicCoeffField p} {A B : Matrix ι ι (OE E)} (h : A.map (OE E).val = B.map (OE E).val) : A = B := by
  ext i j; exact congrFun (congrFun h i) j

theorem map_val_one {ι : Type} [DecidableEq ι] {E : PadicCoeffField p} : (1 : Matrix ι ι (OE E)).map (OE E).val = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem coe_sub_one_apply {ι : Type} [DecidableEq ι] {E : PadicCoeffField p} (A : Matrix ι ι (OE E)) (i j : ι) :
    (((A - 1) i j : OE E) : Qp p) = (A.map (OE E).val - 1) i j := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem rep_congr_on_subgroup {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
    {V V' : Γ p → Matrix ι ι A} (h : PeriodModule.Rp H V) (he : ∀ g ∈ H, V' g = V g) : PeriodModule.Rp H V' where
  op := h.op
  one := by rw [he 1 H.one_mem]; exact h.one
  mul := fun a ha b hb => by rw [he _ (H.mul_mem ha hb), he a ha, he b hb]; exact h.mul a ha b hb
  cts := fun k => (h.cts k).imp fun U hU => ⟨hU.1, fun g hg gH i j => by rw [he g gH]; exact hU.2 g hg gH i j⟩

theorem rp_of_conj {ι : Type} [Fintype ι] [DecidableEq ι] {E₁ E₂ : PadicCoeffField p} {H : Subgroup (Γ p)}
    {V₁ : Γ p → Matrix ι ι (OE E₁)} {V₂ : Γ p → Matrix ι ι (OE E₂)} (X : GL ι (Qp p))
    (hc : ∀ g ∈ H, (V₂ g).map (OE E₂).val = X.val * (V₁ g).map (OE E₁).val * (X⁻¹).val) (h : PeriodModule.Rp H V₁) :
    PeriodModule.Rp H V₂ where
  op := h.op
  one := by
    apply matrix_map_integers_val_inj
    rw [hc 1 H.one_mem, h.one, map_val_one, map_val_one, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  mul := fun a ha b hb => by
    apply matrix_map_integers_val_inj
    rw [Matrix.map_mul, hc _ (H.mul_mem ha hb), hc a ha, hc b hb, h.mul a ha b hb, Matrix.map_mul]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  cts := fun k => by
    obtain ⟨d, hd, hdY⟩ := exists_norm_mul_mul_entry_le X.val (X⁻¹).val (pow_pos (norm_prime_pos (p := p)) k)
    obtain ⟨k', hk'⟩ := exists_pow_lt_of_lt_one hd (norm_prime_lt_one₃ (p := p))
    obtain ⟨U, hU, hUc⟩ := h.cts k'
    refine ⟨U, hU, fun g hg gH i j => ?_⟩
    rw [PadicHodge.p_pow_dvd_integers_iff_norm_le, ← PadicHodge.npQ, coe_sub_one_apply]
    have e : (V₂ g).map (OE E₂).val - 1 = X.val * ((V₁ g).map (OE E₁).val - 1) * (X⁻¹).val := by
      rw [hc g gH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [e]
    refine hdY _ (fun a b => ?_) i j
    have := (PadicHodge.p_pow_dvd_integers_iff_norm_le E₁ k' _).1 (hUc g hg gH a b)
    rw [← PadicHodge.npQ, coe_sub_one_apply] at this
    exact this.trans hk'.le

theorem isUnit_det_of_rp {A : Type} [CommRing A] {m : ℕ} {H : Subgroup (Γ p)} {V : Γ p → Matrix (Fin m) (Fin m) A}
    (h : PeriodModule.Rp H V) {g : Γ p} (hg : g ∈ H) : IsUnit (V g).det :=
  Matrix.isUnit_det_of_right_inverse (B := V g⁻¹) (by rw [← h.mul g hg _ (H.inv_mem hg), mul_inv_cancel, h.one])

open scoped Classical in
def toGLFamily {A : Type} [CommRing A] {m : ℕ} (V : Γ p → Matrix (Fin m) (Fin m) A) (g : Γ p) : GL (Fin m) A :=
  if h : IsUnit (V g).det then Matrix.GeneralLinearGroup.mk'' (V g) h else 1

theorem toGLFamily_val {A : Type} [CommRing A] {m : ℕ} {H : Subgroup (Γ p)} {V : Γ p → Matrix (Fin m) (Fin m) A}
    (h : PeriodModule.Rp H V) {g : Γ p} (hg : g ∈ H) : (toGLFamily V g).val = V g := by
  rw [toGLFamily, dif_pos (isUnit_det_of_rp h hg)]; rfl

theorem dbs_of_eq_on_open_subgroup {N : ℕ} {ρ ρ' : LRep p N} {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p)))
    (he : ∀ g ∈ U, ρ' g = ρ g) {δ : Γ p} {w : Fin N → ℤ} (h : PhiModuleTheory.T.DBs ρ δ w) : PhiModuleTheory.T.DBs ρ' δ w := by
  obtain ⟨U', M, hU', hM⟩ := h
  exact ⟨U' ⊓ U, M, hU'.inter hU, fun g hg => by rw [he g hg.2]; exact hM g hg.1⟩

theorem dbs_conj_of_isOpen {N : ℕ} {ρ ρ' : LRep p N} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (X : GL (Fin N) (Qp p))
    (hc : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) {δ : Γ p} {w : Fin N → ℤ} (h : PhiModuleTheory.T.DBs ρ δ w) : PhiModuleTheory.T.DBs ρ' δ w :=
  dbs_of_eq_on_open_subgroup hH hc (NonPolarizableAndCovers.RefinedPointConjugation.deRhamBasis_conj X h)

end ConjugateRefinedLimit
end ChangeOfWeight
end
end
section

open scoped Matrix
open PadicHodge Filter

noncomputable section
namespace ChangeOfWeight
namespace UnitLiftTwistLimit
variable {p : ℕ} [Fact p.Prime]

def charExtendCoeff {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) (η : Γ p → (OE E₁)ˣ) (g : Γ p) : (OE E₂)ˣ :=
  Units.map (inc hle).toMonoidHom (η g)

theorem charExtendCoeff_coe {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) (η : Γ p → (OE E₁)ˣ) (g : Γ p) :
    (((charExtendCoeff hle η g : (OE E₂)ˣ) : OE E₂) : Qp p) = (((η g : (OE E₁)ˣ) : OE E₁) : Qp p) := rfl

theorem chL_charExtendCoeff {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) (η : Γ p → (OE E₁)ˣ) : PeriodModule.chL (charExtendCoeff hle η) = PeriodModule.chL η := rfl

theorem crysC_charExtendCoeff {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E₁)ˣ} {A : Qp p}
    {e : Γ p → ℤ} (h : Classicality.IsCrystallineCharacter H f η A e) : Classicality.IsCrystallineCharacter H f (charExtendCoeff hle η) A e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨ConjugateRefinedLimit.rp_of_conj 1 (fun g _ => ?_) h1, h2, h3, h4⟩
  rw [Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  ext a b
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> rfl

def dG {E : PadicCoeffField p} {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (g : Γ p) : GL (Fin m) (OE E) where
  val := Matrix.diagonal fun l => ((χ l g : (OE E)ˣ) : OE E)
  inv := Matrix.diagonal fun l => (((χ l g)⁻¹ : (OE E)ˣ) : OE E)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

theorem dG_map_eq_diagonal {E : PadicCoeffField p} {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (g : Γ p) :
    (dG χ g).val.map (OE E).val = Matrix.diagonal fun l => (((χ l g : (OE E)ˣ) : OE E) : Qp p) := by
  ext a b
  simp only [dG, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> rfl

theorem prod_ind {m : ℕ} {α : Fin m → Qp p} (h0 : ∀ l, α l ≠ 0) (s t : Finset (Fin m)) :
    ∏ l, α l ^ ((if l ∈ s then (1 : ℤ) else 0) - (if l ∈ t then 1 else 0)) = (∏ l ∈ s, α l) / ∏ l ∈ t, α l := by
  have key : ∀ u : Finset (Fin m), ∏ l, α l ^ (if l ∈ u then (1 : ℤ) else 0) = ∏ l ∈ u, α l := by
    intro u
    rw [Finset.prod_congr rfl (g := fun l => if l ∈ u then α l else 1) (fun l _ => by split_ifs <;> simp),
      Finset.prod_ite_mem, Finset.univ_inter]
  rw [← key s, ← key t, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun l _ => zpow_sub₀ (h0 l) _ _

theorem prod_inj {m : ℕ} {α : Fin m → Qp p} {q : Qp p} (h0 : ∀ l, α l ≠ 0)
    (hI : ∀ (c : Fin m → ℤ) (e : ℤ), ∏ l, α l ^ c l = q ^ e → c = 0) (s t : Finset (Fin m))
    (h : ∏ l ∈ s, α l = ∏ l ∈ t, α l) : s = t := by
  have ht : ∏ l ∈ t, α l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => h0 l
  have hc := hI _ 0 (by rw [prod_ind h0 s t, h, div_self ht, zpow_zero])
  ext l
  have := congrFun hc l
  simp only [Pi.zero_apply] at this
  by_cases hs : l ∈ s <;> by_cases ht' : l ∈ t <;> simp_all

theorem ne_q_mul {m : ℕ} {α : Fin m → Qp p} {q : Qp p} (hq : q ≠ 1) (h0 : ∀ l, α l ≠ 0)
    (hI : ∀ (c : Fin m → ℤ) (e : ℤ), ∏ l, α l ^ c l = q ^ e → c = 0) (a b : Fin m) : α a ≠ q * α b := by
  intro h
  by_cases hab : a = b
  · subst hab
    exact hq (mul_right_cancel₀ (h0 a) (by rw [one_mul]; exact h.symm))
  · have hc := hI _ 1 (by rw [prod_ind h0 {a} {b}, Finset.prod_singleton, Finset.prod_singleton, h,
      mul_div_assoc, div_self (h0 b), mul_one, zpow_one])
    have := congrFun hc a
    simp [hab] at this

theorem q_ne_one {f : ℕ} (hf : 0 < f) : (p : Qp p) ^ f ≠ 1 := by
  intro h
  have h1 := congrArg norm h
  rw [norm_pow, norm_one] at h1
  exact absurd h1 (pow_lt_one₀ (norm_nonneg _) ConjugateRefinedLimit.norm_prime_lt_one₃ hf.ne').ne

theorem card_lt {m i : ℕ} (hi : i ≤ m) : (Finset.univ.filter fun l : Fin m => l.val < i).card = i := by
  have : (Finset.univ.filter fun l : Fin m => l.val < i) = (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨l.val, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem prod_twist {m : ℕ} (c : Qp p) (α : Fin m → Qp p) {i : ℕ} (hi : i ≤ m) :
    (∏ l : Fin m, if l.val < i then c * α l else 1) = c ^ i * ∏ l : Fin m, if l.val < i then α l else 1 := by
  rw [← Finset.prod_filter, ← Finset.prod_filter, Finset.prod_mul_distrib, Finset.prod_const, card_lt hi]

theorem limPts_A {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} {m M N : ℕ}
    {ρ : Γ p → Matrix (Fin N) (Fin N) (Qp p)} {w s : Γ p → Fin N → ℤ} {A B : ℕ → Qp p}
    (h : Classicality.LimPts H f T π m M ρ w s A) (hA : ∀ i, 1 ≤ i → i ≤ m → A i = B i) (hB : B 0 = 1) :
    Classicality.LimPts H f T π m M ρ w s B := by
  obtain ⟨r, k, α, h1, h2, h3, h4⟩ := h
  refine ⟨r, k, α, h1, h2, h3, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [hB]; simp [PeriodModule.partialWeightSum]
  · rw [← hA i hpos hi]; exact h4 i hi

end UnitLiftTwistLimit
end ChangeOfWeight
end
end
