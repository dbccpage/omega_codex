import Gln.Reciprocity.FontaineMazur.Zeros.PowersOfCurve.LeadingTerms
import Gln.Reciprocity.FontaineMazur.Zeros.PowersOfCurve.Slabs

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [Countable ι]
  [DecidableEq ι] {E : ι → ι → Pt K → ℝ} {β A B e : ℝ} {s : Finset ι} {j : ι} {P P' D D' : ι → Pt K → ℝ} {Ψ : Pt K → ℝ}
  {U Z S : G.Sub} {Y : Pt K → G.Sub} (C : Curves G Q ι)

omit [DecidableEq ι] in
private theorem jets_inf_le {T' T Y : G.Sub} (h₁ : S ≤ T') (h₂ : T' ≤ T) (hT : G.IsSupportedOnFactors {j} T') (hY : G.IsSupportedOnFactors {j}ᶜ Y)
    (hZ : G.IsSupportedOnFactors {j}ᶜ Z) (le : U ⊓ T ≤ T' ⊔ Y) : (U ⊔ S) ⊓ (Z ⊔ S) ⊓ T ≤ T' ⊔ Y ⊓ Z := by
  rw [(hT.distributes hY hZ).sup_inf, inf_right_comm, sup_comm U, sup_comm Z, sup_inf_assoc_of_le _ (h₁.trans h₂)]
  exact inf_le_inf (sup_le (le_sup_of_le_left h₁) le) (sup_le_sup_right h₁ _)

private theorem relVal_inf_same_le (Y' Y Z : G.Sub) : relVal (Y' ⊓ Z) (Y ⊓ Z) ≤ relVal Y' Y := by
  rw [relVal_inf_eq_of_le inf_le_right]
  exact relVal_mono inf_le_left le_rfl

private theorem le_of_forall_mul {a b c : ℝ} (h : ∀ ε > 0, a ≤ b + c * ε) : a ≤ b :=
  le_of_forall_pos_le_add fun _ pos => let ⟨ε, hε, lt⟩ := exists_pos_mul_lt pos c; by linarith [h ε hε]

theorem Curves.relVal_jets_le {P : Pt K → ℝ} {r : ℝ} (hP : IsTestDivisor P) (hΨ : IsTestDivisor Ψ)
    (hS : S = C.old j (P + Ψ)) (le : U ≤ C.old j P) (hZ : G.IsSupportedOnFactors {j}ᶜ Z) (leads : ∀ x, (C.baseCurveFlag j P).Leads x U (Y x))
    (fibre : ∀ x, val (Y x ⊓ Z) ≤ r) : relVal ((U ⊔ S) ⊓ (Z ⊔ S)) S ≤ deg Ψ * r := by
  refine le_of_forall_mul (c := deg Ψ) fun ε pos => ?_
  set R := (U ⊔ S) ⊓ (Z ⊔ S)
  rw [← mul_add, hS]
  refine slabs_induction (p := fun L => relVal R (C.old j (P + L)) ≤ deg L * (r + ε)) Q hΨ one_pos ?_ fun x => ?_
  · rw [add_zero, deg_zero, zero_mul, relVal_nonpos_iff]
    exact inf_le_of_left_le (sup_le le (hS ▸ C.divisor_subspace_anti j hP (hP.add hΨ) (le_add_of_nonneg_right hΨ.nonneg)))
  obtain ⟨Y', -, hY, near, η, hη, lead⟩ := leads x ε pos
  filter_upwards [thinFunctionsFilter_thin hη] with ψ thin L hL hψ below _ _ _ ih
  have test := hP.add (hL.add hψ)
  have nested := C.divisor_subspace_anti j (hP.add hL) test (add_le_add le_rfl (le_add_of_nonneg_right hψ.nonneg))
  have key := (G.split {j}).relVal_le_of_le_sup (S := C.old j (P + L)) (S' := C.old j (P + (L + ψ))) (T := Y' ⊓ Z)
    (V := R ⊓ C.old j (P + L))
  rw [(C.onSingleton _ _).left, (C.onSingleton _ _).left, (hY.inf hZ).right] at key
  replace key := key inf_le_right (jets_inf_le (hS ▸ C.divisor_subspace_anti j test (hP.add hΨ) (add_le_add le_rfl below)) nested
    (C.onSingleton _ _) hY hZ (lead L ψ hL hψ trivial thin))
  have slab : relVal (C.old j (P + L)) (C.old j (P + (L + ψ))) ≤ deg ψ := by
    rw [relVal_of_ge nested, C.val_eq_max_one_sub_deg j test, C.val_eq_max_one_sub_deg j (hP.add hL), ← add_assoc, (hP.add hL).deg_add hψ]
    have := deg_nonneg hψ.nonneg
    grind
  have dim : val (Y' ⊓ Z) ≤ r + ε := by
    linarith [fibre x, relVal_inf_same_le Y' (Y x) Z, val_sub_val (Y' ⊓ Z) (Y x ⊓ Z), relVal_nonneg (Y x ⊓ Z) (Y' ⊓ Z)]
  have := relVal_triangle R (R ⊓ C.old j (P + L)) (C.old j (P + (L + ψ)))
  rw [inf_comm R, relVal_inf_eq_of_le le_rfl, inf_comm _ R] at this
  rw [hL.deg_add hψ]
  linarith [mul_le_mul slab dim (CompleteMetricLattice.val_nonneg _) (deg_nonneg hψ.nonneg)]

open MeasureTheory in
private theorem integral_step {g L ψ : Pt K → ℝ} (cont : Continuous g) (r : ℝ) (hL : IsTest L) (hψ : IsTest ψ) :
    ∫ z, (g z - Q (L + ψ) z / 2 * r) * (L + ψ) z =
      (∫ z, (g z - Q L z / 2 * r) * L z) + ∫ z, (g z - (Q L z + 2⁻¹ * Q ψ z) * r) * ψ z := by
  have c := Q.continuous hL
  have c' := Q.continuous hψ
  have i₁ := hL.integrable_mul (f := fun z => g z - Q L z / 2 * r) (by fun_prop)
  have i₂ := hψ.integrable_mul (f := fun z => g z - (Q L z + 2⁻¹ * Q ψ z) * r) (by fun_prop)
  have i₃ := hψ.integrable_mul c
  have i₄ := hL.integrable_mul c'
  have := integral_add (i₁.add i₂) ((i₃.sub i₄).const_mul (r / 2))
  rw [integral_const_mul, integral_sub' i₃ i₄, Q.symm hL hψ, sub_self, mul_zero, add_zero, integral_add' i₁ i₂] at this
  rw [← this]
  congr 1 with z
  simp only [Q.map_add hL hψ, Pi.add_apply, Pi.sub_apply]
  ring

omit [DecidableEq ι] in
theorem Curves.sections_jets_le_integral {P D g : Pt K → ℝ} {r : ℝ} (hP : IsTestDivisor P) (hD : IsTestDivisor D)
    (hΨ : IsTestDivisor Ψ) (slight : IsSlight (D + Ψ)) (hS : S = C.old j P ⊓ C.far j (D + Ψ)) (le : U ≤ C.old j P ⊓ C.far j D)
    (hZ : G.IsSupportedOnFactors {j}ᶜ Z) (finU : U.FinDeg) (finZ : Z.FinDeg) (finY : ∀ x, (Y x).FinDeg)
    (leads : ∀ x, (C.farFlag j P D).Leads x U (Y x)) (cont : Continuous g)
    (fibre : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sections ⊥ (Y x ⊓ Z) (e + (1 - deg P) * x.freq - Q D x - t * Q Ψ x) ≤ g x - t * Q Ψ x * r) :
    sections S ((U ⊔ S) ⊓ (Z ⊔ S)) e ≤ ∫ x, (g x - Q Ψ x / 2 * r) * Ψ x := by
  refine le_of_forall_mul (c := deg Ψ * (5 + |r|)) fun ε pos => ?_
  have finS : S.FinDeg := hS ▸ (C.degGE_zero_copy j P).1.inf (C.finDeg_far j slight)
  have finR := (finU.sup finS).inf (finZ.sup finS)
  set R := (U ⊔ S) ⊓ (Z ⊔ S)
  let F := (C.farFlag j P D).step
  have hF := (C.farFlag j P D).on_step
  rw [show S = R ⊓ F Ψ from (inf_eq_right.2 (le_inf le_sup_right le_sup_right)).symm.trans (congrArg (R ⊓ ·) hS)]
  refine slabs_induction (p := fun L => sections (R ⊓ F L) R e ≤
    (∫ x, (g x - Q L x / 2 * r) * L x) + deg L * (5 + |r|) * ε) Q hΨ pos ?_ fun x => ?_
  · have : R ≤ F 0 := by
      change _ ≤ _ ⊓ C.far j (D + 0)
      rw [add_zero]
      exact inf_le_of_left_le (sup_le le (hS ▸ inf_le_inf_left _ (C.far_anti j hD slight (le_add_of_nonneg_right hΨ.nonneg))))
    simp [inf_eq_left.2 this, sections, (SlopesLE.refl finR).slopeExcess_eq]
  obtain ⟨δ, hδ, approx⟩ := exists_sections_le_of_relVal bot_le ((finY x).inf finZ)
    (e + (1 - deg P) * x.freq - Q D x + |Q Ψ x|) pos
  obtain ⟨Y', fin, hY, near, η, hη, lead⟩ := leads x δ hδ
  obtain ⟨η', hη', slopes⟩ := C.slopesLE j hP x ε pos
  filter_upwards [thinFunctionsFilter_thin hη, thinFunctionsFilter_thin hη', thinFunctionsFilter_near cont pos,
    thinFunctionsFilter_near (g := fun z => z.freq - Q D z) (Pt.continuous_frequency.sub (Q.continuous hD.1)) pos]
    with ψ thin thin' near₁ near₂ L hL hψ below t ht near₃ ih
  have sl : IsSlight (D + (L + ψ)) := ⟨hD.add (hL.add hψ), slight.admissible.mono (add_le_add le_rfl below)⟩
  have sl' : IsSlight (D + L + ψ) := by rwa [add_assoc]
  replace slopes := slopes (a := x.freq - Q D x - t * Q Ψ x + 2 * ε) (hD.add hL) hψ sl' thin' fun τ hτ z hz => by
    rw [Q.map_add hD.1 hL.1]
    linarith [(abs_le.1 (near₂ z hz)).2, (abs_le.1 (near₃ τ hτ z hz)).1]
  rw [add_assoc D] at slopes
  change SlopesLE _ (F (L + ψ)) (F L) _ at slopes
  have slab : val (F L) - val (F (L + ψ)) ≤ deg ψ := by
    simp only [F, farFlag]
    rw [C.val_inf j hP sl, C.val_inf j hP ⟨hD.add hL, sl'.admissible.of_add_left hψ.nonneg⟩, ← add_assoc, (hD.add hL).deg_add hψ]
    have := deg_nonneg hψ.nonneg
    grind
  have key := sections_slab_le_val_sub_mul (G.split {j}) slopes (fin.inf finZ) (finR.inf slopes.finDeg_right)
  rw [(hF L).left, (hF (L + ψ)).left, (hY.inf hZ).right] at key
  replace key := key inf_le_right (jets_inf_le (hS ▸ inf_le_inf_left _ (C.far_anti j sl.1 slight (add_le_add le_rfl below)))
    slopes.le (hF _) hY hZ (lead L ψ hL hψ sl thin)) e
  rw [inf_assoc R, inf_eq_right.2 slopes.le] at key
  replace key := key.trans (mul_le_mul (d := g x - t * Q Ψ x * r + 4 * ε) slab (by
    have h₁ := (approx _ (.bot (fin.inf finZ)) ((relVal_inf_same_le ..).trans near) (e + (1 - deg P) * x.freq - Q D x - t * Q Ψ x)
      (by nlinarith [ht.1, ht.2, neg_abs_le (Q Ψ x), abs_nonneg (Q Ψ x)]))
    refine (slopeExcess_le_add_mul _ (.bot (fin.inf finZ)) (t := -(e + (1 - deg P) * x.freq - Q D x - t * Q Ψ x))
      (by linarith)).trans ?_
    have h₂ : val (Y' ⊓ Z) ≤ 1 := (val_mono le_top).trans G.dim_eq.le
    have h₃ := fibre x t ht
    unfold sections at h₁ h₃
    rw [Bundle.val_bot]
    linear_combination h₁ + h₃ + 3 * ε * h₂) slopeExcess_nonneg (deg_nonneg hψ.nonneg))
  have c := Q.continuous hL.1
  have c' := Q.continuous hψ.1
  have int := hψ.isDivisor.le_integral_mul (f := fun z => g z - (Q L z + 2⁻¹ * Q ψ z) * r) (a := g x - t * Q Ψ x * r - ε - ε * |r|)
    (hψ.integrable_mul (by fun_prop)) fun z hz => by
      have := mul_le_mul_of_nonneg_right (near₃ 2⁻¹ (by norm_num) z hz) (abs_nonneg r)
      rw [← abs_mul] at this
      linarith [(abs_le.1 this).2, (abs_le.1 (near₁ z hz)).1]
  have add : sections (R ⊓ F (L + ψ)) R e ≤ sections (R ⊓ F (L + ψ)) (R ⊓ F L) e + sections (R ⊓ F L) R e :=
    slopeExcess_le_add _ (slopes.inf_left finR).finLE ⟨inf_le_left, finR.inf slopes.finDeg_right, finR⟩ _
  rw [integral_step cont r hL.1 hψ.1, hL.deg_add hψ]
  linarith

section

variable (hE : Edges Q β E) (χ : Euler Q E) (hD : ∀ l, IsTest (D l))
include hE hD

omit [Countable ι] in
private theorem chi_fibre (x : Pt K) : χ.chi s P (fun l => D l + left x (E j l)) e =
    χ.degree s (fun l => 1 - deg (P l)) (fun l => D l + left x (E j l)) +
      e * χ.rank s fun l => 1 - deg (P l) - deg (D l) - deg (E j l) := by
  simp only [Euler.chi, (hD _).deg_add ((hE.bounded j _).toIsTest.left x), deg_left, sub_add_eq_sub_sub]

omit [Countable ι] in
private theorem continuous_chi_fibre {σ : Pt K → ℝ} (cont : Continuous σ) :
    Continuous fun x => χ.chi s P (fun l => D l + left x (E j l)) (σ x) := by
  simp only [chi_fibre hE χ hD]
  exact (χ.continuous _ _ j hD).add (cont.mul continuous_const)

open MeasureTheory in
private theorem chi_sub (hj : j ∈ s) (hΨ : IsTest Ψ) : χ.chi s P D e - χ.chi s P (D + Pi.single j Ψ) e =
    ∫ x, χ.chi (s.erase j) P (fun l => D l + left x (E j l)) (e + (1 - deg (P j)) * x.freq - Q (D j) x - Q Ψ x / 2) * Ψ x := by
  have c := Q.continuous (hD j)
  have c' := Q.continuous hΨ
  have degs : (fun l => 1 - deg (P l) - deg ((D + Pi.single j Ψ : ι → Pt K → ℝ) l)) =
      (fun l => 1 - deg (P l) - deg (D l)) - Pi.single j (deg Ψ) := by
    ext l
    obtain rfl | ne := eq_or_ne l j
    · simp [(hD l).deg_add hΨ, sub_add_eq_sub_sub]
    · simp [ne]
  have diff := χ.degree_sub hj (fun l => 1 - deg (P l)) hD hΨ
  have sum := integral_add (hΨ.integrable_mul (continuous_chi_fibre hE χ hD (s := s.erase j) (P := P) (j := j)
    (σ := fun x => (1 - deg (P j)) * x.freq - Q (D j) x - Q Ψ x / 2) (by fun_prop)))
    (hΨ.integrable.const_mul (e * χ.rank (s.erase j) fun l => 1 - deg (P l) - deg (D l) - deg (E j l)))
  simp only [chi_fibre hE χ hD, integral_const_mul] at sum ⊢
  simp only [mul_comm (Ψ _)] at diff
  rw [Euler.chi, Euler.chi, degs, χ.rank_sub_single hj]
  rw [← diff, show ∫ x, Ψ x = deg Ψ from rfl] at sum
  convert sum.symm using 1
  · ring
  · congr 1 with x; ring

end

theorem Curves.sections_jets_le (hE : Edges Q β E) (χ : Euler Q E) (h : Ample Q β A B s P D) (hj : j ∈ s) (he : #s * B < e)
    (hΨ : IsTestDivisor Ψ) (bounded : Bounded Q A B (D j + Ψ)) (hS : S = C.old j (P j) ⊓ C.far j (D j + Ψ))
    (le : U ≤ C.old j (P j) ⊓ C.far j (D j)) (hZ : G.IsSupportedOnFactors {j}ᶜ Z) (finU : U.FinDeg) (finZ : Z.FinDeg) (finY : ∀ x, (Y x).FinDeg)
    (leads : ∀ x, (C.farFlag j (P j) (D j)).Leads x U (Y x))
    {κ : Type*} (t : Finset κ) (w : κ → ℝ) (R : κ → ι → Pt K → ℝ) (same : ∀ a ∈ t, R a j = P j)
    (fibre : ∀ x e', #(s.erase j) * (B + x.freq * β) < e' →
      sections ⊥ (Y x ⊓ Z) e' ≤ ∑ a ∈ t, w a * χ.chi (s.erase j) (R a) (fun l => D l + left x (E j l)) e') :
    sections S ((U ⊔ S) ⊓ (Z ⊔ S)) e ≤ ∑ a ∈ t, w a * (χ.chi s (R a) D e - χ.chi s (R a) (D + Pi.single j Ψ) e) := by
  have hD l : IsTest (D l) := (h.bounded l).toIsTest
  have c := Q.continuous (hD j)
  have c' := Q.continuous hΨ.1
  have room := h.room j hj
  have lt : A < 1 := by linarith [deg_nonneg (h.test j).nonneg, mul_nonneg (#s).cast_nonneg hE.pos.le]
  let φ (x : Pt K) (e' : ℝ) := ∑ a ∈ t, w a * χ.chi (s.erase j) (R a) (fun l => D l + left x (E j l)) e'
  let r := ∑ a ∈ t, w a * χ.rank (s.erase j) fun l => 1 - deg (R a l) - deg (D l) - deg (E j l)
  have affine x e' b : φ x e' - b * r = φ x (e' - b) := by
    simp only [φ, r, chi_fibre hE χ hD, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  refine (C.sections_jets_le_integral (g := fun x => φ x (e + (1 - deg (P j)) * x.freq - Q (D j) x)) (r := r) (h.test j)
    (h.bounded j).toIsTestDivisor hΨ (bounded.isSlight lt) hS le hZ finU finZ finY leads
    (continuous_finset_sum _ fun a _ => continuous_const.mul (continuous_chi_fibre hE χ hD (by fun_prop)))
    fun x τ hτ => ?_).trans_eq ?_
  · refine (fibre x _ ?_).trans (affine ..).ge
    have h₁ := (h.bounded j).pairing_le x
    have h₂ := bounded.pairing_le x
    rw [Q.map_add (hD j) hΨ.1] at h₂
    rw [cast_card_erase_of_mem hj]
    linarith [mul_le_mul_of_nonneg_left h₂ hτ.1, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hτ.2),
      mul_lt_mul_of_pos_left room x.frequency_pos₂, mul_pos x.frequency_pos₂ hE.pos]
  · simp only [affine]
    simp only [φ, sum_mul, mul_assoc]
    rw [MeasureTheory.integral_finset_sum _ fun a _ => (hΨ.integrable_mul (continuous_chi_fibre hE χ hD (by fun_prop))).const_mul _]
    exact sum_congr rfl fun a ha => by rw [chi_sub hE χ hD hj hΨ.1, same a ha, MeasureTheory.integral_const_mul]

end FontaineMazurTheory.Zeros
