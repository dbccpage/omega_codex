import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.CrudeSubgroups

noncomputable section

open Function Finset Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped Pointwise RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Algebraic

theorem inner_fibre_le {Ω : Type} [Finite Ω] [Nonempty Ω] {M : Model} {σ η} {h h' u : M.Point Ω} {e e' ν c : ℝ}
    (hF : M.IsFibre σ η e ν h) (hF' : M.IsFibre σ η e' ν h') (hu : M.HeightLE u c) :
    ⟪u, h⟫ ≤ ⟪u, h'⟫ + ‖u‖ * (e + e') := by
  obtain ⟨δ, pos, near⟩ := hF.near
  obtain ⟨δ', pos', near'⟩ := hF'.near
  obtain ⟨c, height⟩ := hF'.height
  have posm := lt_min pos pos'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, prime, near, near', liouville⟩ := ((Filter.frequently_atTop.2 Nat.exists_infinite_primes).and_eventually
    (near.and (near'.and (M.eventually_pair_le posm hu height hε)))).exists
  have one := M.abs_expect_pair_sub_le
    ((expect_le_expect fun v _ => M.atDepth_dis_mono v posm (min_le_left ..) ..).trans (near prime))
    fun v => (M.norm_relabel (σ p v) u).le
  have two := M.abs_expect_pair_sub_le
    ((expect_le_expect fun v _ => M.atDepth_dis_mono v posm (min_le_right ..) ..).trans (near' prime))
    fun v => (M.norm_relabel (σ p v) u).le
  simp only [Points.Pairing.pair_relabel] at one two
  have : ⟪u, h⟫ ≤ 𝔼 v : M.Place p, (M.atDepth v (min δ δ')).pair u h :=
    le_expect univ_nonempty fun v _ => Points.Pairing.inner_le_pair ..
  linarith [(abs_le.1 one).1, (abs_le.1 two).2]

theorem mass_sub_inner_le {R : Rep} {P : Points} {n : ℕ} {ε : ℝ} {x y : P.Point (R.Sample n)} (one : 1 ≤ ε)
    (hx : ‖x‖ ≤ 5 * R.unit n) (hy : ‖y‖ ≤ 5 * R.unit n) : P.mass y - ⟪x, y⟫ ≤ 200 * ε * R.unit n ^ 2 := by
  have := R.unit_nonneg n
  have a := (inner_le_norm_mul_norm y _).trans (mul_le_mul hy (R.norm_whole_le_unit P n) (EuclideanCone.norm_nonneg _) (by positivity))
  have b := P.innerPairing.neg_le_pair x y
  have c := mul_le_mul hx hy (EuclideanCone.norm_nonneg _) (by positivity)
  simp only [Points.inner_whole, Points.innerPairing_pair] at a b
  grw [← one]
  linarith [sq_nonneg (R.unit n)]

def loss (R : Rep) : ℝ := 402 * 12 * (R.copies * R.dim)

theorem loss_nonneg (R : Rep) : 0 ≤ loss R := by unfold loss; positivity

namespace Setting

variable {R : Rep} (s : Setting R)

section

variable {i : ℕ} {D : Digits R.ℓ (s.n i)} {ε X X' X'' : ℝ} (ge : (s.n i : ℝ)⁻¹ ≤ ε)
  (admissible : R.Admissible (ε * (s.n i * log R.ℓ)) (s.X₁ i) D)
include ge admissible

theorem flat_le (le : s.X₁ i ≤ X) (h' : X' ∈ Set.Icc X (s.X₁ i * X)) (h'' : X'' ∈ Set.Icc X (s.X₁ i * X)) :
    -(s.M i).mass (R.secondBarycentreNoise (s.M i) D X') - ⟪R.secondBarycentreNoise (s.M i) D X', R.secondBarycentreNoise (s.M i) D X''⟫ ≤
      200 * ε * R.unit (s.n i) ^ 2 := by
  suffices (s.M i).mass (R.box (s.M i) D X'') - ⟪R.box (s.M i) D X', R.box (s.M i) D X''⟫ ≤ 200 * ε * R.unit (s.n i) ^ 2 by
    simp only [Rep.box, Points.inner_coneAdd_whole, Points.coneAdd_whole_inner, Points.mass_coneAdd] at this
    linarith
  have pos := (s.X₁_pos i).trans_le le
  obtain one | one := le_total 1 ε
  · exact mass_sub_inner_le one (R.norm_box_le _ _ (pos.trans_le h'.1)) (R.norm_box_le _ _ (pos.trans_le h''.1))
  have F := s.precise i ge one
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ > 0, θ ^ 2 = ε := ⟨√ε, sqrt_pos.2 F.pos, sq_sqrt F.pos.le⟩
  obtain ⟨y, near, -⟩ := F.exists_near hθ admissible le
  obtain ⟨a, b⟩ := near h'.1 h'.2
  obtain ⟨c, d⟩ := near h''.1 h''.2
  have := pow_le_pow_left₀ dist_nonneg ((dist_triangle_left ..).trans (add_le_add a c)) 2
  rw [dist_sq_eq] at this
  linarith [F.mass_box_le D (le.trans h''.1), sq_nonneg (θ * R.unit (s.n i))]

theorem exists_scale : ∃ b > 0, (s.M i).mass (R.box (s.M i) D (s.X₁ i)) -
    ⟪R.readingBarycentre (s.M i) D b (s.X₁ i), R.box (s.M i) D (s.X₁ i)⟫ ≤ 200 * ε * R.unit (s.n i) ^ 2 := by
  have pos := s.X₁_pos i
  have := R.unit_nonneg (s.n i)
  obtain one | one := le_total 1 ε
  · exact ⟨1, one_pos, mass_sub_inner_le one (((s.M i).norm_eta_le_four_mul _ _ one_pos pos).trans
      (by linarith [R.norm_readingMark_le_unit (s.M i).toPoints D])) (R.norm_box_le _ _ pos)⟩
  have F := s.precise i ge one
  have := F.pos
  obtain ⟨L, hL, -, fibres⟩ := F.fibres
  obtain ⟨b, hb, y, fibre, -, near⟩ := F.exists_fibre admissible.le_k pos
  have le := le_mul_of_one_le_left pos.le (s.one_le_X₁ i)
  have near := near le_rfl le (admissible.fits le (sq _).ge)
  have own := inner_fibre_le (h' := R.readingBarycentre (s.M i) D b (s.X₁ i)) fibre ((fibres D).1.isFibre_eta hb hL)
    (R.height_box _ D pos)
  grw [R.norm_box_le _ _ pos] at own
  simp only [EuclideanCone.inner_comm (R.box ..)] at own
  exact ⟨b, hb, by linarith [F.mass_box_le D le_rfl, show 0 ≤ ε * R.unit (s.n i) ^ 2 by positivity]⟩

end

structure AreFlat (D : ∀ i, Digits R.ℓ (s.n i)) (Ψ : ∀ i, Set (ZMod (R.ℓ ^ s.n i))) (e : ℕ → ℝ) : Prop extends
    s.AreDigits D Ψ where
  admissible : ∃ ε : ℕ → ℝ, (∀ i, (s.n i : ℝ)⁻¹ ≤ ε i) ∧ (∀ i, R.Admissible (ε i * (s.n i * log R.ℓ)) (s.X₁ i) (D i)) ∧
    s.scale.Small fun i => 402 * (ε i * R.unit (s.n i) ^ 2) - e i

variable {D : ∀ i, Digits R.ℓ (s.n i)} {Ψ Ξ : ∀ i, Set (ZMod (R.ℓ ^ s.n i))} {J e X X' : ℕ → ℝ}

theorem nonneg_of_isStable {i a J} {Ψ : Set (ZMod (R.ℓ ^ s.n i))} (h : IsStable R (s.C i) (s.Λ i) J a Ψ) : 0 ≤ J :=
  (div_nonneg (by positivity) (s.Λ_pos i).le).trans h.div_le

theorem exists_areFlat (h : ∀ i, IsStable R (s.C i) (s.Λ i) (J i) (R.trace · 1) (Ψ i)) :
    ∃ D, s.AreFlat D Ψ fun i => loss R * J i := by
  obtain ⟨D, digits⟩ := s.exists_areDigits fun i => (h i).isSeed
  choose q _ worst using fun i => exists_max_image (Iic (s.n i ^ s.C i)) (fun p =>
    (D i).carry (PadicInt.toZModPow (s.n i) (R.trace p 1) • (D i).diff) - gain (R.trace p 1) (Ψ i) (Ψ i)) nonempty_Iic
  obtain ⟨g, small, nonneg, le⟩ := (((digits.carry_le_gain fun i => R.trace (q i) 1).max digits.small_carry_diff).max
    (small_const _ (log R.ℓ))).exists_nonneg
  simp only [max_le_iff] at le
  have pos : 0 < log R.ℓ := by linarith [R.half_le_log_ℓ]
  refine ⟨D, digits, fun i => 12 * (J i + g i) / (s.n i * log R.ℓ), fun i => ?_, fun i => ?_,
    (small.const_mul _ (loss_nonneg R)).mono fun i => ?_⟩ <;> have := s.one_le_n i <;> have := s.nonneg_of_isStable (h i)
  · rw [le_div_iff₀ (by positivity), inv_mul_cancel_left₀ (by positivity)]
    linarith [(le i).2]
  · rw [div_mul_cancel₀ _ (by positivity)]
    refine Rep.admissible_of_carry_le (s.X₁_pos i) (s.finest i).first_le (digits.le_k i) (digits.k_le i)
      (by linarith [(le i).1.2]) fun p good hp => ?_
    have hp : p ≤ s.n i ^ s.C i := mod_cast hp.trans (s.sq_X₁_le i)
    linarith [worst i p (mem_Iic.2 hp), (le i).1.1, (h i).gain_le p good hp]
  · rw [R.unit_sq, loss]
    apply le_of_eq; field_simp; ring

theorem mean_gain_le {i a J} {Ψ : Set (ZMod (R.ℓ ^ s.n i))} (h : IsStable R (s.C i) (s.Λ i) J a Ψ) :
    ∑ p ∈ window 1 (s.X₁ i), log p / p * gain (a p) Ψ Ψ ≤ 4 * J := by
  have := s.nonneg_of_isStable h
  grw [← Window.weight_le_four le_rfl (s.X₁_pos i), weight, sum_mul]
  gcongr with p hp
  exact h.gain_le p (s.good_of_mem le_rfl hp) (mod_cast le_trans (a := (p : ℝ))
    (by nlinarith [(mem_window.1 hp).2.2, exp_one_lt_d9, s.one_le_X₁ i]) (s.sq_X₁_le i))

def line (i : ℕ) : ZMod (R.ℓ ^ s.n i) →+ R.Sample (s.n i) := .mk' (· • R.vec (s.n i) 1 1) (add_smul · · _)

@[simp] theorem line_apply (i : ℕ) (z) : s.line i z = z • R.vec (s.n i) 1 1 := rfl

def reader (c : ℕ → R.Copy) (i : ℕ) : R.Sample (s.n i) →+ ZMod (R.ℓ ^ s.n i) := (R.read (s.n i) (c i) 1).toAddMonoidHom

def act (g : ℕ → R.Γ) (i : ℕ) : R.Sample (s.n i) →+ R.Sample (s.n i) := (R.translate (s.n i) (g i) 1).toAddEquiv

theorem reader_act_line_eq_trMod_mul (g : ℕ → R.Γ) (i : ℕ) (z) :
    s.reader (fun i => R.copy (g i)) i (s.act g i (s.line i z)) = R.trMod (s.n i) (g i) * z := by
  simp [reader, act, mul_comm]

variable (D) in
def gap (i : ℕ) {q : ℕ} (j : ℕ) (v : (s.M i).Place q) : ℝ := √(log (Nat.card (R.Sample (s.n i)))) *
  ((s.M i).atDepth v 1).dis (R.secondBarycentreNoise (s.M i) (D i) (q ^ j * s.X₁ i))
    ((s.M i).relabel (R.left (s.n i) ((s.M i).φ q v ^ j)) (R.secondBarycentreNoise (s.M i) (D i) (s.X₁ i)))

theorem small_gap (D) {q : ℕ → ℕ} (j : ℕ → ℕ) (good : ∀ i, R.Good (q i)) :
    s.scale.Small fun i => 𝔼 v : (s.M i).Place (q i), s.gap D i (j i) v := by
  refine s.small_unit.mono fun i => ?_
  obtain ⟨L, hL, -, fibres⟩ := (s.finest i).fibres
  have F := (fibres (D i)).2
  have := F.of_large (j i) one_pos hL (good i).1 (good i).2 one_pos (by rwa [one_mul, one_le_div (by linarith [F.one_le])])
  simp only [gap, ← mul_expect, map_pow, ← (s.M i).norm_whole_sq, sqrt_sq (EuclideanCone.norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left this (EuclideanCone.norm_nonneg _)).trans ?_
  have := R.unit_nonneg (s.n i)
  grw [R.norm_whole_le_unit]
  linarith

theorem le_pow_mul {q : ℕ} (good : R.Good q) (i j : ℕ) : s.X₁ i ≤ q ^ j * s.X₁ i :=
  le_mul_of_one_le_left (s.X₁_pos i).le (one_le_pow₀ (mod_cast good.1.one_le))

variable {s}

theorem AreDigits.congruent (h : s.AreDigits D Ψ) {q : ℕ → ℕ} (j : ℕ → ℕ) (good : ∀ i, R.Good (q i))
    {v : ∀ i, (s.M i).Place (q i)} (E : Elements s.scale fun i => (s.M i).atDepth (v i) 1) :
    let low := E.group (s.lower D s.X₁); let high := E.group (s.lower D fun i => q i ^ j i * s.X₁ i)
    let g i := (s.M i).φ _ (v i) ^ j i
    relDim E low (high.comap (E.map (s.act g))) ≤ (E.value fun i => s.gap D i (j i) (v i)) ∧
      relDim E high (low.comap (E.map (s.act fun i => (g i)⁻¹))) ≤ E.value fun i => s.gap D i (j i) (v i) := by
  intro low high g
  have crude := h.isCrudeSubgroup_lower fun _ => le_rfl
  have := h.isCrudeSubgroup_lower fun i => s.le_pow_mul (good i) i (j i)
  let σ i := (R.translate (s.n i) (g i) 1).toAddEquiv
  have := crude.relabel σ
  have near := relDim_le_localDistance E (s.lower D fun i => q i ^ j i * s.X₁ i) fun i => (s.M i).relabel (σ i).toEquiv (s.lower D s.X₁ i)
  rw [E.group_relabel crude.self σ, relDim_map] at near
  refine ⟨near.2, le_trans (relDim_anti_right E _ _ _ ?_) near.1⟩
  rintro _ - ⟨x, hx, rfl⟩
  rwa [AddSubgroup.mem_comap, E.map_map_eq_self fun i a => ?_]
  simpa [act, σ] using (R.translate (s.n i) (g i) 1).symm_apply_apply a

variable {β : ∀ i, (s.M i).Pairing} [∀ i, (β i).IsLocal] (E : Elements s.scale β)

theorem AreDigits.trace (h : s.AreDigits D Ψ) (hΞ : s.scale.IsApprox Ξ) (le : ∀ i, s.X₁ i ≤ X i) (c : ℕ → R.Copy)
    (a : ℕ → ℤ_[R.ℓ]) : relDim E (E.group (s.lower D X))
      ((setGroup E Ξ).comap (E.map fun i => .comp (.mulLeft (PadicInt.toZModPow (s.n i) (a i))) (s.reader c i))) ≤
      E.value fun i => R.copies * ∑ p ∈ window 1 (X i), log p / p * gain (a i * R.trace p 1) (Ψ i) (Ξ i) := by
  let τ i := AddMonoidHom.comp (.mulLeft (PadicInt.toZModPow (s.n i) (a i))) (s.reader c i)
  have hom := isAlmostHom (S := s.scale) τ
  have rΨ := h.approx.represents (P := fun i => (s.M i).toPoints)
  have rΞ := hΞ.represents (P := fun i => (s.M i).toPoints)
  have y := (hΞ.preimage hom).represents (P := fun i => (s.M i).toPoints)
  have := rΨ.isCrudeSubgroup
  have := rΞ.isCrudeSubgroup
  let u i := (s.M i).info (gaugeOf (almostPreimage (τ i) (Ξ i)))
  have key {β : ∀ i, (s.M i).Pairing} [∀ i, (β i).IsLocal] (E : Elements s.scale β) (x) [s.scale.IsCrudeSubgroup₂ x] :
      relDim E (E.group x) ((setGroup E Ξ).comap (E.map τ)) = E.value fun i => -(β i).pair (u i) (x i) := by
    rw [← E.almostHomMap_hom_eq_map, ← rΞ.group_preimage E hom y, relDim, inf_comm, y.isSharp.dim_inf, E.dim_group]
    simp [Points.ofSet, Points.Pairing.noise_pair_infoSubWhole_eq_sub_mass, u]; ring
  have := h.isCrudeSubgroup_lower le
  rw [key]
  refine E.value_le (s.small_of_forall (fun i (g : R.Γ) => R.copies * (-⟪u i, (s.M i).noise
    (R.kept (D i) (fun k => R.copy g * (R.base k)⁻¹) g)⟫ - gain (a i * R.tr g) (Ψ i) (Ξ i))) 1 (fun g => ?_) fun i b nonneg hb => ?_)
  · refine Small.const_mul (small_of_elements (fun i => (s.M i).innerPairing) fun E => ?_) _
    have x := h.represents_kept (𝒞 := fun i k => R.copy (g i) * (R.base k)⁻¹) g
      fun i => (mul_right_injective _).comp R.inv_base_injective
    have := x.isCrudeSubgroup
    have tr := isAlmostHom (S := s.scale) fun i => AddMonoidHom.mulLeft (R.trMod (s.n i) (g i))
    have image := (h.approx.image tr).represents (P := fun i => (s.M i).toPoints)
    have := image.isCrudeSubgroup
    simp only [← Points.innerPairing_pair]
    rw [Ruler.value_sub, ← key E, value_gain E h.approx hΞ, sub_nonpos]
    refine (relDim_le_relDim E _ _ _ ((setGroup E Ξ).comap (E.map fun i => .mulLeft (PadicInt.toZModPow (s.n i) (a i))))
      (E.map (s.reader c)) (fun _ mem => (x.arrow image (isAlmostHom (s.reader c)) (h.maps_read g _ c)).map_mem _ mem)
      (by simp [τ])).trans ?_
    rw [rΨ.group_image E tr image, E.almostHomMap_hom_eq_map, relDim_map]
    refine relDim_anti_right E _ _ _ fun z _ mem => ?_
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, E.map_map _ fun i z => ?_]
    exacts [mem, by simp [Rep.trMod, mul_assoc]]
  · have pos := (s.X₁_pos i).trans_le (le i)
    have test := (R.isBarycentre_secondBarycentreNoise (s.M i) (D i) pos).test (u := u i) ((s.M i).height_info _)
    have bound := (s.M i).integral_le (s := window 1 (X i)) fun p _ v => hb ((s.M i).φ p v)
    grw [Window.weight_le_four le_rfl pos, s.four_le i] at bound
    simp only [Rep.noiseMark, Points.relabel_smul, R.relabel_left_noise, EuclideanCone.inner_smul_right, mul_one,
      Model.integral_const_mul, Model.integral_sub, Model.integral_neg] at test bound
    rw [← (s.M i).integral_of_primes, (s.M i).integral_congr (g := fun p v => gain (a i * R.tr ((s.M i).φ p v)) (Ψ i) (Ξ i))
      fun p hp v => by rw [Rep.tr, R.trace_of_isConj ((s.M i).isConj (s.good_of_mem (le i) hp) v)]]
    grw [← (β i).inner_le_pair, lower]
    linarith

namespace AreFlat

variable (h : s.AreFlat D Ψ e)
include h

theorem step (le : ∀ i, s.X₁ i ≤ X i) (le' : ∀ i, s.X₁ i ≤ X' i) (near : ∀ i, X i ≤ s.X₁ i * X' i)
    (near' : ∀ i, X' i ≤ s.X₁ i * X i) : relDim E (E.group (s.lower D X)) (E.group (s.lower D X')) ≤ E.value e := by
  obtain ⟨ε, ge, admissible, small⟩ := h.admissible
  have := h.isCrudeSubgroup_lower le
  have := h.isCrudeSubgroup_lower le'
  grw [relDim, ← le_dim_inf, E.dim_group, ← E.value_le small, ← Ruler.value_neg, ← Ruler.value_sub]
  refine E.value_mono fun i => ?_
  have mem {x y : ℝ} (le : s.X₁ i ≤ x) (near : x ≤ s.X₁ i * y) : x ∈ Set.Icc (min x y) (s.X₁ i * min x y) :=
    ⟨min_le_left .., by rw [mul_min_of_nonneg _ _ (s.X₁_pos i).le]; exact le_min (by nlinarith [s.one_le_X₁ i]) near⟩
  have flat {x} := s.flat_le (X'' := x) (ge i) (admissible i) (le_min (le i) (le' i)) (mem (le i) (near i))
  have := (s.finest i).pos.trans_le (ge i)
  simp only [lower, ← EuclideanCone.inner_self]
  linarith [flat (mem (le i) (near i)), flat (min_comm (X' i) _ ▸ mem (le' i) (near' i)),
    show 0 ≤ ε i * R.unit (s.n i) ^ 2 by positivity]

theorem flat (k : ℕ → ℕ) (m : ℕ) (hk : ∀ i, k i + 1 ≤ s.Λ i ^ m) (le : ∀ i, s.X₁ i ≤ X i) (le' : ∀ i, s.X₁ i ≤ X' i)
    (near : ∀ i, X i ≤ s.X₁ i ^ k i * X' i) (near' : ∀ i, X' i ≤ s.X₁ i ^ k i * X i) :
    relDim E (E.group (s.lower D X)) (E.group (s.lower D X')) ≤ E.value fun i => k i * e i := by
  have := h.isCrudeSubgroup_lower le
  have := h.isCrudeSubgroup_lower le'
  let r i x := relative (s.lower D X i) (R.secondBarycentreNoise (s.M i) (D i) x)
  let T i := {x : ℝ × ℝ // s.X₁ i ≤ x.1 ∧ s.X₁ i ≤ x.2 ∧ x.1 ≤ s.X₁ i * x.2 ∧ x.2 ≤ s.X₁ i * x.1}
  have (i : ℕ) : Nonempty (T i) := ⟨(s.X₁ i, s.X₁ i), by simp [s.X₁_pos i, s.one_le_X₁ i]⟩
  have value (E : Elements s.scale fun i => (s.M i).innerPairing) (Y) [s.scale.IsCrudeSubgroup₂ (s.lower D Y)] :
    (E.value fun i => r i (Y i)) = _ := value_relative (s.lower D X) (s.lower D Y) E
  refine (relDim_le_relative E _ _).trans (E.value_le (s.small_of_forall
    (fun i (x : T i) => max (r i (X i)) (r i x.1.2 - r i x.1.1 - e i)) m (fun x => ?_) fun i b nonneg hb => ?_))
  · have := h.isCrudeSubgroup_lower fun i => (x i).2.1
    have := h.isCrudeSubgroup_lower fun i => (x i).2.2.1
    refine .max ?_ ?_ <;> refine small_of_elements (fun i => (s.M i).innerPairing) fun E => ?_
    · simp [value, relDim]
    · grw [Ruler.value_sub, Ruler.value_sub, value, value, sub_sub, sub_nonpos, ← h.step E (fun i => (x i).2.1)
        (fun i => (x i).2.2.1) (fun i => (x i).2.2.2.1) fun i => (x i).2.2.2.2]
      exact relDim_triangle ..
  · simp only [max_le_iff] at hb
    have one := s.one_le_X₁ i
    have grow {x : ℝ} (le : s.X₁ i ≤ x) (k : ℕ) : x ≤ s.X₁ i ^ k * x := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one)
    have key (k : ℕ) x (hx : s.X₁ i ≤ x) (h₁ : X i ≤ s.X₁ i ^ k * x) (h₂ : x ≤ s.X₁ i ^ k * X i) :
        r i x - k * e i ≤ (k + 1) * b := by
      induction k generalizing x with
      | zero => simpa [show x = X i by linarith] using (hb (Classical.arbitrary _)).1
      | succ k ih =>
        have up : x ≤ s.X₁ i * x := by simpa using grow hx 1
        have low : s.X₁ i ≤ max (x / s.X₁ i) (min (X i) (s.X₁ i * x)) := le_max_of_le_right (le_min (le i) (hx.trans up))
        have a := (hb ⟨(_, x), low, hx, max_le ((div_le_self (by linarith) one).trans up) (min_le_right ..),
          (div_le_iff₀' (s.X₁_pos i)).1 (le_max_left ..)⟩).2
        rw [pow_succ] at h₁ h₂
        have c := ih _ low (by
            grw [← le_max_right, mul_min_of_nonneg _ _ (by positivity)]
            exact le_min (grow (le i) k) (by linarith))
          (max_le ((div_le_iff₀' (s.X₁_pos i)).2 (by linarith)) (min_le_of_left_le (grow (le i) k)))
        push_cast
        linarith
    exact (key _ _ (le' i) (near i) (near' i)).trans (by grw [hk])

theorem line : relDim E (setGroup E Ψ) ((E.group (s.lower D s.X₁)).comap (E.map s.line)) ≤ E.value e := by
  obtain ⟨ε, ge, admissible, small⟩ := h.admissible
  choose b pos near using fun i => s.exists_scale (ge i) (admissible i)
  have one := injective_of_subsingleton fun _ : Unit => (1 : R.Copy)
  have rΨ := h.approx.represents (P := fun i => (s.M i).toPoints)
  have x := h.represents_kept (fun _ => 1) fun _ => one
  have := rΨ.isCrudeSubgroup
  have := x.isCrudeSubgroup
  have := h.isCrudeSubgroup_lower fun _ => le_rfl
  have := h.isCrudeSubgroup_upper pos
  refine (relDim_le_relDim E _ _ _ (E.group (s.lower D s.X₁)) (E.map s.line)
    (fun _ mem => (rΨ.arrow x (isAlmostHom s.line) (h.maps_line _ _)).map_mem _ mem) (by simp)).trans ?_
  refine (relDim_triangle E _ (E.group (s.upper D b)) _).trans ?_
  grw [relDim, relDim, inf_comm (E.group (s.upper D b)), ← le_dim_inf, ← le_dim_inf, E.dim_group, E.dim_group, ← E.value_le small]
  simp only [← Ruler.value_neg, ← Ruler.value_sub, ← Ruler.value_add]
  refine E.value_mono fun i => ?_
  have mem : s.X₁ i ∈ Set.Icc (s.X₁ i) (s.X₁ i * s.X₁ i) := by simp [s.X₁_pos i, s.one_le_X₁ i]
  have flat := s.flat_le (ge i) (admissible i) le_rfl mem mem
  have test := ((admissible i).fits le_rfl (mem.2.trans (sq _).ge)).le_inner_readingBarycentre (s.M i) (s.finest i).first_le
    (pos i) (s.X₁_pos i) le_rfl (le_mul_of_one_le_left (s.X₁_pos i).le (by simp)) one
  have near := near i
  have := (s.finest i).pos.trans_le (ge i)
  rw [Rep.box, Points.inner_coneAdd_whole, Points.mass_coneAdd, Points.mass_whole, EuclideanCone.inner_comm] at near
  rw [EuclideanCone.inner_self] at flat
  simp only [upper, lower, Points.inner_coneAdd_neg, Points.mass_coneAdd, Points.mass_neg, R.norm_noise_sq _ _ one,
    R.mass_noise _ _ one]
  linear_combination flat + test + near + 2 * ε i * R.dim_mul_le_unit_sq (n := s.n i) le_rfl

end AreFlat

end Setting

end FontaineMazurTheory.DeRham.Algebraic
