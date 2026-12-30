import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightRelations
import Gln.GaussianModel.SteinbergForms.HalfSpace.OnePrime

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergRankThree.Picard.Relations Function Filter MeasureTheory
open SteinbergRankThree.Bundles (rpow_logb ell_rpow_strictMono IsTrop)
open scoped NNReal
variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {R : ℕ} {ρ τ κ ρ' τ' : P → ℝ≥0} {f : P → ℝ}

def Dom (R : ℕ) (ρ τ : P → ℝ≥0) : Prop := ∃ C, ∀ z ∈ region _ R, ρ z ≤ C * τ z

namespace Dom

theorem of_le (l : ∀ z, ρ z ≤ τ z) : Dom R ρ τ := ⟨1, by simp [l]⟩

theorem trans : Dom R ρ τ → Dom R τ κ → Dom R ρ κ := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, fun z m => by grw [h z m, k z m, mul_assoc]⟩

theorem mul : Dom R ρ τ → Dom R ρ' τ' → Dom R (ρ * ρ') (τ * τ') := fun ⟨a, h⟩ ⟨b, k⟩ =>
  ⟨a * b, fun z m => (mul_le_mul' (h z m) (k z m)).trans (mul_mul_mul_comm ..).le⟩

theorem sup : Dom R ρ κ → Dom R τ κ → Dom R (ρ ⊔ τ) κ := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a ⊔ b, fun z m => (sup_le_sup (h z m) (k z m)).trans (max_mul ..).ge⟩

end Dom

theorem semiOn_sup : SemiOn R ρ → SemiOn R τ → SemiOn R (ρ ⊔ τ) := fun ⟨m, p, h⟩ ⟨n, q, k⟩ =>
  ⟨m * n, by positivity, ((h.pow n).sup (k.pow m)).congr fun z _ => by simp [← pow_mul, mul_comm n, (pow_left_mono (M := ℝ≥0) (m * n)).map_max]⟩

theorem semiOn_congr (h : SemiOn R ρ) (e : ∀ z ∈ region _ R, ρ z = τ z) : SemiOn R τ := h.imp fun _ => .imp_right (·.congr fun z m => by simp [e z m])

theorem dom_one (h : SemiOn R ρ) : Dom R ρ 1 := by
  obtain ⟨n, p, h⟩ := h
  obtain ⟨C, l⟩ := (domain_region ⊥ R).exists_le h
  exact ⟨1 ⊔ C, fun z m => by simpa using (le_total (ρ z) 1).imp_right fun o => (le_self_pow₀ o p.ne').trans (l z m)⟩

theorem one_dom (h : SemiOn R ρ) (p : ∀ z, 0 < ρ z) : Dom R 1 ρ := by
  obtain ⟨n, n0, h⟩ := h
  obtain ⟨c, q, l⟩ := (domain_region ⊥ R).exists_pos h fun z _ => pow_pos (p z) n
  refine ⟨c⁻¹ ⊔ 1, fun z m => ?_⟩
  rw [max_mul, le_sup_iff, one_mul, Pi.one_apply, one_le_inv_mul₀ q]
  exact (le_total (ρ z) 1).imp_left fun o => (l z m).trans (pow_le_of_le_one zero_le o n0.ne')

def Ratio (R : ℕ) (ρ : P → ℝ≥0) : Prop := ∃ κ, SemiOn R κ ∧ (∀ z, 0 < κ z) ∧ SemiOn R (ρ * κ)

namespace Ratio

theorem of_nef (h : NefOn ⊥ (region _ R) ρ) : Ratio R ρ := ⟨1, NefOn.one.semiOn, by simp, by simpa using h.semiOn⟩

theorem congr (h : Ratio R ρ) (e : ∀ z ∈ region _ R, ρ z = τ z) : Ratio R τ :=
  h.imp fun _ h => ⟨h.1, h.2.1, semiOn_congr h.2.2 fun z m => by simp [e z m]⟩

theorem mul : Ratio R ρ → Ratio R τ → Ratio R (ρ * τ) := fun ⟨_, a, p, h⟩ ⟨_, b, q, k⟩ =>
  ⟨_, a.mul b, fun z => mul_pos (p z) (q z), by rw [mul_mul_mul_comm]; exact h.mul k⟩

theorem sup : Ratio R ρ → Ratio R τ → Ratio R (ρ ⊔ τ) := fun ⟨_, a, p, h⟩ ⟨_, b, q, k⟩ =>
  ⟨_, a.mul b, fun z => mul_pos (p z) (q z), semiOn_congr (semiOn_sup (h.mul b) (k.mul a)) fun z _ => by simp [max_mul]; congr 1 <;> ring⟩

theorem inv (h : Ratio R ρ) (p : ∀ z, 0 < ρ z) : Ratio R ρ⁻¹ :=
  let ⟨_, a, q, h⟩ := h; ⟨_, h, fun z => mul_pos (p z) (q z), semiOn_congr a fun z _ => by simp [(p z).ne']⟩

theorem rpow (h : Ratio R ρ) {c : ℚ} (n : 0 ≤ c) : Ratio R fun z => ρ z ^ (c : ℝ) := by
  lift c to ℚ≥0 using n
  have key {τ : P → ℝ≥0} : SemiOn R τ → SemiOn R fun z => τ z ^ ((c : ℚ) : ℝ) := fun ⟨m, p, h⟩ =>
    ⟨c.den * m, by positivity, (h.pow c.num).congr fun z _ => by
      simp only [Pi.pow_apply, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]; congr 1
      rw [Rat.cast_nnratCast, NNRat.cast_def]; push_cast; field_simp⟩
  obtain ⟨_, a, p, h⟩ := h
  exact ⟨_, key a, fun z => NNReal.rpow_pos (p z), semiOn_congr (key h) fun _ _ => NNReal.mul_rpow⟩

theorem dom (h : Ratio R ρ) : Dom R ρ 1 := by
  obtain ⟨_, a, p, h⟩ := h
  simpa using ((Dom.of_le fun z => le_refl (ρ z)).mul (one_dom a p)).trans (dom_one h)

end Ratio

theorem Ratio.of_isTrop (h : IsTrop f) (R) : Ratio R fun z => (ℓ : ℝ≥0) ^ f z := by
  obtain ⟨F, p, e⟩ := h R
  refine .congr (ρ := fun z => (ℓ : ℝ≥0) ^ F z) ?_ fun z m => by rw [e m]
  clear e
  induction p with
  | unit u => obtain ⟨u, a, rfl⟩ := u; exact (Ratio.of_nef a.1.nefOn).congr fun z _ => (SteinbergRankThree.Bundles.rpow_logNorm (a.ne_zero z)).symm
  | sub _ _ a b => exact (a.mul (b.inv fun _ => NNReal.rpow_pos ell_pos)).congr fun z _ => (NNReal.rpow_sub ell_pos.ne' ..).symm
  | sup _ _ a b => exact (a.sup b).congr fun z _ => ell_rpow_strictMono.monotone.map_max.symm

theorem Ratio.of_nat_mul {k : ℕ} (p : k ≠ 0) (h : IsTrop fun z => k * f z) (R) : Ratio R fun z => (ℓ : ℝ≥0) ^ f z :=
  ((Ratio.of_isTrop h R).rpow (c := (k : ℚ)⁻¹) (by positivity)).congr fun z _ => by
    rw [← NNReal.rpow_mul]; congr 1; push_cast; field_simp

variable {Γ H : Type} [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H] [IsLamination P Γ H] [SteinbergRankThree.LeafAction P Γ]
  {p : Polarisation P Γ} {𝓛 : AddSubmonoid (Line P Γ H)} {E π : Line P Γ H} {C : ℝ≥0}

theorem exists_denominator (p : Polarisation P Γ) {ρ : H → P → ℝ≥0} (keeps : ∀ (γ : Γ) g z, ‖E.factor γ z‖₊ * ρ (γ⁻¹ • g) (γ⁻¹ • z) = ρ g z)
    (step : ∀ R, IsStep fun g (z : region P R) => ρ g z) (ratio : ∀ g R, Ratio R (ρ g)) (le : ∀ g z, ρ g z ≤ E.ω g z)
    (ge : ∀ g z, E.ω g z ≤ C * ρ g z) : ∃ (ν : Line P Γ H) (k : ℕ), (k • Line.polar H p).Below ν ∧ ∀ g, IsSemiample (ρ g * ν.ω g) := by
  lamination_instances P Γ H
  obtain ⟨W, R, cpt, cover⟩ := SteinbergRankThree.Bundles.exists_bounded P Γ H
  obtain ⟨S⟩ : Nonempty (SemiampleCutoffUnit p R) := inferInstance
  obtain ⟨N, Z, -, all, hZ⟩ := SteinbergRankThree.Bundles.exists_fine_partition ((SteinbergRankThree.Bundles.fine_alone P Γ H S.near).and (step S.far).fine) cpt .rfl cpt.measurableSet
  let Good (k : ℕ) (ν : Line P Γ H) := (k • Line.polar H p).Below ν ∧ ∀ g, IsSemiample fun z => E.ω g z * p.ω z ^ k ⊔ ρ g z * ν.ω g z
  have key (j) : ∀ᶠ k in atTop, ∃ ν, Good (2 * k) ν ∧ ∀ g ∈ Z j, ∀ z ∈ region P R, C * p.ω z ^ (2 * k) ≤ ν.ω g z := by
    obtain ⟨meas, ⟨g₀, m₀⟩, alone, same⟩ := hZ j
    have s : Small P Γ S.near (Z j) := ⟨meas, cpt.closure_of_subset (all ▸ Set.subset_iUnion _ j), alone⟩
    replace same {g} (a : g ∈ Z j) {z} (b : z ∈ region P S.far) : ρ g₀ z = ρ g z := congrFun (same g₀ m₀ g a) ⟨z, b⟩
    obtain ⟨κ, a, pos, b⟩ := ratio g₀ S.far
    obtain ⟨A, up⟩ := dom_one a
    obtain ⟨B, lo⟩ := one_dom a pos
    filter_upwards [S.exists_isPatch (ν := 0) (C := A) s a fun _ _ => up, eventually_le_ell_pow (C * B),
      S.exists_isPatch (ν := E) (C := A) s b fun g x z y => by grw [Pi.mul_apply, same x y, le, up z y]; simp [mul_comm]] with k ⟨ν, u, _⟩ c ⟨μ, v, _⟩
    rw [zero_add] at u
    refine ⟨ν, ⟨u.below, fun g => ?_⟩, fun g x z y => ?_⟩
    · convert μ.nef g using 2 with z
      have e (g z T) : E.ω g z * p.ω z ^ (2 * k) ⊔ ρ g z * (p.ω z ^ (2 * k) ⊔ T) = E.ω g z * p.ω z ^ (2 * k) ⊔ ρ g z * T := by
        rw [mul_max, ← sup_assoc, sup_eq_left.2 (mul_le_mul_left (le g z) _)]
      by_cases! f : ∀ γ : Γ, γ • g ∈ Z j → γ • z ∉ region P S.near
      · simpa [u.far f, v.far f] using e g z 0
      obtain ⟨γ, x, y⟩ := f
      rw [← μ.keeps γ⁻¹, ← ν.keeps γ⁻¹, ← keeps γ⁻¹, ← E.keeps γ⁻¹, ← p.keeps γ⁻¹, inv_inv, u.near _ x _ y, v.near _ x _ y, u.factor, v.factor]
      simp only [Line.add_ω, Line.nsmul_ω, Line.polar_ω, Pi.mul_apply, same x (region_mono S.near_le y), mul_assoc (ρ _ _), Line.add_factor,
        Line.nsmul_factor, Line.polar_factor, nnnorm_mul, nnnorm_pow]
      rw [← e, mul_max (_ * _ ^ _)]; congr 1 <;> ring
    · rw [u.near g x z (region_mono S.le y)]
      refine le_sup_of_le_right ?_
      grw [← S.le_pow y c]
      exact (le_mul_of_one_le_left' (lo z (region_mono (S.le.trans S.near_le) y))).trans_eq (by ring)
  obtain ⟨k, key⟩ := (eventually_all.2 key).exists
  choose ν good large using key
  generalize 2 * k = k at *
  have join (s : Finset (Fin N)) : ∃ ξ, Good k ξ ∧ ∀ j ∈ s, ∀ g z, (ν j).ω g z ≤ ξ.ω g z := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, ⟨.rfl, fun g => by convert (E + k • Line.polar H p).nef g using 2 with z; simpa using le g z⟩, by simp⟩
    | cons j s _ ih =>
      obtain ⟨ξ, ⟨b, h⟩, l⟩ := ih
      refine ⟨ξ.sup (ν j) (b.factor.symm.trans (good j).1.factor), ⟨b.trans (.of_le rfl fun _ _ => le_sup_left), fun g => ?_⟩,
        (Finset.forall_mem_cons ..).2 ⟨fun _ _ => le_sup_right, fun j m g z => le_sup_of_le_left (l j m g z)⟩⟩
      convert (h g).sup ((good j).2 g) using 2 with z
      simp only [Line.sup_ω, mul_max, Pi.sup_apply]; exact sup_sup_distrib_left ..
  obtain ⟨ξ, ⟨b, h⟩, l⟩ := join .univ
  refine ⟨ξ, k, b, fun g => ?_⟩
  convert h g using 2 with z
  obtain ⟨γ, x, y⟩ := cover g z
  obtain ⟨j, x⟩ := Set.mem_iUnion.1 (all ▸ x)
  have := le_of_smul (γ := γ) (a := C) (b := 1) (g := g) (z := z) b.factor (by simpa using (large j _ x _ y).trans (l j (by simp) ..))
  rw [one_mul, Line.nsmul_ω, Line.polar_ω] at this
  exact (sup_eq_right.2 (by grw [ge, Pi.mul_apply, ← this]; exact le_of_eq (by ring))).symm

theorem exists_ratio (cl : Closed 𝓛 p) (a : E ∈ 𝓛) (b : π ∈ 𝓛) (fac : E.factor = π.factor) (pos : ∀ g z, 0 < π.ω g z) {τ : H → P → ℝ≥0}
    (inv : ∀ (γ : Γ) g z, τ (γ • g) (γ • z) = τ g z) (step : ∀ R, IsStep fun g (z : region P R) => τ g z) (ratio : ∀ g R, Ratio R (τ g))
    (le : ∀ g z, τ g z * π.ω g z ≤ C * E.ω g z) (ge : ∀ g z, E.ω g z ≤ C * (τ g z * π.ω g z)) :
    ∃ μ ∈ 𝓛, ∃ ν ∈ 𝓛, Line.Like (μ + π) (E + ν) ∧ (∀ g z, 0 < ν.ω g z) ∧ ∀ g z, μ.ω g z = τ g z * ν.ω g z := by
  obtain ⟨c, big⟩ := (eventually_le_ell_pow C).exists
  obtain ⟨ν, k, below, nef⟩ := exists_denominator p (E := .const P Γ H c + E) (C := ℓ ^ c * C) (ρ := fun g z => τ g z * π.ω g z)
    (fun γ g z => by simp [inv, fac, mul_left_comm _ (τ g z), π.keeps]) (fun R => (step R).map₂ (π.step R) (· * ·))
    (fun g R => (ratio g R).mul ⟨1, NefOn.one.semiOn, by simp, by rw [mul_one]; exact π.nef g R⟩) (fun g z => by grw [le, big]; simp)
    fun g z => by grw [Line.add_ω, ge]; simp [mul_assoc]
  let μ : Line P Γ H := { π + ν with
    ω g z := τ g z * (π + ν).ω g z
    keeps γ g z := by rw [mul_left_comm, (π + ν).keeps, inv]
    step R := (step R).map₂ ((π + ν).step R) (· * ·)
    nef g := by convert nef g using 2; exact (mul_assoc ..).symm }
  have l : Line.Like μ (E + ν) := by
    have e : μ.factor = (E + ν).factor := by ext; simp [μ, fac]
    refine ⟨⟨e, C, fun g z => ?_⟩, e.symm, C, fun g z => ?_⟩ <;> simp only [μ, Line.add_ω, ← mul_assoc] <;> gcongr ?_ * _
    exacts [le g z, (ge g z).trans (mul_assoc ..).ge]
  have m := cl.below below (nsmul_mem cl.polar k)
  refine ⟨μ, cl.below l.2 (add_mem a m), π + ν, add_mem b m, ?_, fun g z => mul_pos (pos g z) ?_, fun _ _ => rfl⟩
  · rw [add_comm π, ← add_assoc]; exact Line.Like.add l (Line.Like.refl π)
  · exact pos_of_mul_pos_right (lt_of_lt_of_le (by simpa using pow_pos (p.pos z) k) (below.le.choose_spec g z)) zero_le

theorem pos_of_below {μ ν : Line P Γ H} (h : μ.Below ν) {g z} (p : 0 < μ.ω g z) : 0 < ν.ω g z :=
  pos_of_mul_pos_right (p.trans_le (h.le.choose_spec g z)) zero_le

theorem exists_of_comparable (cl : Closed 𝓛 p) (R) : ∀ᶠ R' in atTop, ∀ E ∈ 𝓛, ∀ {Z τ C}, Small P Γ R' Z → SemiOn R' τ →
    (∀ g ∈ Z, ∀ z ∈ region P R', τ z ≤ C * E.ω g z ∧ E.ω g z ≤ C * τ z) → ∃ μ ∈ 𝓛, ∃ ν ∈ 𝓛,
      Line.Like μ (E + ν) ∧ (∀ g z, 0 < ν.ω g z) ∧ ∀ g ∈ Z, ∀ z ∈ region P R, μ.ω g z = τ z * ν.ω g z := by
  obtain ⟨θ, -, h⟩ := exists_like (H := H) p R
  filter_upwards [h] with R' h E e Z τ C s n l
  obtain ⟨m, ⟨μ, a, x⟩, ν, b, y⟩ := ((h s n l).and (h (ν := 0) (C := 1) s NefOn.one.semiOn (by simp))).exists
  rw [zero_add] at b
  have k := nsmul_mem cl.polar (2 * m)
  exact ⟨μ, cl.below a.2 (add_mem e k), ν, cl.below b.2 k, Line.Like.trans a (Line.Like.add (Line.Like.refl E) (Line.Like.symm b)),
    fun g z => pos_of_below b.2 (by rw [Line.nsmul_ω]; exact pow_pos (p.pos z) _), by simp +contextual only [x, y]; simp⟩

end SteinbergForms.Minors
