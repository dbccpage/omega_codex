import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.DominantMonomials

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups
open scoped Matrix

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G)
  {k : Fin 2} {o i : Fin n} {b b' : SL(n, ℚ_[ℓ])} {r r' : Fin 2 → Fin n → ℝ} {D : Divisor n} {N : K.Mod (Fin (Y.dim D))} {L : ℕ} {a : ℚ_[ℓ]} {ε : ℝ}

def shear (k : Fin 2) (h : o ≠ i) (a : ℚ_[ℓ]) : SL(n, ℚ_[ℓ]) := if k = 0 then .transvection h a else .transvection h.symm (-a)

theorem transvection_mul_neg (h : o ≠ i) (a : ℚ_[ℓ]) : (.transvection h a * .transvection h (-a) : SL(n, ℚ_[ℓ])) = 1 :=
  Subtype.ext ((Matrix.transvection_mul_transvection_same _ _ h ..).trans (by simp))

theorem shear_mul_neg (k) (h : o ≠ i) (a) : shear k h a * shear k h (-a) = 1 := by
  unfold shear; split <;> apply transvection_mul_neg

theorem mat_shear (k k') (h : o ≠ i) (a) : Wall.mat k' (shear k h a) = 1 + if k' = k then .single o i a else .single i o (-a) := by
  have e {o i : Fin n} (h : o ≠ i) (a : ℚ_[ℓ]) : Wall.mat 1 (.transvection h a) = 1 + .single i o (-a) := by
    change (_⁻¹ : SL(n, ℚ_[ℓ])).1ᵀ = _
    rw [inv_eq_of_mul_eq_one_right (transvection_mul_neg h a)]
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
  fin_cases k <;> fin_cases k' <;> first | rfl | simp [shear, e]

theorem shear_mem (k) (h : o ≠ i) (L) : shear k h (ℓ ^ L) ∈ near n L := fun k' u w => by
  rw [mat_shear, add_sub_cancel_left]
  split <;> rw [Matrix.single_apply] <;> split <;> simp

theorem le_shear (h : o ≠ i) (e : b' * shear k h a = b) (l : ‖a‖ ≤ (ℓ : ℝ) ^ (-L : ℤ)) (p : r k i ≤ r k o + L * T.size k)
    (q : ∀ k' ≠ k, r k' o ≤ r k' i + L * T.size k') : ToricMetricLe T b r b' r := by
  refine le_of_entries T _ e fun k' u w => ?_
  rw [mat_shear, Matrix.add_apply]
  obtain rfl | x := eq_or_ne w u
  · refine fun _ => ⟨0, ?_, by simp⟩
    split <;> rw [Matrix.single_apply, ite_eq_right (by grind)] <;> simp
  rw [Matrix.one_apply_ne x, zero_add]
  split <;> rw [Matrix.single_apply] <;> split <;> intro z
  exacts [⟨L, l, by simp_all⟩, (z rfl).elim, ⟨L, by rwa [norm_neg], by have := q k' ‹_›; simp_all⟩, (z rfl).elim]

theorem ht_shear (b) (h : o ≠ i) (p : r k o + L * T.size k < r k i) :
    ht (T.vertex (b * shear k h (ℓ ^ L)) r) (b • .coord k i) ≤ r k o + L * T.size k := by
  by_contra! q
  obtain ⟨s, l, m⟩ := exists_between (lt_min p q)
  obtain ⟨p, q⟩ := le_min_iff.1 m.le
  have x := (above_iff _ (b * shear k h (ℓ ^ L)) i).2 (p.trans (ht_basis T _ r k i).ge)
  have y := (x.add T (((above_iff _ b i).2 q).smul T (c := -1) 0 (by simp) (by simp))).smul T (c := (ℓ ^ L)⁻¹) (-L) (by simp) le_rfl
  have e : ((ℓ : ℚ_[ℓ]) ^ L)⁻¹ • (Wall.mat k (b * shear k h (ℓ ^ L)) *ᵥ Pi.single i 1 + (-1 : ℚ_[ℓ]) • Wall.mat k b *ᵥ Pi.single i 1) =
      Wall.mat k (b * shear k h (ℓ ^ L)) *ᵥ Pi.single o 1 := by
    ext j; simp [mat_shear, mul_add, h, NeZero.ne ℓ, mul_comm _ ((ℓ : ℚ_[ℓ]) ^ L)]
  rw [e, above_iff, ht_basis] at y
  push_cast at y; linarith

def level (o : Fin 2 → Fin n) (u : Fin 2 → ℝ) (k : Fin 2) (i : Fin n) : ℝ := if i = o k then 0 else u k

omit [SteinbergRankThree.Datum] in
theorem level_add (o : Fin 2 → Fin n) (u k) (ε : ℝ) : level o (u + Pi.single k ε) = level o u + ε • ray k {o k}ᶜ := by
  ext k' i
  obtain rfl | e := eq_or_ne k' k <;> by_cases i = o k' <;> simp [level, ray, *]

omit [SteinbergRankThree.Datum] in
@[simp] theorem level_zero (o : Fin 2 → Fin n) : level o 0 = 0 := by ext; simp [level]

namespace IsVal
variable {T} {φ : SL(n, ℚ_[ℓ]) → (Fin 2 → Fin n → ℝ) → ℝ} (V : IsVal T N φ) {H : Submonoid SL(n, ℚ_[ℓ])}
include V

theorem le (b r) : N ≤ twist (φ b r) ((T.vertex b r).lattice D) := (V ..).2 le_rfl

variable [n.AtLeastTwo]

theorem mono (h : ToricMetricLe T b r b' r') : φ b r ≤ φ b' r' := (V ..).1 ((V.le b r).trans (twist_le_twist le_rfl (h.lattice D)))

theorem lipschitz (b) (J : Finset (Fin n)) (p : 0 ≤ ε) (e : r' = r + ε • ray k J) : φ b r' ≤ φ b r + deg D k * ε := by
  have := (V.le b r').trans (twist_le_twist le_rfl (Flags.lipschitz T b D J p e))
  rw [twist_twist, V] at this
  linarith

theorem step (b) (h : o ≠ i) (p : r k i = r k o + L * T.size k) (q : ∀ k' ≠ k, r k' o ≤ r k' i + L * T.size k') :
    min (φ b (r + T.size k • ray k {i})) (φ (b * shear k h (ℓ ^ L)) (r + T.size k • ray k {i})) ≤ φ b r + 2 / 3 * (φ b r - φ b (r + (-T.size k) • ray k {i})) := by
  have z := T.size_pos k
  have up (b) {u w : ℝ} (l : u ≤ w) : ToricMetricLe T b (r + u • ray k {i}) b (r + w • ray k {i}) := le_of_le T b fun _ _ => by
    simp only [Pi.add_apply, Pi.smul_apply, ray]; split <;> simp [l]
  have same {b b' a} {u : ℝ} (e : b' * shear k h a = b) (l : ‖a‖ ≤ (ℓ : ℝ) ^ (-L : ℤ)) (m : u ≤ 0) : ToricMetricLe T b (r + u • ray k {i}) b' (r + u • ray k {i}) :=
    le_shear T h e l (by simpa [ray, h, p]) fun k' e => by simpa [ray, e] using q k' e
  rw [show φ b r = φ b (r + (0 : ℝ) • ray k {i}) by simp]
  set c := φ b (r + (0 : ℝ) • ray k {i})
  obtain ⟨A, hA⟩ : ∃ A, min (φ b (r + T.size k • ray k {i})) (φ (b * shear k h (ℓ ^ L)) (r + T.size k • ray k {i})) = c + A := ⟨_, (add_sub_cancel ..).symm⟩
  obtain ⟨B, hB⟩ : ∃ B, φ b (r + (-T.size k) • ray k {i}) = c - B := ⟨_, (sub_sub_cancel ..).symm⟩
  have B0 : 0 ≤ B := by linarith [V.mono (up b (neg_nonpos.2 z.le))]
  by_contra! AB
  have A0 : 0 < A := by linarith
  obtain ⟨τ, small, τ0, τ1⟩ := ((((continuous_id.mul continuous_const).const_mul (deg D k)).tendsto' 0 0 (by simp)).eventually_le_const
    (by positivity : 0 < A / 4) |>.filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) :
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), deg D k * (τ * T.size k) ≤ A / 4 ∧ _).exists
  change deg D k * (τ * T.size k) ≤ _ at small
  have τz := mul_pos τ0 z
  let X := twist (c + A / 4) ((T.vertex b (r + (0 : ℝ) • ray k {i})).lattice D)
  have inner : N ⊔ X ≤ twist (c + τ * A) ((T.vertex (b * shear k h (ℓ ^ L)) (r + (τ * T.size k) • ray k {i})).lattice D) :=
    have l := (same (b := b) (b' := b * shear k h (ℓ ^ L)) (a := -ℓ ^ L) (by simp [mul_assoc, shear_mul_neg]) (by simp) le_rfl)
    sup_le (le_twist_between T (t := τ) _ _ ((V ..).2 (hA.ge.trans (min_le_right ..))) ((V _ _ c).2 (V.mono l)) ⟨τ0.le, by linarith⟩)
      (twist_le_twist (by nlinarith) ((l.lattice D).trans ((up _ τz.le).lattice D)))
  have outer : N ⊔ X ≤ twist (c - τ * B) ((T.vertex b (r + (-(τ * T.size k)) • ray k {i})).lattice D) := by
    refine sup_le (le_twist_between T (t := τ) _ _ ((V ..).2 hB.ge) ((V b _ c).2 le_rfl) ⟨τ0.le, by linarith⟩) ?_
    refine (twist_le_twist le_rfl (Flags.lipschitz T (k := k) (r := r + (-(τ * T.size k)) • ray k {i}) b D {i} τz.le (by module))).trans ?_
    rw [twist_twist]
    exact twist_le_twist (by nlinarith) le_rfl
  obtain ⟨s, s0, e⟩ : ∃ s > 0, s * T.size k = A / 2 := ⟨A / 2 / T.size k, by positivity, by field_simp⟩
  have E : 0 ≤ Finsupp.single (b • Wall.coord k i) s := Finsupp.single_nonneg.2 s0.le
  have div : N ≤ X ⊔ sub (Y.part D (.single (b • .coord k i) s)) := by
    refine ((V ..).2 (hA.ge.trans (min_le_left ..))).trans ((twist_le_twist le_rfl (le_parts T b r k D {i} z.le s0.le (half_pos s0))).trans ?_)
    rw [Hom.map_sup, twist_sub, twist_twist, Finset.sup_singleton, sup_comm]
    exact sup_le_sup_right (twist_le_twist (by simp; linarith) (by simp)) _
  have unit := ht_shear T (r := r + (τ * T.size k) • ray k {i}) (k := k) (L := L) b h (by simpa [ray, h, p] using τz)
  have mid := le_twist_between T (t := 1 / 2) (c + τ * (3 * A - 2 * B) / 4 - s * r k i) 0 (quot_le _ E inner) ((quot_le _ E outer).trans (twist_le_twist le_rfl
    ((same (b' := b * shear k h (ℓ ^ L)) (a := -ℓ ^ L) (by simp [mul_assoc, shear_mul_neg]) (by simp) (neg_nonpos.2 τz.le)).lattice _))) (by norm_num) (by ring) (by
      simp only [height_single, ht_basis, Pi.add_apply, Pi.smul_apply, show ray k {i} k i = 1 by simp [ray], show ray k {i} k o = 0 by simp [ray, h], smul_eq_mul] at unit ⊢
      nlinarith [mul_le_mul_of_nonneg_left unit s0.le, congr(τ * $e), congr(s * $p)])
  have last := act_mono (Y.act _ D 1) (mid.trans (twist_le_twist le_rfl ((same (b' := b) rfl (by simp) le_rfl).lattice _)))
  rw [show s * r k i = (T.vertex b (r + (0 : ℝ) • ray k {i})).height (.single (b • .coord k i) s) by simp [height_single], ← quot_lattice _ E, act_quot E, act_quot E] at last
  have := (sup_inf_assoc_of_le _ (le_sup_right : X ≤ N ⊔ X) ▸ le_inf div le_sup_left).trans (sup_le_sup_left (last.trans inf_le_right) X)
  have := (V ..).1 (this.trans (sup_le (twist_le_twist (min_le_left ..) le_rfl) (twist_le_twist (min_le_right ..) le_rfl)))
  exact this.not_gt (lt_min (by linarith) (by nlinarith))

theorem line (h : o ≠ i) (m : ℕ) (b) (s : ∀ j ≥ L, shear k h (ℓ ^ j) ∈ H) (p : r k i = r k o + L * T.size k) (q : ∀ k' ≠ k, r k' o ≤ r k' i + L * T.size k') :
    ∃ g ∈ H, φ (b * g) (r + (m * T.size k) • ray k {i}) ≤ φ b r + 2 * (φ b r - φ b (r + (-T.size k) • ray k {i})) := by
  induction m generalizing b r L with
  | zero =>
    refine ⟨1, H.one_mem, ?_⟩
    have := V.mono (le_of_le T b (r := r + (-T.size k) • ray k {i}) (r' := r) fun _ _ => by
      simp only [Pi.add_apply, Pi.smul_apply, ray]; split <;> simp [(T.size_pos k).le])
    simpa using this
  | succ m ih =>
    obtain ⟨g, u, x, y⟩ : ∃ g ∈ H, φ b r ≤ φ (b * g) r ∧ φ (b * g) (r + T.size k • ray k {i}) ≤ φ b r + 2 / 3 * (φ b r - φ b (r + (-T.size k) • ray k {i})) := by
      obtain l | l := min_le_iff.1 (V.step b h p q)
      · exact ⟨1, H.one_mem, by simp, by rwa [mul_one]⟩
      · exact ⟨_, s L le_rfl, V.mono (le_shear T h (a := -ℓ ^ L) (by simp [mul_assoc, shear_mul_neg]) (by simp) p.le q), l⟩
    obtain ⟨g', u', l⟩ := ih (r := r + T.size k • ray k {i}) (L := L + 1) (b * g) (fun j _ => s j (by omega)) (by simp [ray, h, p]; ring)
      fun k' e => by simp [ray, e]; linarith [q k' e, T.size_pos k']
    rw [show r + T.size k • ray k {i} + (-T.size k) • ray k {i} = r by module, add_assoc, ← add_smul, mul_assoc] at l
    exact ⟨_, H.mul_mem u u', by rw [Nat.cast_succ, add_one_mul, add_comm (_ * _)]; linarith⟩

theorem side (o : Fin 2 → Fin n) {u : Fin 2 → ℝ} (m : ℕ) (b) (s : ∀ i (h : o k ≠ i), ∀ j ≥ L, shear k h (ℓ ^ j) ∈ H) (z : 0 ≤ u) (p : u k = L * T.size k)
    (q : ∀ k' ≠ k, level o u k' (o k) ≤ L * T.size k') :
    ∃ g ∈ H, φ (b * g) (level o (u + Pi.single k (m * T.size k))) ≤ φ b (level o u) + (n - 1) * (2 * (deg D k * T.size k)) := by
  suffices ∀ J : Finset (Fin n), o k ∉ J → ∃ g ∈ H, φ (b * g) (level o u + (m * T.size k) • ray k J) ≤ φ b (level o u) + J.card * (2 * (deg D k * T.size k)) by
    simpa [level_add, Finset.card_compl, Nat.cast_sub NeZero.one_le] using this {o k}ᶜ (by simp)
  intro J j
  induction J using Finset.induction with
  | empty => exact ⟨1, H.one_mem, by simp [show ray k (∅ : Finset (Fin n)) = 0 by ext; simp [ray]]⟩
  | insert i J x ih =>
    rw [Finset.mem_insert, not_or] at j
    obtain ⟨g, h, l⟩ := ih j.2
    obtain ⟨g', h', l'⟩ := V.line (r := level o u + (m * T.size k) • ray k J) j.1 m (b * g) (s i _) (by simp [level, ray, x, j.2, Ne.symm j.1, p]) fun k' e => by
      simpa [ray, e] using (q k' e).trans (le_add_of_nonneg_left (show 0 ≤ level o u k' i from ite_nonneg le_rfl (z k')))
    have := V.lipschitz (k := k) (r' := level o u + (m * T.size k) • ray k J) (r := level o u + (m * T.size k) • ray k J + (-T.size k) • ray k {i}) (b * g) {i}
      (T.size_pos k).le (by module)
    refine ⟨_, H.mul_mem h h', ?_⟩
    rw [show ray k (insert i J) = ray k J + ray k {i} by ext k' w; by_cases w = i <;> simp [ray, *], smul_add, ← add_assoc, ← mul_assoc b, Finset.card_insert_of_notMem x]
    push_cast; linarith

end IsVal
end SteinbergForms.Cover.Flags
