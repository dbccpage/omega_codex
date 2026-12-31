import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LineIntegrals

noncomputable section
namespace RankTwoForms.Congruence.Rows
open Lattices Filter Topology MeasureTheory Finset

variable {p : RayPrime} {j : ℕ} {R ε : ℝ} {Λ : Lat}

theorem card_class (r : 1 ≤ R) (w : IntMat) {S : Set (Fin 2 → FldInt)} {P : IntMat → Prop} [DecidablePred P] (h : ∀ δ, P (w * δ) ↔ δ ∈ IntMat.even ∧ (δ · 1) ∈ S) :
    #{g ∈ line R Λ | P (coord g)} = (primitive ∩ (S ∩ grid (basis Λ * ofInt w) 0 R)).ncard := by
  have e {g : G} (k : g = Λ) (n : w⁻¹ * coord g ∈ IntMat.even) : vec (basis Λ * ofInt w) ((w⁻¹ * coord g) · 1) = mark g := by
    rw [← mark_mul_even _ n, ← k]; simp [mul_assoc]
  have B := bijOn_mark R Λ
  replace h γ := mul_inv_cancel_left w γ ▸ h (w⁻¹ * γ)
  simp only [← Set.ncard_coe_finset, coe_filter, mem_line, h, mul_inv_cancel_left]
  refine Set.BijOn.ncard_eq (f := fun g i => (w⁻¹ * coord g) i 1) ⟨fun g ⟨m, n, k⟩ => ⟨mem_primitive.2 ⟨_, n, rfl⟩, k,
    Set.mem_preimage.2 (e m.2 n ▸ ((mem_markBall r).1 m.1.1).2)⟩, fun g x h y k => B.injOn x.1 y.1 (e x.1.2 x.2.1 ▸ e y.1.2 y.2.1 ▸ congrArg _ k), fun v ⟨x, y, z⟩ => ?_⟩
  obtain ⟨δ, n, rfl⟩ := mem_primitive.1 x
  obtain ⟨g, ⟨m, rfl⟩, k⟩ := B.surjOn (a := mark (basis Λ * ofInt (w * δ))) ⟨⟨_, (mk_mul_ofInt ..).trans (mk_basis _), rfl⟩,
    (mem_markBall r).2 ⟨mark_ne_zero _, by rwa [map_mul, ← mul_assoc, mark_mul_even _ n]⟩⟩
  obtain ⟨a, k⟩ := (mark_eq_iff _).1 (k.symm.trans (congrArg _ (basis_mul_coord g).symm))
  have : ((w⁻¹ * coord g) · 1) = (δ · 1) := by simp [← k, mul_assoc, Matrix.mul_apply]
  exact ⟨g, ⟨⟨m, rfl⟩, by simp [← k, mul_assoc, IntMat.mul_mem_even, n], this ▸ y⟩, this⟩

abbrev longLines (s : ℝ) : Filter (ℝ × Lat) := atTop ×ˢ 𝓟 {Λ | altitude Λ ≤ s}

theorem tendsto_coset (N) [NeZero N] (s : ℝ) (w : IntMat) {u} (m : u ∈ primitive) (P : IntMat → Prop) [DecidablePred P]
    (e : ∀ δ, P (w * δ) ↔ δ ∈ IntMat.even ∧ (δ · 1) ∈ residue N u) :
    Tendsto (fun z : ℝ × Lat => #{g ∈ line z.1 z.2 | P (coord g)} / z.1 ^ (2 * fldDeg)) (longLines s) (𝓝 (density N)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z => eventually_prod_principal_iff.2 ?_
  filter_upwards [card_primitive N (s * size (ofInt w)) z, eventually_ge_atTop 1] with R h r Λ l
  rw [card_class r w e]; exact h _ ((size_mul_le ..).trans (mul_le_mul_of_nonneg_right l (size_pos _).le)) u m
theorem tendsto_class (N) [NeZero N] (s : ℝ) {u v} (a : u ∈ primitive) (b : v ∈ primitive) (P : IntMat → Prop) [DecidablePred P]
    (e : ∀ δ ∈ IntMat.even, P δ ↔ (δ · 1) ∈ residue N u) (o : ∀ δ ∈ IntMat.even, P (.fricke * δ) ↔ (δ · 1) ∈ residue N v) :
    Tendsto (fun z : ℝ × Lat => #{g ∈ line z.1 z.2 | P (coord g)} / z.1 ^ (2 * fldDeg)) (longLines s) (𝓝 (2 * density N)) := by
  classical
  refine two_mul (density N) ▸ ((tendsto_coset N s 1 a (fun δ => P δ ∧ δ ∈ IntMat.even) (by simp only [one_mul]; grind)).add
    (tendsto_coset N s .fricke b (fun δ => P δ ∧ δ ∉ IntMat.even) (by simp only [IntMat.mul_mem_even, IntMat.fricke_notMem_even]; grind))).congr fun z => ?_
  rw [← add_div, ← Nat.cast_add, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
theorem tendsto_line (s : ℝ) : Tendsto (fun z : ℝ × Lat => #(line z.1 z.2) / z.1 ^ (2 * fldDeg)) (longLines s) (𝓝 (ballVol / (covol Γ).toReal)) := by
  have : NeZero (⊤ : Ideal FldInt) := ⟨by simp⟩
  have m : 1 ∈ primitive := isCoprime_one_right
  convert tendsto_class ⊤ s m m (fun _ => True) (by simp [residue]) (by simp [residue]) using 2
  · simp
  · simp [density, Γm, gamma_top, covol_map, IntMat.index_even]; ring
theorem eventually_card_line (s n : ℝ) : ∀ᶠ R in atTop, ∀ Λ, altitude Λ ≤ s → n ≤ #(line R Λ) := by
  filter_upwards [eventually_prod_principal_iff.1 (((tendsto_line s).pos_mul_atTop (div_pos ballVol_pos (covol_pos Γ))
    ((tendsto_pow_atTop (n := 2 * fldDeg) (by simp [fldDeg_pos.ne'])).comp tendsto_fst)).eventually_ge_atTop n), eventually_ne_atTop 0] with R h r
  simpa [r] using h
theorem tendsto_card_line (Λ) : Tendsto (fun R => pointMass R * #(line R Λ)) atTop (𝓝 1) := by
  have := ballVol_pos; have := covol_pos Γ
  convert ((tendsto_line (altitude Λ)).comp (f := (·, Λ)) (tendsto_id.prodMk (by simp))).const_mul ((covol Γ).toReal / ballVol) using 2
  · simp [pointMass]; ring
  · field_simp

theorem isUnit_cast_iff {a} : IsUnit (p.residuePow (j + 1) a) ↔ a ∉ p.asIdeal := ⟨fun u m => by
  have : Fact (1 < p.1 ^ (j + 1)) := ⟨Nat.one_lt_pow j.succ_ne_zero p.2.one_lt⟩
  exact (u.pow (j + 1)).ne_zero (by simpa using p.mem_ideal_pow.1 (Ideal.pow_mem_pow m (j + 1))), p.isUnit_residuePow⟩

variable (p j) in
def markClass (γ : IntMat) : ZMod (p.1 ^ (j + 1)) × ZMod (p.1 ^ (j + 1)) := (p.residuePow _ (γ 0 1), p.residuePow _ (γ 1 1))
open Classical in
variable (p j) in
def primitives : Finset (ZMod (p.1 ^ j) × ZMod (p.1 ^ j)) := {u | IsUnit u.1 ∨ IsUnit u.2}
theorem mem_primitives_pow {u} : u ∈ primitives p j ↔ IsUnit u.1 ∨ IsUnit u.2 := by simp [primitives]
theorem markClass_mem (γ) : markClass p j γ ∈ primitives p (j + 1) := by
  simp only [mem_primitives_pow, markClass, isUnit_cast_iff, ← not_and_or]
  exact fun m => p.mu_notMem (Ideal.mem_of_dvd _ γ.det_dvd (γ.det_eq ▸ sub_mem (Ideal.mul_mem_left _ _ m.2) (Ideal.mul_mem_right _ _ m.1)))
theorem exists_primitive {x y : ZMod (p.1 ^ j)} (h : IsUnit x ∨ IsUnit y) :
    ∃ u ∈ primitive, ∀ v, v ∈ residue (p.asIdeal ^ j) u ↔ p.residuePow j (v 0) = x ∧ p.residuePow j (v 1) = y := by
  suffices ∃ a b, IsCoprime (auxMu * a) b ∧ p.residuePow j a = x ∧ p.residuePow j b = y from
    have ⟨a, b, c, x, y⟩ := this; ⟨![a, b], c, by simp [residue, p.mem_ideal_pow, sub_eq_zero, x, y]⟩
  have s := ZMod.ringHom_surjective (p.residuePow j)
  have m := p.isUnit_residuePow (k := j) p.mu_notMem
  have k {a} (u : IsUnit (p.residuePow j a)) z : ∃ b, IsCoprime a b ∧ p.residuePow j b = z :=
    have ⟨t, e⟩ := s.exists.1 (u.dvd (a := z - 1)); ⟨1 + a * t, ⟨-t, 1, by ring⟩, by simp [← e]⟩
  obtain u | u := h
  · obtain ⟨a, rfl⟩ := s x
    obtain ⟨b, c, e⟩ := k (a := auxMu * a) (map_mul (p.residuePow j) .. ▸ m.mul u) y
    exact ⟨a, b, c, rfl, e⟩
  · obtain ⟨b, c, rfl⟩ := k m y
    obtain ⟨a, d, e⟩ := k u x
    exact ⟨a, b, c.mul_left d.symm, e, rfl⟩

theorem tendsto_classes (s : ℝ) {U} (m : U ⊆ primitives p (j + 1)) : Tendsto (fun z : ℝ × Lat =>
    #{g ∈ line z.1 z.2 | markClass p j (coord g) ∈ U} / z.1 ^ (2 * fldDeg)) (longLines s) (𝓝 (#U * (2 * density (p.asIdeal ^ (j + 1))))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  simp only [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum, sum_div]
  refine tendsto_finsetSum _ fun ⟨x, y⟩ k => ?_
  have i := p.isUnit_residuePow (k := j + 1) p.mu_notMem
  obtain ⟨y, rfl⟩ := i.dvd (a := y)
  replace k := mem_primitives_pow.1 (m k)
  obtain ⟨u, a, e⟩ := exists_primitive k
  obtain ⟨v, b, o⟩ := exists_primitive (k.symm.imp isUnit_of_mul_isUnit_right .neg)
  exact tendsto_class _ s a b (markClass p j · = _) (by simp [e, markClass]) fun δ n => by
    simp [o, markClass, n, Matrix.mul_apply, Matrix.vecMul, dotProduct, i.mul_right_inj, neg_eq_iff_eq_neg, and_comm]
theorem eventually_share (s : ℝ) (e : 0 < ε) {U} (m : U ⊆ primitives p (j + 1)) : ∀ᶠ R in atTop, ∀ Λ, altitude Λ ≤ s →
    |(#{g ∈ line R Λ | markClass p j (coord g) ∈ U} / #(line R Λ) - #U / #(primitives p (j + 1)) : ℝ)| ≤ ε := by
  have d := (mul_pos two_pos (le_density (p.asIdeal ^ (j + 1)))).ne'
  filter_upwards [eventually_prod_principal_iff.1 (((tendsto_classes s m).div (tendsto_classes s subset_rfl)
    (mul_ne_zero (mod_cast card_ne_zero.2 ⟨_, markClass_mem 1⟩) d)).eventually (eventually_abs_sub_lt _ e)), eventually_gt_atTop 0] with R h r Λ l
  simpa only [Pi.div_apply, div_div_div_cancel_right₀ (pow_pos r _).ne', mul_div_mul_right _ _ d, markClass_mem, filter_true] using (h Λ l).le

theorem card_units_pow : (Fintype.card (ZMod (p.1 ^ (j + 1)))ˣ : ℝ) = p ^ j * (p - 1) := by
  simp [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ p.2, p.2.one_le]
theorem card_primitives : (#(primitives p (j + 1)) : ℝ) = (p ^ j) ^ 2 * (p - 1) * (p + 1) := by
  let V : Finset (ZMod (p.1 ^ (j + 1))) := univ.image Units.val
  rw [show primitives p (j + 1) = (Vᶜ ×ˢ Vᶜ)ᶜ by ext; simp only [mem_primitives_pow, mem_compl, mem_product, not_and_or, not_not]; simp [V, IsUnit],
    card_compl, Nat.cast_sub (card_le_univ _), card_product, Nat.cast_mul, card_compl, Nat.cast_sub (card_le_univ _),
    card_image_of_injective _ Units.val_injective, card_univ, card_units_pow]
  simp; ring

open Classical in
theorem eventually_slopes (s : ℝ) (e : 0 < ε) (T : Finset (ZMod (p.1 ^ (j + 1)))) : ∀ᶠ R in atTop, ∀ Λ, altitude Λ ≤ s →
    |(#{g ∈ line R Λ | coord g 1 1 ∉ p.asIdeal ∧ ∃ t ∈ T, t * p.residuePow _ (coord g 1 1) = p.residuePow _ (coord g 0 1)} / #(line R Λ) - #T / (p + 1) / p ^ j : ℝ)| ≤ ε := by
  convert eventually_share (p := p) (j := j) s e (U := (T ×ˢ univ).image fun z : _ × (ZMod (p.1 ^ (j + 1)))ˣ => (z.1 * z.2.1, z.2.1))
    (image_subset_iff.2 fun z _ => mem_primitives_pow.2 (.inr z.2.isUnit)) using 7 with R Λ
  · congr 3 with g
    simp only [← isUnit_cast_iff (j := j), IsUnit, mem_image, mem_product, mem_univ, markClass, Prod.exists]; grind
  · have := p.2.pos
    have : (p - 1 : ℝ) ≠ 0 := sub_ne_zero.2 (mod_cast p.2.ne_one)
    rw [card_image_of_injective _ fun z w => by simp +contextual [Prod.ext_iff, and_comm, Units.val_inj], card_product, card_univ, Nat.cast_mul,
      card_units_pow, card_primitives]
    field_simp

end RankTwoForms.Congruence.Rows
