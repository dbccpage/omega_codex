import Gln.GaussianModel.QuaternionForms.Stepanov.Ball
import Gln.GaussianModel.QuaternionForms.Stepanov.Vandermonde
import Gln.GaussianModel.QuaternionForms.Stepanov.GaussLattice
import Gln.GaussianModel.QuaternionForms.Stepanov.LinearAlgebra

noncomputable section
namespace QuaternionForms.Stepanov
open GaussianFoundations.Laurent Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [VComplete E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} {Δ : Disc S} {r s t w δ ε k : ℝ} {P β : Profile D} {e : Const F →ᵣ 𝒪 E} {x y : Point e} {j l : 𝒪 F}

theorem exists_lowest {R : Type} [NRing R] [HasConst R] (f : R) (p : 0 < k) (l : k ≤ 1) :
    ∃ u, IsPot univ u ∧ ∀ (q : Pt R) (s : ℝ), (s ≤ v (q f) → .ofReal s ≤ u q) ∧ (k ≤ rks s (q f) → u q ≤ .ofReal s) := by
  obtain ⟨b, e⟩ := Pt.exists_lowest f p.le l
  refine ⟨fun q => (ENNReal.ofReal k)⁻¹ * q.len b, (IsPot.len b).const_mul (by simpa), fun q s => ?_⟩
  have c : ∫⁻ r in Ioi 0, (Iio s).indicator (fun _ => .ofReal k) r = .ofReal k * .ofReal s := by simp [Iio_inter_Ioi]
  rw [← ENNReal.mul_le_iff_le_inv (by simpa) (by simp), ENNReal.inv_mul_le_iff (by simpa) (by simp), ← c, ← Pt.len_hom]
  refine ⟨fun h => setLIntegral_mono' measurableSet_Ioi fun r m => ?_, fun h => setLIntegral_mono' measurableSet_Ioi fun r m => ?_⟩ <;>
    rw [e q r m.out.le] <;> by_cases n : r < s
  · simp [n, rks_eq_zero_of_le h n, p.le]
  · simp [n]
  · simp [n, p.le]; linarith [le_min p.le (rks_nonneg r (q f))]
  · simp [n, h.trans (rks_mono _ (not_lt.1 n))]

theorem Whole.schwarz (h : Whole Δ r) (k : tsupport P ⊆ inertia D) (ps : 0 ≤ s)
    (H : ∀ ⦃E : Type⦄ [VField E] [VComplete E] ⦃e : Const F →ᵣ 𝒪 E⦄ (x y : Point e), y.depth = 1 →
      (∀ t : ℝ, .ofReal t ≤ Δ.G P x y → t ≤ v (x j * y l : E)) ∧ (.ofReal r ≤ Δ.overlap x y → s ≤ v (x j * y l : E)))
    (dx : x.depth = 1) (dy : y.depth = 1) (n : .ofReal r ≤ Δ.overlap x y) (g : .ofReal (r * P.mass + t) ≤ Δ.G P x y) : (s + t : ℝ) ≤ v (x j * y l : E) := by
  refine le_v_iff_rks.2 fun a o => by_contra fun z => ?_
  have sa : s ≤ a := le_of_not_gt fun o => z (rks_eq_zero_of_le ((H x y dy).2 n) o)
  have z := (rks_nonneg ..).lt_of_ne' z
  obtain ⟨b, ab, o⟩ := exists_between o
  obtain ⟨c, bc, o⟩ := exists_between o
  let V := Vars.tensor e
  let f := V.var () j * V.alg (y l)
  have dx := (depthAt_ground x).trans dx
  have dy := (depthAt_ground y).trans dy
  obtain ⟨u, i, w⟩ := exists_lowest f (half_pos z) (by linarith [rks_le_one a (x j * y l : E)])
  have H (q) (m : q ∈ V.space (.ground E)) := H ((V.var ()).map q.hom) ((V.old y).map q.hom) ((depthAt_of_mem_space m).trans dy)
  have ef (q : Pt _) : q f = q (V.var () j) * q (V.alg (y l)) := congrArg 𝒪.val (map_mul q.hom ..)
  have t := (continuous_mv (S := S) (point_mem (V := V) (dx.trans_ne one_ne_zero))).tendsto' 1 _ mv_one
  have pm := mul_nonneg h.pos.le P.mass_nonneg
  obtain ⟨Q, z, q, k'⟩ := ((Profile.thin_ne_zero 1).and ((Profile.thin_subset (t.eventually
    ((Pt.eventually_lt_rks (a := f) ab ((half_lt_self z).trans_eq (by rw [point_eq, Pt.rks_comap, Pt.ground, Pt.rks_pt]; simp [f]))).and
    (Δ.lowerSemicontinuous_greenAt (P := P) (V.var ()) (V.old y) _ (.ofReal (r * P.mass + (c - s)))
      (((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le (g.trans (pot_point_eq_GAt Δ (y := .ground E)).ge)))))).and
    (Profile.thin_subset (Scaled.Discrete.isOpen.mem_nhds (one_mem (inertia D)))))).exists
  have m := hasMass_pot_of_depthAt_ne_zero Δ (V := V) (P := P) (dy.trans_ne one_ne_zero)
  have i := (i.mono (subset_univ _)).min (m.isPot.add (.const (.ofReal s)))
  have := h.schwarz_mean (V := V) (u := fun q => min (u q) (pot Δ V P y q + ENNReal.ofReal s)) dy dx (by simpa) ⟨i,
    (lintegral_mono fun _ => min_le_right ..).trans_lt (by
      rw [lintegral_add_right _ measurable_const, lintegral_const]; exact ENNReal.add_lt_top.2 ⟨(Δ.integrable_of_hasMass m).lt_top, by finiteness⟩)⟩ k k'
    fun q m => le_min (ENNReal.le_of_forall_nnreal_lt fun t o => by simpa using (w q t).1 (ef q ▸ (H q m).1 t (by simpa [Δ.greenAt_eq_green_map] using o.le))) le_self_add
  have x₁ : .ofReal s ≤ ∫⁻ q, min (u q) (pot Δ V P y q + ENNReal.ofReal s) ∂omega Δ V (.ground E) y r := by
    have := isProbabilityMeasure_omega Δ (V := V) (dy.trans_ne one_ne_zero) h.pos
    exact le_trans (by simp) (lintegral_mono_ae (f := fun _ => .ofReal s) ((ae_cap Δ h.pos).mono fun q m =>
      le_min ((w q s).1 (ef q ▸ (H q m.1).2 (by simpa [Δ.greenAt_eq_green_map] using m.2.ge))) le_add_self))
  have q := Q.ae_pos.mono fun σ p => q (Q.mem_tsupport p)
  simp only [mem_ofPred, mv_point] at q
  have x₂ := lintegral_mono_ae (q.mono fun _ q => q.2.le)
  have x₃ := lintegral_mono_ae (q.mono fun σ q => (min_le_left _ (pot Δ V P y (V.point (.ground E) (S.move σ x)) + ENNReal.ofReal s)).trans 
    ((congrArg u mv_point).ge.trans ((w _ b).2 q.1.le)))
  grw [← x₁, ← x₂, x₃] at this
  simp only [lintegral_const, Q.measure_univ, ← mul_comm (ENNReal.ofReal Q.mass), ← mul_add] at this
  grw [ENNReal.mul_le_mul_iff_right (by simpa using z) (by simp), ← ENNReal.ofReal_mul h.pos.le, ← ENNReal.ofReal_add (p := b) (by linarith) pm,
    ← ENNReal.ofReal_add ps (by linarith), ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
  linarith

variable (Δ) in
abbrev flag (k : ℝ) : 𝒪 F := 1 - jet Δ (k • unit D)

theorem mass_le_one (h : P ≤ unit D) : P.mass ≤ 1 := (Profile.mass_mono h).trans mass_unit.le
theorem mass_smul_le (h : k ≤ 1) : (k • unit D).mass ≤ 1 := by simpa

variable (Δ) in
theorem exists_lattice (pw : 0 < w) (o : w ≤ 1) (pr : 0 ≤ r) (p : 0 < δ) : ∃ l, Gauss (flag Δ) w r δ l :=
  exists_gauss pw pr p (fun k m => by simp [rank_jet Δ (mass_smul_le (m.2.trans o)), m.1]) fun j k _ l m => by
    simp [sub_mul, mul_sub, jet_mul Δ (mass_smul_le (m.trans o)) (Profile.smul_mono l le_rfl)]

theorem Gauss.commute (g : Gauss (flag Δ) w r δ l) : jet Δ (w • unit D) * l = l * jet Δ (w • unit D) := by
  simpa [sub_mul, mul_sub] using g.left.trans g.right.symm

theorem Gauss.le_value (g : Gauss (flag Δ) w r δ l) (o : w ≤ 1) (m : k ∈ Icc 0 1) (b : β ≤ k • unit D) (pr : 0 ≤ r) (p : 0 ≤ t) (d : y.depth = .ofReal t)
    (n : .ofReal (t * r) ≤ Δ.overlap x y) : ((w - k) * (t * r) : ℝ) ≤ v (x (jet Δ β) * y l : E) := g.le_v d p fun j u => by
  have a := mass_smul_le (D := D) (u.2.trans o)
  refine covering Δ (y := y) (A := (j - k) • unit D) a ((Profile.mass_mono b).trans (mass_smul_le m.2)) (.mono (fun σ τ => ?_) b le_rfl le_rfl)
    (by rw [← map_mul]; simp [mul_sub, jet_idem Δ a]) ?_
  · by_cases h : pos σ = 0 <;> by_cases k : pos τ = 0 <;> simp [unit_apply, h, k, expo]
    grind
  · grw [Δ.G_smul, G_unit, ← n, ← ENNReal.ofReal_mul' (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)

variable (Δ) in
theorem eventually_values (pw : 0 < w) (o : w ≤ 1) (pr : 0 < r) (pt : 0 < t) (pε : 0 < ε) (pk : 0 < k) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ l, Gauss (flag Δ) w r δ l → ∀ β ≠ 0, β ≤ δ • unit D → ∃ m, ∀ ⦃E : Type⦄ [VField E] [VComplete E] ⦃e : Const F →ᵣ 𝒪 E⦄
      (y : Point e) (z : ℕ → Point e), y.depth = .ofReal t → (∀ i < m, .ofReal (t * r) ≤ Δ.overlap (z i) y) →
        (∀ i < m, ∀ j < i, ∀ P : Profile D, tsupport P ⊆ inertia D → Δ.G P (z i) (z j) ≤ .ofReal (t * r * P.mass)) →
          ∃ c : Fin m → E, (∀ i, (-(w * (t * r) + ε) : ℝ) ≤ v (c i)) ∧
            ‖(y (jet Δ (w • unit D)) : E) - ∑ i, c i * (z i (jet Δ β) * y l * y (jet Δ (w • unit D)))‖ < k := by
  have pρ := mul_pos pt pr
  filter_upwards [Ioc_mem_nhdsGT pw, nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun δ => (ε + δ * (t * r)) * (w - k) + t * r * w ^ 2 + t * δ)
    (g := fun δ => (w - 4 * δ) * (w * (t * r) + ε)) (x₀ := 0) (by fun_prop) (by fun_prop) (by nlinarith))] with δ ⟨pδ, δw⟩ (small : _ < _) l g β n b
  have pβ := Profile.mass_pos.2 n
  have βδ : β.mass ≤ δ := by simpa [pδ.le] using Profile.mass_mono b
  have sβ := subset_of_le (b.trans (Profile.smul_le_self (δw.trans o) _))
  obtain ⟨B, i, sB, mB⟩ := (β.frequently_outside.and_eventually ((Profile.eventually_subset Scaled.Discrete.isOpen sβ).and
    ((Profile.continuous_mass.tendsto β).eventually_le_const (u := (1 + δ) * β.mass) (by nlinarith)))).exists
  have βB := Profile.mass_mono i.le
  have pB := pβ.trans_le βB
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, m * B.mass ≤ w - δ ∧ w - δ < (m + 1) * B.mass :=
    ⟨_, (le_div_iff₀ pB).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 δw) pB.le)), (div_lt_iff₀ pB).1 (Nat.lt_floor_add_one _)⟩
  have m₃ : m * β.mass ≤ w := by grw [βB]; linarith
  have m₄ : w - 4 * δ ≤ m * β.mass := by grw [mB] at m₂; nlinarith
  refine ⟨m, fun E _ _ e y z d ball far => ?_⟩
  let p : E := y (jet Δ (w • unit D))
  let a (i : Fin m) : E := z i (jet Δ β) * y l * p
  obtain ⟨x, col⟩ := exists_column .univ a
  have va : ((w - δ) * (t * r) : ℝ) ≤ v (∑ i, x i * a i) := le_v_sum fun i _ =>
    ((g.le_value o ⟨pδ.le, δw.trans o⟩ b pr.le pt.le d (ball i i.2)).trans (v_le_mul_right (𝒪.v_nonneg _) _)).trans (v_le_mul_left (v_const_nonneg (x i).mem) _)
  have ap : (∑ i, x i * a i) * p = ∑ i, x i * a i := by
    simp [Finset.sum_mul, a, mul_assoc, show p * p = p by simp only [p, ← 𝒪.coe_mul, ← map_mul, jet_idem Δ (mass_smul_le o)]]
  obtain ⟨A, eA⟩ : ∃ A : 𝒪 E, ∑ i, x i * a i = A := ⟨.mk _ (le_v_of_le va (mul_nonneg (sub_nonneg.2 δw) pρ.le)), rfl⟩
  rw [eA] at va ap col
  have V := vandermonde Δ (s := w * (t * r) + ε) (ρ := t * r * (β.mass * B.mass)) (m := m) (z := z) i
    (fun i l z => by simpa [overlap_of_depth Δ (.inl z), pρ.not_ge] using ball i l) (by positivity)
    (fun i l j u => (far i l j u _ ?_).trans_eq ?_) (mass_smul_le o) (by linarith) (by simp [pw.le]; linarith) (y := y) (by simpa [d]) (y l) A
    fun i l => let ⟨c, u, k⟩ := col ⟨i, l⟩ (Finset.mem_univ _); ⟨.mk c u, by rw [mul_assoc, ← map_mul, g.commute, map_mul, ← mul_assoc]; exact 𝒪.ext k⟩
  rotate_left
  · rw [Profile.tsupport_conv, Profile.tsupport_adj]; exact mul_subset_iff.2 fun σ a τ b => (inertia D).mul_mem ((inertia D).inv_mem_iff.1 (sβ a)) (sB b)
  · rw [Profile.mass_conv, (Profile.mass_adj_le fun _ m => (discExp_eq_one_iff_pos_eq_zero.2 (sβ m)).le).antisymm (Profile.le_mass_adj fun _ m => (discExp_eq_one_iff_pos_eq_zero.2 (sβ m)).ge), one_mul]
  obtain ⟨c, s⟩ := exists_splits (w * (t * r) + ε) (A : E)
  grw [y.hom.len_depth (.inr g.within.unit), ← Point.depth, d, g.len, poleAt_le_of_le_v va, ← s.rank_right,
    show w * (t * r) + ε - (w - δ) * (t * r) = ε + δ * (t * r) by ring, ← ENNReal.ofReal_natCast] at V
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at V
  refine ⟨fun i => p * c * x i, fun i => (s.inv.trans (v_le_mul_left (𝒪.v_nonneg _) _)).trans (v_le_mul_right (v_const_nonneg (x i).mem) _), ?_⟩
  have f := rank_frobenius (c * A) p (1 - c * A)
  rw [mul_assoc c, ap, mul_one_sub, mul_one_sub, s.idem_right, sub_self, norm_zero, ← mul_assoc, y.hom.rank_depth (d.trans_ne (by simp)),
    rank_jet Δ (mass_smul_le o), Profile.mass_smul, mass_unit, max_eq_left pw.le] at f
  simp only [mul_assoc (p * c), ← Finset.mul_sum]
  rw [eA]
  have : m * β.mass * (m * B.mass) ≤ w * w := by gcongr; linarith
  have : w - k < ‖c * A‖ := lt_of_mul_lt_mul_left (a := ε + δ * (t * r)) (by linear_combination V + small + (w * (t * r) + ε) * m₄ + t * r / 2 * this) (by positivity)
  linarith

variable (Δ) in
theorem exists_points (p : 1 ≤ r) (m : ℕ) : ∃ (E : Type) (_ : VField E) (_ : VComplete E) (e : Const F →ᵣ 𝒪 E) (y : Point e) (z : ℕ → Point e), y.depth = 1 ∧
    ∀ i < m, (z i).depth = 1 ∧ Δ.overlap (z i) y = .ofReal r ∧ ∀ j < i, Δ.overlap (z i) (z j) = .ofReal r := by
  induction m with
  | zero => exact ⟨F, _, ‹_›, _, .id F, fun _ => .id F, by simp [Point.depth]⟩
  | succ m ih =>
    obtain ⟨E, _, _, e, y, z, d, h⟩ := ih
    let V := Vars.tensor e
    obtain ⟨q, g⟩ := exists_generic Δ V (y := .ground E) (a := y) (by simp [d]) (one_pos.trans_le p)
    let old (a) := (V.old a).map q.hom
    have t (a) : (old a).depth = a.depth := (depthAt_of_mem_space g.mem).trans (by simp)
    have o (a b) : Δ.overlap (old a) (old b) = Δ.overlap a b := by rw [← G_unit, ← Δ.greenAt_eq_green_map, GAt_extendedPoint Δ g.mem]; simp
    have n (a) (k : a.depth ≠ 0) : Δ.overlap ((V.var ()).map q.hom) (old a) = min (Δ.overlap a y) (.ofReal r) := by
      rw [← G_unit, ← Δ.greenAt_eq_green_map]; simpa using g.overlap (b := a) (by simpa)
    have u := n (Δ.residue.origin e) (by simp)
    rw [overlap_origin Δ (by simp [t]), Δ.overlap_comm, overlap_origin Δ (by simp), d, min_eq_left (by simpa)] at u
    refine ⟨_, _, inferInstance, _, old y, fun i => if i < m then old (z i) else (V.var ()).map q.hom, (t y).trans d, Nat.forall_lt_succ_right.2 ⟨fun i l => ?_, ?_⟩⟩
    · simpa +contextual [l, fun j (k : j < i) => k.trans l, t, o] using h i l
    · simp +contextual [u, n, d, h, overlap_self]

end QuaternionForms.Stepanov
