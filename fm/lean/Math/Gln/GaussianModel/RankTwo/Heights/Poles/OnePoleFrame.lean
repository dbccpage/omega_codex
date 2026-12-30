import Gln.GaussianModel.RankTwo.Heights.Poles.NewtonInequality

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝒮 : Sizes S j)

def PoleAt (ε L : ℝ) : Prop := ∀ i, ∀ α ∈ Icc ε ε⁻¹, ∃ A > 0, ∀ δ > 0, ∃ T f v, Degrees S j (fun _ => δ) T ∧ (∀ i, 𝒮.HasSize i δ T) ∧
  Plain ε δ (along i α 0) f ∧ (∀ x ∈ f, x.skew ≤ L) ∧ (f.map (·.sizeIn i.rev)).sum ≤ ε ∧ Plain δ δ (along i A 0) v ∧
  ∀ Y : Sys (Fun E), Y.Over (surface S j).const ⊤ → ∀ Λ ≥ 0, ∀ b ≥ 0, Y.hull (surface S j).const Λ + α / A * (Y * prod S j v).hull (surface S j).const (A * b) ≤
    (Y * (T * prod S j f)).hull (surface S j).const (Λ + α * b) + ε * (Λ + α * b)

variable {𝒮}

theorem exists_pole (h : PlainFlat S j) (hb : 𝒮.HasBases) : Moderate fun ε w => PoleAt 𝒮 ε (10 * log w⁻¹) := by
  refine h.seeded.step 100 2 fun ε ξ w e0 e1 x0 xe small w0 wx full i α ⟨lo, hi⟩ => ?_
  have a0 := e0.trans_le lo
  have we : 200 * w ≤ ε := by nlinarith
  have w1 : w ≤ 1 / 100 := by linarith
  have o : 1 ≤ w⁻¹ := (one_le_inv₀ w0).2 (by linarith)
  have w2 : w ^ 2 ≤ w / 100 := by linear_combination w * w1
  have w3 : w * w ^ 2 ≤ w ^ 2 / 100 := by linear_combination w ^ 2 * w1
  have w7 : w ^ 7 ≤ w * w ^ 2 := (pow_le_pow_of_le_one (m := 3) w0.le (by linarith) (by simp)).trans_eq (by ring)
  have := pow_pos w0 7
  refine ⟨2 * α / ξ, by positivity, fun δ d => ?_⟩
  set r := w⁻¹ ^ 10
  have r0 : 0 < r := by positivity
  let f (m) := bar 0 r (w ^ 2) m + bar 1 r (w ^ 2) m + bar i r α m
  obtain ⟨b, eb⟩ : ∃ b, along 0 (w ^ 2) (w ^ 2 / r) + along 1 (w ^ 2) (w ^ 2 / r) + along i α (α / r) = b := ⟨_, rfl⟩
  have sum (m k) : ((f m).map (·.scale k)).sum = b k := by simp only [f, Multiset.map_add, Multiset.sum_add, sum_bar a0 r0, sum_bar (pow_pos w0 2) r0, ← eb]; rfl
  have good {δ} (d : 0 < δ) : ∀ᶠ m in atTop, Plain (w ^ 7) δ ((fun _ => w ^ 2) + along i α 0) (f m) ∧ HasSeed r (w ^ 2) (f m) ∧ ∀ x ∈ f m, x.skew ≤ 10 * log w⁻¹ := by
    filter_upwards [eventually_seed w0 w1 d, eventually_bar i w0 w1 a0 (hi.trans (by gcongr; linarith)) d] with m ⟨p, s, k⟩ ⟨q, l⟩
    exact ⟨(p.add q).mono (by linarith), hasSeed_add s _, fun x h => (Multiset.mem_add.1 h).elim (k x) (l x)⟩
  have near (k) : b k ∈ Icc (w ^ 2 + along i α 0 k) (2 * w ^ 2 + along i α 0 k) := by
    obtain ⟨m, p, -⟩ := (good d).exists
    refine ⟨?_, (sum m k ▸ p.sum_le k).trans (by simp only [Pi.add_apply]; linarith)⟩
    rw [← eb]
    refine add_le_add (by fin_cases k <;> simp [along] <;> positivity) ?_
    unfold along; split_ifs; exacts [le_rfl, by positivity]
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (forall_fin i).1 near
  simp only [along_self, along_rev] at b1 b2 b3 b4
  have β0 : 0 < b i.rev := by linarith
  have A0 : 0 < 2 * α / ξ := by positivity
  have s0 : 0 < 1 - ε / 3 := by linarith
  have time : (1 - ε / 3) * (ξ / 2) * (2 * α / ξ) = (1 - ε / 3) * α := by field_simp
  have cut := exists_cut (f := fun m => prod S j (f m)) (v := fun m => prod S j (bar i (m + 1) (2 * α / ξ) m)) (b := b) (a := along i (2 * α / ξ) 0)
    (c := α + 2 * α / ξ + 2) (ℓ := (1 - ξ) * (b 0 * b 1)) (τ := (1 - ε / 3) * (ξ / 2)) (ε := ε / 3 * (ξ / 2)) h hb ?even (fun _ => over_prod S j _) ?deg ?low
    (fun e => A0.ne' (by simpa using congrFun e i)) (by positivity) s0 ?pos ?room (by positivity) d
  case even =>
    refine fun m t => ⟨?_, even_bar S j i t A0 (fun _ => by positivity) (((tendsto_natCast_atTop_atTop.comp t).atTop_add tendsto_const_nhds).const_div_atTop _)⟩
    have e (i) {a : ℝ} (p : 0 < a) := even_bar S j i t p (fun _ => r0) tendsto_const_nhds
    exact eb ▸ (((e 0 (pow_pos w0 2)).mul (e 1 (pow_pos w0 2))).mul (e i a0)).congr (.of_forall fun _ => by simp only [f, prod_add]; rfl)
  case deg =>
    refine (exact_bar i A0 one_pos).mono fun m p => ((Degrees.prod _).mul p.degrees).mono ((forall_fin i).2 ?_)
    simp only [sum, along_self, along_rev]; constructor <;> linarith
  case low =>
    intro y y0
    obtain ⟨δ, full, d⟩ := ((full (α + 1) (w ^ 2) (by positivity) r (le_self_pow₀ o (by simp)) y y0).and self_mem_nhdsWithin).exists
    refine (good d).mono fun m ⟨p, s, _⟩ => Fin.prod_univ_two b ▸ full b _ ((forall_fin i).2 (by and_intros <;> linarith))
      ⟨p.main, p.scale_le, fun k => by rw [sum, sub_self, abs_zero]; positivity, p.skew.trans w7⟩ s
  case pos =>
    rw [Fin.prod_univ_two, mul_fin i fun k => b k - _ * along i _ 0 k, along_self, along_rev, time]
    exact mul_pos (by linarith [mul_pos e0 a0]) (by simpa)
  case room =>
    simp only [Fin.prod_univ_two]
    rw [mul_fin i fun k => b k - _ * along i _ 0 k, mul_fin i (b + _), mul_fin i b]
    simp only [Pi.add_apply, along_self, along_rev, add_zero, mul_zero, sub_zero, ← mul_assoc _ _ (b i.rev), mul_add, time, ← add_mul]
    have b0 : 0 < b i := by linarith
    have ab : α ≤ b i := by linarith
    gcongr
    linear_combination (1 - ε / 3) * (ε / 3) * ab + b i / 9 * small + b i * ξ / 6 * e0 + (100 / 9 - 3 / 2) * b i * x0
  obtain ⟨m, ⟨T, deg, size, newton⟩, ⟨p, -, skew⟩, v⟩ := (cut.and_eventually ((good d).and (exact_bar i A0 d))).exists
  refine ⟨T, f m, _, deg, size, p.near fun k => by simp; linarith, skew, ?_, v, fun Y y Λ l c c0 => ?_⟩
  · have := log_nonneg o
    grw [sum_sizeIn_le skew, sum, b4, one_add_log_le w0]
    field_simp; linear_combination w * we + 180 * w * w0
  have x := newton Y y Λ l (2 * α / ξ * c) (by positivity)
  rw [← mul_assoc _ _ c, time] at x
  grw [Sys.hull_mono (Λ := Λ + _) (Λ' := Λ + α * c) (by positivity) (by linear_combination α * c / 3 * e0)] at x
  have a := y.hull_le l
  have b := (y.mul (over_prod S j (bar i (m + 1) (2 * α / ξ) m)).top).hull_le (Λ := 2 * α / ξ * c) (by positivity)
  have z := Sys.hull_nonneg (X := Y * prod S j (bar i (m + 1) (2 * α / ξ) m)) (k := (surface S j).const) (Λ := 2 * α / ξ * c) (by positivity)
  have e : ξ / 2 * (2 * α / ξ) = α := by field_simp
  rw [show α / (2 * α / ξ) = ξ / 2 by field_simp]
  have x1 : ξ ≤ 2 := by linarith
  linear_combination x + ε / 3 * a + ε * ξ / 3 * b + ε ^ 2 * ξ / 18 * z + ε * c * e + ε * Λ / 6 * x1 + ε / 3 * l

end RankTwoForms.Heights.Poles
