import Gln.GaussianModel.RankTwo.Heights.Exponents.TwoValuedExponent

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology Points Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {σ τ : NeutralLattice 𝓛} {C H : ℝ} {u v : MainLog} {ε η η' ζ ζ' : ℝ} {U : Set Lattices.Lat} {f g : 𝓛.Q.P → ℝ}

variable (𝓛) in
def IsConcentratedOn (U : Set Lattices.Lat) (H η ζ : ℝ) (f : 𝓛.Q.P → ℝ) : Prop :=
  (𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' U) fun z => H - f z) ≤ η ∧ 𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' Uᶜ) f ≤ ζ

theorem restrict_le {s : Set 𝓛.Q.P} (h : ∀ z, 0 ≤ g z ∧ (z ∈ s → f z ≤ g z)) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) :
    𝓛.Q.w.restrict s f ≤ 𝓛.Q.w g := (𝓛.Q.w.restrict_apply ..).trans_le (𝓛.Q.w.mono fun z => indicator_apply_le' (h z).2 fun _ => (h z).1)

theorem IsConcentratedOn.near (h : IsConcentratedOn 𝓛 U H η ζ g) (k : (𝓛.Q.w fun z => |f z - g z|) ≤ ε) (l : η + ε ≤ η') (l' : ζ + ε ≤ ζ') (b : Bdd f := by fun_prop)
    (b' : Bdd g := by fun_prop) : IsConcentratedOn 𝓛 U H η' ζ' f := by
  have a (s) := abs_le.1 (((𝓛.Q.w.restrict s).abs_sub_le b b').trans ((restrict_le (by simp)).trans k))
  simp only [IsConcentratedOn, Weight.map_sub] at h ⊢
  exact ⟨by linarith [a (𝓛.Q.plane ⁻¹' U)], by linarith [a (𝓛.Q.plane ⁻¹' Uᶜ)]⟩

theorem IsConcentratedOn.separates (h : IsConcentratedOn 𝓛 U H η ζ fun z => gap (τ.law v z) H) (c : σ.Close τ ε) (k : (𝓛.Q.w fun z => dist (σ.B v z) (σ.B u z)) / σ.rank ≤ ε)
    (p : 0 < H) (l : η + 2 * H * ε ≤ η') (l' : ζ + 2 * H * ε ≤ ζ') (r) : (σ.toSection r).Separates 𝓛.toHuge u U H η' ζ' := fun B values => by
  have pos := σ.pos
  have b : Bdd fun z => len (lat (𝓛.emb u σ.Γ)) (twist H (lat (𝓛.emb u σ.N)) ⊔ sub (B z)) :=
    ValuedField.bdd_len _ _ ⟨H, fun _ => le_sup_of_le_left (by simpa using σ.le)⟩
  dsimp only [NeutralLattice.toSection]
  refine (h.near (f := fun z => gap (σ.law v z) H) (ε := H * ε) (by simpa using c.gap v (fun _ => ⟨p.le, le_rfl⟩) (τ.bdd_gap v (.const H))) le_rfl le_rfl).near
    (ε := H * ε) ((𝓛.Q.w.mono (g := fun z => H * ((dist (σ.B v z) (σ.B u z) + dist (σ.B u z) (B z)) / σ.rank)) (fun z => ?_)
      ((b.div_const _).sub (σ.bdd_gap v (.const H))).abs).trans
      (by simpa [mean_dist (σ.values u) values, p] using k)) (by linarith) (by linarith) (b.div_const _) (σ.bdd_gap v (.const H))
  have a := abs_len_sub_le (σ.emb_le v) p (σ.B v z) (B z)
  rw [σ.len_eq, abs_sub_comm] at a
  simp only [𝓛.emb_neutral _ σ.source, 𝓛.emb_neutral _ σ.neutral] at a ⊢
  grw [r, div_sub' pos.ne', abs_div, abs_of_pos pos, a, ← dist_triangle, mul_div_assoc]

theorem NeutralLattice.Opposes.opposite_sections_isConcentratedOn {φ : Lattices.Lat → ℝ} (o : σ.Opposes τ u (2 * H) η ζ) (p : 0 < H) (l : ζ ≤ η) (mem : ∀ Λ, φ Λ ∈ Icc 0 1)
    (h : ∀ s : _ → ℝ, (∀ z, s z ∈ Icc 0 (2 * H)) → (𝓛.Q.w fun z => |Exponents.gap (τ.law u z) (s z) - max (s z - 2 * H * φ (𝓛.Q.plane z)) 0|) ≤ H * ζ)
    (k : (𝓛.Q.w fun z => min (φ (𝓛.Q.plane z)) (1 - φ (𝓛.Q.plane z))) ≤ η) (z0 : 0 < ζ) :
    (IsConcentratedOn 𝓛 {Λ | H ≤ 2 * H * φ Λ} H (17 * H * η) (4 * H * ζ) fun z => Exponents.gap (σ.law u z) H) ∧
      IsConcentratedOn 𝓛 {Λ | H ≤ 2 * H * φ Λ}ᶜ H (17 * H * η) (4 * H * ζ) fun z => Exponents.gap (τ.law u z) H := by
  replace k := (𝓛.Q.w.const_mul _ _).trans_le (mul_le_mul_of_nonneg_left k (show 0 ≤ 2 * H by positivity))
  replace mem (Λ) : 2 * H * φ Λ ∈ Icc 0 (2 * H) := by simpa [p] using mem Λ
  obtain ⟨ψ, same⟩ : ∃ ψ : _ → ℝ, ∀ Λ, 2 * H * φ Λ = ψ Λ := ⟨_, fun _ => rfl⟩
  simp (disch := positivity) only [mul_min_of_nonneg, mul_one_sub, same] at k mem h ⊢; clear same
  have := Bdd.of_mem mem; have := mul_pos p z0; replace l := mul_le_mul_of_nonneg_left l p.le
  have top := h (fun _ => 2 * H) (by simp [p.le])
  simp only [max_eq_left (sub_nonneg.2 (mem _).2)] at top
  refine ⟨⟨?_, ?_⟩, .near (η := 2 * H * η) (ζ := 0) ⟨(restrict_le (by clear * - mem; grind)).trans k,
    (restrict_le (g := fun _ => 0) (by simp)).trans (by simp)⟩ (h (fun _ => H) (by clear * - p; grind)) (by linarith) (by linarith)⟩
  · have a := o.gap (e := fun z => 2 * H - ψ (𝓛.Q.plane z)) (t := H) (by clear * - mem; grind) ⟨p.le, by linarith⟩
    have b := h _ fun z => mem (𝓛.Q.plane z)
    simp only [sub_self, max_self, sub_zero, abs_of_nonneg gap_nonneg] at b; simp only [sub_sub_cancel] at a
    exact (restrict_le (by clear * - mem; grind)).trans ((𝓛.Q.w.map_add ..).trans_le ((add_le_add a k).trans (by linarith)))
  have i (z) : (𝓛.Q.plane ⁻¹' {Λ | H ≤ ψ Λ}ᶜ).indicator (fun _ => H) z ∈ Icc 0 (2 * H - ψ (𝓛.Q.plane z)) := by
    unfold indicator; clear * - mem p; grind
  refine le_trans (restrict_le fun z => ⟨gap_nonneg, fun m => by rw [indicator_of_mem m]⟩)
    ((o.sound fun z => ⟨(i z).1, (i z).2.trans (sub_le_self _ (mem _).1)⟩).trans ?_)
  generalize (𝓛.Q.plane ⁻¹' {Λ | H ≤ ψ Λ}ᶜ).indicator (fun _ => H) = m at i
  have : Bdd m := .of_le (fun z => (i z).1) fun z => (i z).2
  have a := (𝓛.Q.w.map_add ..).trans_le (add_le_add top (h (fun z => 2 * H - m z) (by clear * - i mem; intro z; have := i z; grind)))
  exact (add_le_add_right (le_trans (𝓛.Q.w.mono fun z => by have := i z; clear * - this; grind) a) _).trans (by linarith)

theorem volume_symmDiff_le {V : Set Lattices.Lat} {φ : Lattices.Lat → ℝ} (v : MeasurableSet V) (m : Measurable φ) (b : Bdd φ) (p : 0 < H) :
    volume.real (symmDiff {Λ | H ≤ 2 * H * φ Λ} V) ≤ 2 * 𝓛.Q.w fun z => |φ (𝓛.Q.plane z) - V.indicator 1 (𝓛.Q.plane z)| := by
  classical
  have s := (measurableSet_le (measurable_const (a := H)) (m.const_mul (2 * H))).symmDiff v
  have bdd (V : Set Lattices.Lat) : Bdd (V.indicator 1) := (Bdd.const 1).indicator V
  rw [← integral_indicator_one s, ← 𝓛.Q.law (measurable_one.indicator s) (bdd _), ← Weight.const_mul]
  refine 𝓛.Q.w.mono fun z => ?_
  simp only [indicator_apply, mem_symmDiff, mem_ofPred_eq, mul_right_comm 2 H, le_mul_iff_one_le_left p, Pi.one_apply]; clear * -; grind

theorem hasSeparatingSections_of_even (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (sec : 𝓛.Sections C) (even : 𝓛.Even) : 𝓛.HasSeparatingSections := fun V ε G meas e seeded => by
  obtain ⟨a, a1, sharp⟩ := ((eventually_ge_atTop 1).and (exists_sharp F B sec even seeded).eventually).exists
  obtain ⟨b, b1, colon⟩ := ((eventually_ge_atTop 1).and (NeutralLattice.exists_opposes_plain F B sec).eventually).exists
  obtain ⟨A, _, sized⟩ := exists_size 𝓛
  refine ⟨10 + 6 * a + (3 * a + 1) * b, fun d => ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 6 + 2 * A), tendsto_inv_atTop_zero.eventually_le_const e] with H big small r ⟨lo, hi⟩ ζ z0
  have p : 0 < H := by linarith
  have one : 1 ≤ H := by linarith
  have le {m n : ℕ} (h : m ≤ n) := pow_le_pow_right₀ one h
  have r1 := (one_le_pow₀ one).trans lo
  have := log_nonneg r1
  have L : 1 + log r ≤ H ^ 2 := by nlinarith [(log_le_iff_le_exp (by positivity)).2 hi]
  have half {n} (h : 1 ≤ n) : (H ^ n)⁻¹ ∈ Ioc 0 (1 / 2) := ⟨by positivity, by grw [← le h]; field_simp; linarith⟩
  have power (m n) : (H ^ (m * n))⁻¹ ∈ Ioc 0 ((H ^ m)⁻¹ ^ n) := ⟨by positivity, by rw [pow_mul, inv_pow]⟩
  obtain ⟨N, eq, x, y⟩ : ∃ N, (10 + 6 * a + (3 * a + 1) * b) * (d + 1) = N + 1 ∧ (3 * a + d) * b + 9 ≤ N ∧ 6 * a + 4 ≤ N :=
    ⟨(10 + 6 * a + 3 * a * b) * d + 9 + 6 * a + (3 * a + d) * b + b, by ring, by omega, by omega⟩
  have ab : 3 * a ≤ (3 * a + d) * b := le_mul_of_le_of_one_le (by omega) b1
  rw [eq] at lo ⊢
  have skew {n} (h : n ≤ N + 1) : 1 ≤ (H ^ n)⁻¹ * r := (one_le_inv_mul₀ (by positivity)).2 ((le h).trans lo)
  obtain ⟨z, pos, hz⟩ := exists_between (show 0 < min ζ (min 1 ((H ^ ((3 * a + d) * b))⁻¹ * (2 * H))) by positivity)
  simp only [lt_min_iff] at hz
  obtain ⟨δ, scale, ⟨τ, shape, sharp⟩, colon⟩ := (Eventually.and (Ioc_mem_nhdsGT z0)
    ((sharp _ (half (n := 3) (by simp)) _ (power ..) r (skew (by omega)) (2 * H) (by positivity) z pos (H * (H ^ (3 * a + d))⁻¹) (by positivity)).and
      (colon _ (half (n := 3 * a + d) (by omega)) _ (power ..) r (skew (by omega)) (2 * H) (by positivity) (H ^ (3 * a))⁻¹
        ⟨by gcongr; omega, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩ z ⟨pos, hz.2.2.le⟩))).exists
  obtain ⟨σ, shape', colon⟩ := colon τ shape
  have general (ρ : NeutralLattice 𝓛) (h : Shape 𝓛 r δ (H ^ (6 * a + 2)) (H ^ ((3 * a + d) * b + 9)) z ρ.sys) : ∃ (σ : NeutralLattice 𝓛) (e : _),
      σ.Close ρ (H ^ (3 * a + d))⁻¹ ∧ (σ.toSection e).HasShape (H ^ (10 + 6 * a + (3 * a + 1) * b)) (H ^ (N + 1)) r ζ := by
    obtain ⟨σ, Z, scalar, eq, rank, close⟩ := ρ.exists_general (ε := (H ^ (3 * a + d))⁻¹) (by positivity)
    replace h := eq ▸ (h.scalar scalar).mono le_rfl ((add_zero _).trans_le (le x)) le_rfl
    refine ⟨σ, rank, close, (h.mono (le (by omega)) le_rfl le_rfl).hasShape scale (fun i => (sized h r1 scale.1 i).mono ?_) (le (by omega)) hz.1.le _⟩
    grw [L, ← pow_add, le y, hz.2.1.le.trans (one_le_pow₀ (n := N) one)]; linear_combination H ^ N * (by linarith : A + 2 ≤ H)
  have L : 1 + log r ≤ 2 * H := by linarith [(log_le_iff_le_exp (by positivity)).2 hi]
  have large (n : ℕ) [NeZero n] : 10 ^ 6 ≤ H ^ n := le_trans (by linarith) (le_self_pow₀ one (NeZero.ne n))
  obtain ⟨σ', rank, close, s⟩ := general σ (shape'.mono (by field_simp; linear_combination H ^ (6 * a + 1) * (by linarith : 200000 ≤ H))
    (by grw [L, pow_add]; field_simp; linarith [large 4]) le_rfl)
  obtain ⟨τ', rank', close', s'⟩ := general τ (shape.mono (by grw [div_inv_eq_mul, le (show 3 * a ≤ 6 * a by omega), pow_add]; field_simp; linarith)
    (by grw [div_inv_eq_mul, L, le ab, pow_add]; field_simp; linarith [large 6]) le_rfl)
  obtain ⟨𝒰, all, net⟩ := σ'.exists_net τ' (ε := (H ^ (3 * a + d))⁻¹) (by positivity) fun u U => (MeasurableSet U ∧ volume.real (symmDiff U V) ≤ 9 * ε) ∧
    (IsConcentratedOn 𝓛 U H (17 * H * (H ^ 3)⁻¹) (4 * H * (H ^ (3 * a + d))⁻¹) fun z => gap (σ.law u z) H) ∧
      IsConcentratedOn 𝓛 Uᶜ H (17 * H * (H ^ 3)⁻¹) (4 * H * (H ^ (3 * a + d))⁻¹) fun z => gap (τ.law u z) H
  have u₁ : (H ^ (3 * a + d))⁻¹ ≤ (H ^ 3)⁻¹ := by gcongr; omega
  have u₂ : 17 * H * (H ^ 3)⁻¹ + 2 * H * (H ^ (3 * a + d))⁻¹ ≤ H⁻¹ := by grw [u₁]; field_simp; linarith
  have u₃ : 4 * H * (H ^ (3 * a + d))⁻¹ + 2 * H * (H ^ (3 * a + d))⁻¹ ≤ (H ^ d)⁻¹ := by
    grw [← le (show 2 + d ≤ 3 * a + d by omega), pow_add]; field_simp; linarith
  refine ⟨_, _, 𝒰, s, s', fun U m => (all U m).elim fun _ h => h.1, ((sharp.and colon).of_le (by grw [u₁]; field_simp; linarith [large 2])).mem.mono
    fun u ⟨m, h, o⟩ g => (net u m ?_).imp fun U ⟨m, v, h, x, y⟩ => ⟨m, h.2.1.separates close x p u₂ u₃ _, h.2.2.separates close' y p u₂ u₃ _⟩⟩
  obtain ⟨φ, mφ, mem, h, k, near⟩ := h g
  refine ⟨_, ⟨measurableSet_le (by fun_prop) (by fun_prop), (volume_symmDiff_le (𝓛 := 𝓛) meas mφ (.of_mem mem) p).trans ?_⟩,
    NeutralLattice.Opposes.opposite_sections_isConcentratedOn ⟨o.1, le_trans (by gcongr; omega) o.2⟩ p u₁ mem h k (by positivity)⟩
  grw [near, ← le (show 1 ≤ 3 by simp), pow_one, small]; linarith

end RankTwoForms.Heights.Exponents
