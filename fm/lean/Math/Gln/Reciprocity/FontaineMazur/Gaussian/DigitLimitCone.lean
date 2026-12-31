import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound

noncomputable section

open Filter Topology NumberField IsDedekindDomain CatZeroCone EuclideanCone Ultralimit ModP
open FiltrationCone (NearHeightLE limitLatticePairing)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

structure Index where
  N : ℕ
  m : ℕ
  N_pos : 0 < N
  m_pos : 0 < m

def stages : Ultrafilter Index := (hyperfilter ℕ).bind fun N =>
  (hyperfilter ℕ).map fun k => ⟨N + 1, k.factorial, N.succ_pos, k.factorial_pos⟩

theorem eventually_stages {p : Index → Prop}
    (h : ∀ᶠ N in atTop, ∃ M > 0, ∀ i : Index, i.N = N → M ∣ i.m → p i) : ∀ᶠ i in stages, p i := by
  refine eventually_bind.2 <| (((tendsto_add_atTop_nat 1).eventually h).filter_mono
    Nat.hyperfilter_le_atTop).mono fun N ⟨M, pos, hM⟩ => eventually_map.2 ?_
  exact ((eventually_ge_atTop M).filter_mono Nat.hyperfilter_le_atTop).mono
    fun k le => hM _ rfl (Nat.dvd_factorial pos le)

theorem tendsto_N : Tendsto Index.N stages atTop := tendsto_atTop.2 fun n => eventually_stages <|
  (eventually_ge_atTop n).mono fun _ le => ⟨1, one_pos, fun _ eq _ => eq ▸ le⟩

namespace Index

variable (i : Index)

def unit : ℝ≥0 := NNReal.sqrt (i.m * i.N)

def scale : ℝ≥0 := i.N * i.unit

theorem unit_pos : 0 < i.unit := by simp [unit, i.N_pos, i.m_pos]

theorem scale_pos : 0 < i.scale := mul_pos (Nat.cast_pos.2 i.N_pos) i.unit_pos

theorem unit_sq : (i.unit : ℝ) ^ 2 = i.m * i.N := by
  rw [← NNReal.coe_pow, unit, NNReal.sq_sqrt]; simp

end Index

theorem tendsto_scale : Tendsto (fun i : Index => (i.scale : ℝ)) stages atTop := by
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp tendsto_N)
  have : 1 ≤ i.unit := NNReal.one_le_sqrt.2 (mod_cast Nat.mul_pos i.m_pos i.N_pos)
  exact le_mul_of_one_le_right i.N.cast_nonneg this

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

variable (X) in
abbrev Cone := Ultralimit stages fun _ => (X : Type _)

def Rep (x : Index → X) (ξ : Cone X) : Prop := Represents (fun i => i.unit⁻¹ • x i) ξ

def limit (x : Index → X) : Cone X := ofFamily stages fun i => i.unit⁻¹ • x i

def pairing (𝔭 : HeightOneSpectrum (𝓞 F)) : BusemannPairing (Cone X) 1 :=
  (limitLatticePairing 𝔭).atScales stages Index.scale_pos

def IsCentredLimit (ξ : Cone X) : Prop := ∃ x, Rep x ξ ∧ ∀ i, IsCentered (x i)

structure HeightAtMost (ξ : Cone X) (h : ℝ) : Prop where
  centred : IsCentredLimit ξ
  near : ∀ x, Rep x ξ → ∀ ε > 0, ∀ᶠ i in stages,
    NearHeightLE (ε * i.unit) (x i) (i.m * i.N ^ 2 * (h + ε))

variable {x y : Index → X} {ξ η : Cone X} {h h' : ℝ}

theorem rep_limit {C : ℝ} (le : ∀ᶠ i in stages, ‖x i‖ ^ 2 ≤ i.m * i.N * C) : Rep x (limit x) := by
  refine ⟨⟨√C, le.mono fun i le => Real.le_sqrt_of_sq_le ?_⟩, rfl⟩
  have := i.unit_pos
  rwa [EuclideanCone.norm_smul, mul_pow, NNReal.coe_inv, inv_pow, inv_mul_le_iff₀ (by positivity),
    i.unit_sq]

theorem exists_rep (ξ : Cone X) : ∃ x, Rep x ξ :=
  ⟨fun i => i.unit • ξ.out i, by simpa [Rep, (Index.unit_pos _).ne'] using ξ.represents_out⟩

theorem limit_congr {c : Index → ℝ} (le : ∀ᶠ i in stages, dist (x i) (y i) ^ 2 ≤ i.m * i.N * c i)
    (small : Tendsto c stages (𝓝 0)) : limit x = limit y := by
  refine eq_of_forall_dist_le fun ε pos => dist_ofFamily_le ?_
  filter_upwards [le, small.eventually_le_const (pow_pos pos 2)] with i le hi
  have := i.unit_pos
  refine le_of_sq_le_sq (le_trans ?_ hi) pos.le
  rw [dist_smul_smul, mul_pow, NNReal.coe_inv, inv_pow, inv_mul_le_iff₀ (by positivity), i.unit_sq]
  exact le

theorem limit_smul (c : ℝ≥0) (x : Index → X) : limit (fun i => c • x i) = c • limit x := by
  simp only [limit, ← ofFamily_smul, smul_comm c]

namespace Rep

theorem zero : Rep (fun _ => (0 : X)) 0 := by
  simpa only [Rep, EuclideanCone.smul_zero] using Represents.zero

variable (hx : Rep x ξ)
include hx

theorem limit_eq : limit x = ξ := hx.ofFamily_eq

theorem of_dist {c : Index → ℝ} (le : ∀ᶠ i in stages, dist (x i) (y i) ^ 2 ≤ i.m * i.N * c i)
    (small : Tendsto c stages (𝓝 0)) : Rep y ξ := by
  refine Represents.congr_dist hx (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (le.mono fun i le => Real.le_sqrt_of_sq_le (y := c i) ?_) (by simpa using small.sqrt))
  have := i.unit_pos
  rwa [dist_smul_smul, mul_pow, NNReal.coe_inv, inv_pow, inv_mul_le_iff₀ (by positivity), i.unit_sq]

theorem congr (eq : ∀ᶠ i in stages, x i = y i) : Rep y ξ :=
  hx.of_dist (c := fun _ => 0) (eq.mono fun i eq => by simp [eq]) tendsto_const_nhds

theorem isCentredLimit (centred : ∀ᶠ i in stages, IsCentered (x i)) : IsCentredLimit ξ := by
  classical
  refine ⟨fun i => if IsCentered (x i) then x i else 0,
    hx.congr (centred.mono fun i h => (if_pos h).symm), fun i => ?_⟩
  dsimp only
  split_ifs <;> infer_instance

theorem smul (c : ℝ≥0) : Rep (fun i => c • x i) (c • ξ) := by
  simpa only [Rep, smul_comm c] using Represents.smul hx c

variable (hy : Rep y η)
include hy

theorem coneAdd : Rep (fun i => x i ∔ y i) (ξ ∔ η) := by
  simpa only [Rep, smul_coneAdd] using Represents.coneAdd hx hy

theorem unique (eq : ∀ᶠ i in stages, x i = y i) : ξ = η := (hx.congr eq).limit_eq.symm.trans hy.limit_eq

theorem tendsto_dist : Tendsto (fun i => dist (x i) (y i) / i.unit) stages (𝓝 (dist ξ η)) := by
  simpa only [dist_smul_smul, NNReal.coe_inv, inv_mul_eq_div] using Represents.tendsto_dist hx hy

theorem tendsto_inner : Tendsto (fun i => ⟪x i, y i⟫ / (i.m * i.N)) stages (𝓝 ⟪ξ, η⟫) :=
  (Represents.tendsto_inner hx hy).congr fun i => by
    rw [inner_smul_smul, ← i.unit_sq, NNReal.coe_inv]; ring

theorem tendsto_pair (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Tendsto (fun i => (limitLatticePairing 𝔭).pair (x i) ((i.N : ℝ≥0) • y i) / (i.m * i.N ^ 2))
      stages (𝓝 ((pairing 𝔭).pair ξ η)) :=
  (BusemannPairing.tendsto_atScales _ Index.scale_pos hx hy).congr fun i => by
    rw [BusemannPairing.smul_left, Index.scale, mul_smul, smul_inv_smul₀ i.unit_pos.ne', sq,
      ← mul_assoc, ← i.unit_sq]
    push_cast; ring

theorem inner_nonneg (le : ∀ᶠ i in stages, 0 ≤ ⟪x i, y i⟫) : 0 ≤ ⟪ξ, η⟫ :=
  ge_of_tendsto (hx.tendsto_inner hy) (le.mono fun _ _ => by positivity)

theorem inner_nonpos (le : ∀ᶠ i in stages, ⟪x i, y i⟫ ≤ 0) : ⟪ξ, η⟫ ≤ 0 :=
  le_of_tendsto (hx.tendsto_inner hy)
    (le.mono fun _ le => div_nonpos_of_nonpos_of_nonneg le (by positivity))

theorem eventually_dist_le {ε : ℝ} (lt : dist ξ η < ε) :
    ∀ᶠ i in stages, dist (x i) (y i) ≤ ε * i.unit :=
  ((hx.tendsto_dist hy).eventually_le_const lt).mono fun i => (div_le_iff₀ (NNReal.coe_pos.2 i.unit_pos)).1

theorem splits {z : Index → X} {ζ : Cone X} (hz : Rep z ζ)
    (h : ∀ᶠ i in stages, Splits (x i) (y i) (z i)) : Splits ξ η ζ :=
  tendsto_nhds_unique_of_eventuallyEq ((hz.tendsto_inner hx).add (hz.tendsto_inner hy))
    tendsto_const_nhds (h.mono fun i (h : _ = _) => by simp only [← add_div, h, zero_div])

theorem isOpposite (h : ∀ᶠ i in stages, IsOpposite (x i) (y i)) : IsOpposite ξ η :=
  (hx.coneAdd hy).unique .zero h

end Rep

theorem Rep.of_norm_le (hx : Rep x ξ) (le : ∀ᶠ i in stages, ‖y i‖ ≤ ‖x i‖) : Rep y (limit y) := by
  obtain ⟨C, bound⟩ := hx.bounded
  refine ⟨⟨C, ?_⟩, rfl⟩
  filter_upwards [le, bound] with i le bound
  rw [EuclideanCone.norm_smul] at bound ⊢
  grw [le, bound]

def ram (P : ResiduePoint (𝓞 F)) : ℝ≥0 := (P.ideal.ord (P.p : F)).toNat

theorem one_le_ord (P : ResiduePoint (𝓞 F)) : 1 ≤ P.ideal.ord (P.p : F) := by
  have mem : (P.p : 𝓞 F) ∈ P.ideal.asIdeal ^ 1 := by simp [ResiduePoint.ideal]
  have := (P.ideal.natCast_le_ord_algebraMap_iff (K := F) (by simpa using P.prime.out.ne_zero)).2 mem
  rwa [map_natCast] at this

theorem coe_ram (P : ResiduePoint (𝓞 F)) : (ram P : ℝ) = P.ideal.ord (P.p : F) := by
  rw [ram, NNReal.coe_natCast]
  exact_mod_cast Int.toNat_of_nonneg (zero_le_one.trans (one_le_ord P))

theorem ram_ne_zero (P : ResiduePoint (𝓞 F)) : ram P ≠ 0 := by
  have := one_le_ord P
  rw [ram, Nat.cast_ne_zero]
  omega

def Congruent (p : ℕ) (ξ η : Cone X) : Prop := ∀ P : ResiduePoint (𝓞 F), P.p = p →
  ∀ y, (pairing P.ideal).pair y (ram P • ξ) = (pairing P.ideal).pair y (ram P • η)

def Apart (p : ℕ) (ξ η : Cone X) : Prop := ∀ P : ResiduePoint (𝓞 F), P.p = p →
  ∀ s : ℝ≥0, (pairing P.ideal).pair ξ (s • η) ≤ s * ⟪ξ, η⟫

theorem Rep.congruent {p : ℕ} (hx : Rep x ξ) (hy : Rep y η)
    (same : ∀ P : ResiduePoint (𝓞 F), P.p = p → ∀ᶠ i in stages, ∀ z : X,
      (limitLatticePairing P.ideal).pair z (ram P • (i.N : ℝ≥0) • x i) =
        (limitLatticePairing P.ideal).pair z (ram P • (i.N : ℝ≥0) • y i)) : Congruent p ξ η := by
  intro P eq ζ
  obtain ⟨z, hz⟩ := exists_rep ζ
  refine tendsto_nhds_unique_of_eventuallyEq (hz.tendsto_pair (hx.smul _) _)
    (hz.tendsto_pair (hy.smul _) _) ((same P eq).mono fun i h => ?_)
  simp only [← smul_comm (ram P) (i.N : ℝ≥0), h]

theorem IsCentredLimit.zero : IsCentredLimit (0 : Cone X) := ⟨_, .zero, fun _ => inferInstance⟩

theorem IsCentredLimit.smul (c : ℝ≥0) : IsCentredLimit ξ → IsCentredLimit (c • ξ)
  | ⟨_, hx, _⟩ => ⟨_, hx.smul c, fun _ => inferInstance⟩

theorem IsCentredLimit.coneAdd : IsCentredLimit ξ → IsCentredLimit η → IsCentredLimit (ξ ∔ η)
  | ⟨_, hx, _⟩, ⟨_, hy, _⟩ => ⟨_, hx.coneAdd hy, fun _ => inferInstance⟩

theorem Rep.heightAtMost (hx : Rep x ξ) (centred : IsCentredLimit ξ) (A B : ℝ)
    (near : ∀ ε > 0, ∀ᶠ i in stages,
      NearHeightLE (A * ε * i.unit) (x i) (i.m * i.N ^ 2 * (h + B * ε))) : HeightAtMost ξ h := by
  refine ⟨centred, fun y hy ε pos => ?_⟩
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt pos (max (A + 1) B)
  rw [max_mul_of_nonneg _ _ hδ.le, max_lt_iff] at lt
  filter_upwards [near δ hδ, hx.eventually_dist_le hy (ε := δ) (by simpa)] with i hi close
  exact (hi.of_dist_le close).mono (by nlinarith [i.unit.coe_nonneg]) (by grw [lt.2])

theorem Rep.heightAtMost_zero (hx : Rep x ξ) (centred : ∀ᶠ i in stages, IsCentered (x i))
    (free : ∀ᶠ i in stages, FiltrationCone.HeightLE (x i) 0) : HeightAtMost ξ 0 :=
  hx.heightAtMost (hx.isCentredLimit centred) 0 0 fun _ _ => free.mono fun i h => by simpa using h

namespace HeightAtMost

theorem zero : HeightAtMost (0 : Cone X) 0 :=
  Rep.zero.heightAtMost_zero (.of_forall fun _ => inferInstance)
    (.of_forall fun _ => FiltrationCone.heightLE_zero)

theorem of_near (centred : IsCentredLimit ξ)
    (near : ∀ ε > 0, ∃ η, dist η ξ < ε ∧ HeightAtMost η (h + ε)) : HeightAtMost ξ h := by
  obtain ⟨x, hx⟩ := exists_rep ξ
  refine hx.heightAtMost centred 2 2 fun ε pos => ?_
  obtain ⟨η, lt, hη⟩ := near ε pos
  obtain ⟨y, hy⟩ := exists_rep η
  filter_upwards [hη.near y hy ε pos, hy.eventually_dist_le hx lt] with i hi close
  exact (hi.of_dist_le close).mono (by linarith) (by linarith)

theorem of_forall_add (near : ∀ ε > 0, HeightAtMost ξ (h + ε)) : HeightAtMost ξ h :=
  of_near (near 1 one_pos).centred fun ε pos => ⟨ξ, by simpa, near ε pos⟩

variable (hξ : HeightAtMost ξ h)
include hξ

theorem mono (le : h ≤ h') : HeightAtMost ξ h' :=
  ⟨hξ.centred, fun x hx ε pos => (hξ.near x hx ε pos).mono fun _ hi => hi.mono le_rfl (by gcongr)⟩

theorem nonneg : 0 ≤ h := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨x, hx⟩ := exists_rep ξ
  obtain ⟨i, hi⟩ := (hξ.near x hx ε pos).exists
  simpa [i.m_pos, i.N_pos] using FiltrationCone.lipschitzHeight_nonneg.trans (hi 0)

theorem smul (c : ℝ≥0) : HeightAtMost (c • ξ) (c * h) := by
  obtain ⟨x, hx⟩ := exists_rep ξ
  exact (hx.smul c).heightAtMost (hξ.centred.smul c) c c fun ε pos =>
    (hξ.near x hx ε pos).mono fun i hi => (hi.smul c).mono (by linarith) (by linarith)

theorem coneAdd_sub (hη : HeightAtMost η h') (S : Finset (HeightOneSpectrum (𝓞 F)))
    (u : HeightOneSpectrum (𝓞 F) → Cone X) : HeightAtMost (ξ ∔ η) (h + h' -
      ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * ((pairing 𝔭).pair ξ (u 𝔭) + (pairing 𝔭).pair η (u 𝔭) -
        (pairing 𝔭).pair (ξ ∔ η) (u 𝔭))) := by
  obtain ⟨x, hx⟩ := exists_rep ξ
  obtain ⟨y, hy⟩ := exists_rep η
  choose v hv using fun 𝔭 => exists_rep (u 𝔭)
  obtain ⟨R, hR, bound⟩ := ((eventually_ge_atTop 0).and
    (S.eventually_all.2 fun 𝔭 _ => eventually_gt_atTop (dist (u 𝔭) 0))).exists
  set W := ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm with hW
  refine (hx.coneAdd hy).heightAtMost (hξ.centred.coneAdd hη.centred) 2 (3 + 4 * W * R)
    fun ε pos => ?_
  have gain := tendsto_finsetSum S fun 𝔭 _ => (((hx.tendsto_pair (hv 𝔭) 𝔭).add
    (hy.tendsto_pair (hv 𝔭) 𝔭)).sub ((hx.coneAdd hy).tendsto_pair (hv 𝔭) 𝔭)).const_mul
      𝔭.normalizedLogNorm
  filter_upwards [hξ.near x hx ε pos, hη.near y hy ε pos, gain.eventually_const_le (sub_lt_self _ pos),
    S.eventually_all.2 fun 𝔭 mem => (hv 𝔭).eventually_dist_le .zero (bound 𝔭 mem)]
    with i nx ny le short
  have sum : coneSum .univ ![x i, y i] = x i ∔ y i := by
    have := coneSum_induction_on (u := ![x i, y i]) (P := fun s z =>
      z = (if 0 ∈ s then x i else 0) ∔ if 1 ∈ s then y i else 0) .univ (by simp) (by
        rintro j - t hj z rfl
        obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        all_goals simp [hj, coneAdd_comm])
    simpa using this
  have key := FiltrationCone.nearHeightLE_coneSum_sub_gain (z := ![x i, y i]) (S := S)
    (D := ![_, _]) (r := fun _ => ε * i.unit) (R := i.N * (R * i.unit)) (Fin.forall_fin_two.2 ⟨nx, ny⟩)
    FiltrationCone.heightLE_zero (gain := fun 𝔭 =>
      letI β (z : X) := (limitLatticePairing 𝔭).pair z ((i.N : ℝ≥0) • v 𝔭 i)
      β (x i) + β (y i) - β (x i ∔ y i)) hW.ge (by positivity) fun 𝔭 mem => ⟨(i.N : ℝ≥0) • v 𝔭 i,
      (EuclideanCone.norm_smul ..).trans_le (mul_le_mul_of_nonneg_left (short 𝔭 mem) (by simp)),
      by simp [sum, FiltrationCone.localPairingAt_pair, BusemannPairing.zero_left]⟩
  rw [coneAdd_zero, sum] at key
  simp only [← add_div, ← sub_div, ← mul_div_assoc, ← Finset.sum_div] at le
  rw [le_div_iff₀ (by simp [i.m_pos, i.N_pos])] at le
  refine key.mono (by simp [mul_assoc]) ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination le + 4 * W * R * ε * i.N * i.unit_sq

theorem coneAdd (hη : HeightAtMost η h') : HeightAtMost (ξ ∔ η) (h + h') := by
  simpa using hξ.coneAdd_sub hη ∅ 0

end HeightAtMost

theorem heightAtMost_coneSum {ι : Type} {s : Finset ι} {ξ : ι → Cone X} {h : ι → ℝ}
    (le : ∀ i ∈ s, HeightAtMost (ξ i) (h i)) : HeightAtMost (coneSum s ξ) (∑ i ∈ s, h i) :=
  coneSum_induction_on (P := fun s z => HeightAtMost z (∑ i ∈ s, h i)) s .zero
    fun i mem _ _ _ ih => by simpa using (le i mem).coneAdd ih

end FontaineMazurTheory.Gaussian
