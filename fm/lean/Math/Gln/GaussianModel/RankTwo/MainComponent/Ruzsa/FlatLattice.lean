import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.SectionCount
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Multiplication

noncomputable section
namespace RankTwoForms.Component.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology MeasureTheory Heights Heights.Complete

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Complete.Frames 𝓢) {a b θ μ ε Λ A : ℝ} {X T : Complete.Frame K P}
  {M : K.Mod Unit} {τ : Kind}

theorem hull_plainLattice (X : Complete.Frame K P) (k0 : 0 < X.κ) (k Λ Y) : X.plainLattice.hull 𝓢.g (fun _ => k) (Λ * X.κ) Y = X.hull 𝓢 k Λ Y * X.κ := by
  rw [Frame.hull, mul_comm _ X.rank, ← div_div, div_mul_cancel₀ _ k0.ne']; rfl

theorem low_of_hull (x : X.Valid) (i : M ≤ X.lat) (s : X.plainLattice.share 𝓢.g (fun _ => b) M ≤ ε * θ) (h : (1 - ε) * μ * θ ≤ X.hull 𝓢 (b + θ) μ M) (m0 : 0 ≤ μ) :
    (X.plainLattice.at M).Low 𝓢.g θ (μ * X.κ) (2 * ε) := by
  have k0 := x.κ_pos
  have := (valid_plainLattice x.1).hull_le_at 𝓢.g (k := b) (δ := θ) i le_rfl (mul_nonneg m0 k0.le)
  rw [hull_plainLattice X k0] at this; rw [AmbientSystem.Low, AmbientSystem.at_lat]
  linear_combination this + X.κ * h + μ * X.κ * s

theorem hull_le_of_keeps {k η : ℝ} (h : T.Keeps X 𝓢.g (fun _ => k) (1 - ε) η) (x : X.Valid) (t : T.Valid) (d : Disjoint X.sites T.sites) (i : M ≤ X.lat)
    (w : X.lat ≲ M) (o : Lies T.sitesᶜ M) (e : 0 < ε) (e1 : 0 ≤ 1 - ε) (l : 0 ≤ Λ) :
    (1 - ε) * X.hull 𝓢 k (Λ * ε) M ≤ (X.toSpace • T).hull 𝓢 k Λ (M * T.lat) + Λ * η := by
  have := x.lies; have := t.lies
  refine sub_le_iff_le_add.1 ((t.smul x.1 d).le_hull 𝓢 fun J' j v => ?_)
  obtain ⟨J, j, v, -, share, len⟩ := h d M i o J' (j.trans (by gcongr)) ((w.mul .rfl).trans v)
  linear_combination (1 - ε) * x.hull_le 𝓢 k (Λ * ε) M J + len + Λ * share + (t.smul x.1 d).len_nonneg (J * T.lat) J' +
    Λ * ε ^ 2 * x.share_nonneg 𝓢.g (fun _ => k) J

theorem eventually_off {l} {p : Samp K P → ℝ → Prop} {U : Set Site} (c : U.Countable) (h : ∀ᶠ T in copies l, Disjoint U T.sites → p T.toSample₂ T.κ) :
    ∀ᶠ T in copies l, p T.toSample₂ T.κ := by
  filter_upwards [Complete.eventually_all h, eventually_valid] with T h t
  obtain ⟨N, n, d, -, e⟩ := Space.exists_off (congrFun t.rank_toSample) t.rank_pos c
  exact e ▸ h ⟨N, T.κ⟩ (Prod.ext e rfl) ⟨n, t.κ_pos⟩ d

def eventualBlocks (A : ℝ) : Filter (Samp K P) := ⨅ (a > 0) (b > 0) (p : Samp K P → ℝ → Prop) (_ : ∀ᶠ X in 𝓕.frames (a + A) b, p X.toSample₂ X.κ),
  𝓟 {V | ∀ᶠ X in 𝓕.frames a b, p (V * X.toSample₂) X.κ}

theorem eventually_blocks (p : Samp K P → ℝ → Prop) (h : ∀ᶠ X in 𝓕.frames (a + A) b, p X.toSample₂ X.κ) (a0 : 0 < a := by positivity) (b0 : 0 < b := by positivity) :
    ∀ᶠ V in eventualBlocks 𝓕 A, ∀ᶠ X in 𝓕.frames a b, p (V * X.toSample₂) X.κ :=
  le_principal_iff.1 (iInf₂_le_of_le a a0 (iInf₂_le_of_le b b0 (iInf₂_le p h)))

variable [Counted 𝓢]

theorem dim_le_area (v : τ.Valid) (p : 0 < θ) : 𝓕.dim τ θ ≤ τ.a * τ.b := by
  obtain ⟨I, 𝒰, _, N, κ, ⟨_, _, _⟩, f, e⟩ := 𝓕.exists_dim_eq v
  have := f.sized.dim_mono (m := τ.m) (m' := τ.m + θ) le_rfl le_rfl (fun _ => le_add_of_nonneg_right p.le) (le_refl (τ.k + θ))
  have zero := e 0 le_rfl
  rw [add_zero] at zero
  exact le_of_mul_le_mul_left (by linarith [e θ p.le, f.flat.dim_add_const v.m v.k p.le]) p

theorem le_vol (a0 : 0 < a) (b0 : 0 < b) : a * b ≤ 𝓕.vol ⟨a, b, 0, b⟩ := by simpa [density] using 𝓕.le_vol (τ := ⟨a, b, 0, b⟩) ⟨a0, b0, le_rfl, b0.le⟩

theorem hull_le_flat (a0 : 0 < a) (b0 : 0 < b) (p : 0 < θ) (l : 0 < Λ) (e : 0 < ε) : ∃ η > 0, ∀ᶠ X in 𝓕.frames a b, ∀ M ≤ X.lat,
    X.share 𝓢.g (fun _ => b) M ≤ η → X.hull 𝓢 (b + θ) Λ M ≤ X.hull 𝓢 (b + θ) (a * b) M + 2 * ε := by
  have v : Kind.Valid ⟨a, b, 0, b⟩ := ⟨a0, b0, le_rfl, b0.le⟩; have v' := v.raise p.le
  obtain ⟨η, h0, h⟩ := 𝓕.len_le_share v p.le (mul_pos a0 b0) ((𝓕.vol_le v' p).trans (dim_le_area 𝓕 v' p)) e
  refine ⟨η, h0, (𝓕.eventually_exists v' (h.and (𝓕.eventually_holds _ (div_pos e l)))).mono fun X ⟨R, _, h, x, r, w, d, _⟩ M i s => ?_⟩
  dsimp only [Kind.raise] at *
  refine sub_le_iff_le_add.1 (x.le_hull 𝓢 fun J j u => ?_)
  have h := h J (j.trans i) (by
    rw [Frame.defect, Space.share, 𝓢.w.lenShare_vanish_of_nonpos (j.trans i) _ (by simp), zero_div, zero_add]
    exact (x.share_mono 𝓢.g j fun _ => le_rfl).trans s)
  linarith [x.hull_le 𝓢 (b + θ) Λ M R, x.len_triangle M J R, (le_div_iff₀' l).1 ((x.gauss_le 𝓢 0 (b + θ) R).trans d)]

theorem exists_pair (B : 𝓕.Blocks) (b0 : 0 < b) (p : 0 < θ) (e : ε ∈ Set.Ioo 0 1) (l : b ≤ ε * a) (l' : a ≤ ε * A) : ∀ᶠ ζ in 𝓝[>] 0,
    ∃ᶠ y in eventualBlocks 𝓕 A ×ˢ 𝓕.frames a b, (∃ r > 0, ∀ z, y.1.rank z = r) ∧ ∃ M : Samp K P, M.Iso y.2.toSample₂ ∧
      ∀ᶠ T in 𝓕.frames ζ ζ, (y.1 * (M * T.toSample₂)).BalancedAt 𝓢.g θ (12 * ε) (A * b * T.κ) := by
  have ⟨e0, e1⟩ := e
  have a0 : 0 < a := by nlinarith
  have A0 : 0 < A := by nlinarith
  obtain ⟨I, 𝒰, _, X, V, κ, n, v, nv, late, highIterateCombination_smul, mul⟩ := B a0 b0 A0
  obtain ⟨_, _, _⟩ := Counted.out (𝓢 := 𝓢) 𝒰
  obtain ⟨N, S, cS, -, o, -, rfl⟩ := Fam.exists_fresh X fun _ => Set.countable_empty
  obtain ⟨V, U, cU, d, ov, -, rfl⟩ := Fam.exists_fresh V cS
  have off := ov.mono d; rw [← o.familySample_mul off] at nv
  have s := n.sized; have s' := nv.sized
  let X i : Complete.Frame K P := ⟨⟨S i, N.source i, N.kernel i, 𝓢.w (N.familySample i).rank⟩, κ i⟩
  let W i : Space K P := ⟨U i, V.source i, V.kernel i, 𝓢.w (V.familySample i).rank⟩
  let Z i : Complete.Frame K P := ⟨(X i).toSpace * W i, κ i⟩
  have x (i) : (X i).Valid := ⟨⟨cS i, o.source i, o.kernel i, s.excess_kernel_eq_weight_rank i, s.rank_pos i⟩, s.unit_pos i⟩
  have w (i) : (W i).Valid := ⟨cU i, ov.source i, ov.kernel i, v.excess_kernel_eq_weight_rank i, v.rank_pos i⟩
  replace d (i) : Disjoint (S i) (U i) := Set.subset_compl_iff_disjoint_left.1 (d i)
  have tx : Tendsto X 𝒰 (𝓕.frames a b) := tendsto_inf.2 ⟨tendsto_comap_iff.2 late, tendsto_principal.2 (.of_forall x)⟩
  have tz : Tendsto Z 𝒰 (𝓕.frames (a + A) b) := tendsto_inf.2 ⟨tendsto_comap_iff.2 (highIterateCombination_smul.congr fun i => by exact congr(($(o.familySample_mul off) i, κ i)).symm),
    tendsto_principal.2 (.of_forall fun i => ⟨(x i).1.mul (w i) (d i), s.unit_pos i⟩)⟩
  have tv : Tendsto V.familySample 𝒰 (eventualBlocks 𝓕 A) := by
    simp only [eventualBlocks, tendsto_iInf, tendsto_principal]
    refine fun a a0 b b0 p h => (eventually_curry_iff.1 ((mul a a0 b b0).eventually (eventually_copies.1 h))).mono fun i h =>
      eventually_off (p := fun T => p (V.familySample i * T)) (cU i) ?_
    filter_upwards [tendsto_pair.eventually h, eventually_valid] with T h t d
    have e := Space.toSample_mul (w i) t.1 d
    exact e ▸ h (W i • T) (Prod.ext e rfl) (t.smul (w i) d)
  have h := s.has_largest 0 b; have y := s.lies_largest o 0 b; have h' := h.mul_lat v.toEven o off y
  have dim : (1 - ε) * (A * b * θ) < 𝓢.dim 𝒰 κ (N * V) (s.largest 0 b ⊓ V.lat) 0 (b + θ) := by
    have grow := Lines.matching (k := b + θ) n v nv o off y h.le (by positivity)
    have e {k} (p : 0 ≤ k) : 𝓢.dim 𝒰 κ N N.lat 0 k = _ := (𝓕.tendsto_complete (τ := ⟨a, b, 0, k⟩) ⟨a0, b0, le_rfl, p⟩ x tx s (s.isLargest ..)).1
    have := (le_div_iff₀ p).1 ((le_vol 𝓕 a0 b0).trans (𝓕.vol_le ⟨a0, b0, le_rfl, b0.le⟩ p))
    rw [s.dim_largest le_rfl (by linarith), e b0.le, e (by positivity)] at grow
    dsimp only [Kind.raise] at this
    refine lt_of_mul_lt_mul_left ?_ (add_pos a0 b0).le
    linear_combination grow + A * this + A * b * θ * l + A * b * θ * b * e0
  obtain ⟨Λ, l0, hull⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const e0).eventually (s'.le_gaussHull h'.le dim))).exists
  have aA := add_pos a0 A0; have e' : 0 < ε * (A * b * θ) := by positivity
  obtain ⟨η, h0, flat⟩ := hull_le_flat 𝓕 aA b0 p l0 e'
  filter_upwards [𝓕.eventually_pairs.1 <| (𝓕.valid_pairs _ _).and <| (𝓕.eventually_base aA b0 flat).and <|
    𝓕.keeps_gauss (t := 1 - ε) (V := 1) aA b0 (b + θ) ⟨by linarith, by linarith⟩ (div_pos e' l0) .one (by simpa using 𝓕.pad_one)] with ζ base
  refine (tv.prodMk tx).frequently (Eventually.frequently ?_)
  filter_upwards [tz.eventually base, hull, (s'.tendsto_gaussShare h'.le b).eventually_le_const (h'.gauss ▸ lt_min h0 (mul_pos e0 p))] with i base hull share
  have m := (valid_plainLattice (x i).1).at (h.le i) (s.within_largest 0 b i) (y i)
  obtain ⟨R, M, cR, sub, dR, is⟩ := m.exists_is (cU i) (d i)
  replace m := m.mono cR sub
  refine ⟨⟨_, v.rank_pos i, v.rank_eq i⟩, M, ?_, eventually_off (p := fun T κ => (V.familySample i * (M * T)).BalancedAt 𝓢.g θ (12 * ε) (A * b * κ))
    (cR.union (cU i)) ?_⟩
  · simpa [le_antisymm (h.le i).within.span_le (s.within_largest 0 b i).span_le] using! is.iso m
  filter_upwards [base] with T base dT
  obtain ⟨⟨z, t, dz⟩, flat, keeps⟩ := base (dT.mono_left (Set.union_subset_union_left _ sub))
  have rank : 𝓢.w ((N * V).familySample i).rank = (Z i).rank := (v.rank_mul o off i).trans (mul_comm ..)
  rw [rank] at hull share
  have oL : Lies T.sitesᶜ ((s.largest 0 b ⊓ V.lat) i) := Lies.compl (Class.inf _ (Lies.inl (y i)) (Lies.inr (ov.lies i))) dz.symm
  rw [one_smul] at keeps
  have keeps := hull_le_of_keeps (keeps (by simp)) z t dz (h'.le i) (by
    rw [show (Z i).lat = _ from congrFun (Fam.lat_mul (N := N) (V := V)) i]; exact (s.within_largest 0 b i).inf_inf .rfl) oL e0 (by linarith) l0.le
  have le : _ * T.lat ≤ ((Z i).toSpace • T).lat := ((valid_plainLattice z.1).mul_le (valid_plainLattice t.1) dz (h'.le i) oL).trans (Space.lat_mul z.1 t.1 dz).ge
  have ⟨s₁, s₂⟩ := le_min_iff.1 ((Space.share_mul_right z.1 t.1 dz 𝓢.g _ oL (h'.le i).within).trans_le share)
  have hull : _ ≤ (Z i).hull 𝓢 (b + θ) (Λ * ε) _ := (le_div_iff₀ z.unit_pos).2 hull
  have low := low_of_hull (𝓢 := 𝓢) (ε := 6 * ε) (θ := θ) (t.smul z.1 dz) le (s₂.trans (by nlinarith)) (by
    linear_combination (1 - ε) * hull + keeps + flat _ le s₁ + mul_div_cancel₀ (ε * (A * b * θ)) l0.ne' + b * θ * l' + (6 * a + A * ε) * b * θ * e0)
    (mul_pos aA b0).le
  have mw := m.mul (valid_plainLattice (w i)) dR; have k0 := t.κ_pos
  rw [off.inf_lat_eq_mul y h.le] at low
  have := (((is.mul m (plainLattice_is_samp (w i)) (valid_plainLattice (w i)) dR).mul mw (plainLattice_is_samp t.1) (valid_plainLattice t.1) dT).low_iff 𝓢.g (mw.mul (valid_plainLattice t.1) dT) p).1 low
  rw [mul_left_comm, ← mul_assoc]
  exact Samp.BalancedAt.of_le (μ := (a + A) * b * T.κ) (le_of_eq_of_le (by change _ = _ * (_ * T.κ) * 𝓢.g (M * V.familySample i * T.toSample₂).rank; ring) this)
    (by gcongr; linarith) p

end RankTwoForms.Component.Ruzsa
