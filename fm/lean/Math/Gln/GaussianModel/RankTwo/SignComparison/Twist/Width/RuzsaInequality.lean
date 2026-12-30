import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.FlatLattice
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.RuzsaNewtonInequalities
import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.LatticeProductHull

noncomputable section
namespace RankTwoForms.Same.Twist.Width
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Heights Heights.Complete Component.Ruzsa ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) [w.IsMean] (s : Set P) {Y : K.Mod Unit} {e : P → ℝ} {θ μ ν ε t c Λ Λ' : ℝ}

section
variable {X C V Z : AmbientSystem K P} (x : X.Valid)
include x

theorem le_hull_mul (z : Z.Valid) (d : Disjoint X.sites Z.sites) (lo : Z.Low w θ μ ε) (l : Y ≤ X.lat) (y : Lies Z.sitesᶜ Y) (p : 0 < θ) (m : 0 ≤ μ) (bd : Bdd e) :
    μ * (X.share (w.restrict s) (e · + θ) Y - X.share w e Y - ε * θ) ≤ (X * Z).hull (w.restrict s) (e · + θ) μ (Y * Z.lat) := by
  have := x.lies; have := z.lies; have := z.hasLim; have := x.pos; have := z.pos; have := x.bounded
  have i := x.mul_le z d l y
  have a := w.deficitAt_smul_le z.on (fun u => On.compl (x.on u) d.symm) X.rank θ μ Y Z.lat (by within) z.bounded
  have eq (u) : (exc (span Y) (X.kernel u) - X.rank)⁺ = 0 := by rw [posPart_eq_zero, sub_nonpos, ← x.rank_eq u]; gcongr
  simp only [eq, pow_unit, zero_mul, Weight.const, mul_zero, add_zero, Weight.deficitAt, ← mul_div_assoc, div_le_div_iff_of_pos_right p, ← mul_eq_smul] at a
  grw [(z.low_iff w p.le).1 lo] at a
  rw [← x.share_mul _ z d l.within y, ← x.share_mul w z d l.within y, AmbientSystem.share, AmbientSystem.share, AmbientSystem.hull, AmbientSystem.mul_rank]
  generalize Y * Z.lat = M at *
  let B := vanish (X * Z).lat (X * Z).kernel (e · + θ)
  have u : M ≲ᵤ B := .vanish (by fun_prop) i.within
  have b := ((w.lengthDeficit_restrict_le s μ M fun z => B z ⊔ twist θ M).trans (w.lengthDeficit_mono (B := vanish M (fun u => Z.kernel u ⊔ X.kernel u) fun _ => θ) le_rfl
    fun z => sup_le le_sup_right (le_sup_of_le_left (le_sup_of_le_right (sub.mono (sup_comm ..).le))))).trans a
  have h₁ := (w.restrict s).lenHull_mono (le_refl μ) (le_refl M) fun z => le_sup_left (a := B z) (b := twist θ M)
  have h₂ := mul_le_mul_of_nonneg_left (w.lenShare_restrict_le s (vanish (X * Z).lat (X * Z).kernel e) M) m
  rw [Weight.lengthDeficit, (w.restrict s).lenShare_quot (twist_le _ p.le) B, (w.restrict s).lenShare_vanish_twist _ _ (e · + θ) θ M] at b
  simp only [add_sub_cancel_right] at b
  field_simp; linarith

theorem ruzsa (z : C.Valid) (v : V.Valid) (d : Disjoint X.sites C.sites) (d' : Disjoint (X * C).sites V.sites) (wide : (C * V).Low w θ ν ε) (l : Y ≤ X.lat)
    (y : Lies X.sites Y) (up : ∀ J ≤ Y, Lies X.sites J → (X * C).hull (w.restrict s) (e · + θ) (2 * μ) (J * C.lat) ≤ μ * (X.share (w.restrict s) (e · + θ) J + ε * θ))
    (deep : X.share w e Y ≤ ε * θ) (eq : c * μ = (1 - t) * ν) (t1 : t ≤ 1 / 2) (eq' : c * Λ = t * Λ') (bd : Bdd e) (p : 0 < θ := by positivity)
    (c0 : 0 ≤ c := by positivity) (m0 : 0 ≤ μ := by positivity) (n0 : 0 < ν := by positivity) (q : 0 ≤ Λ := by positivity) (q' : 0 ≤ Λ' := by positivity)
    (e0 : 0 ≤ ε := by positivity) :
    c * X.hull (w.restrict s) (e · + θ) Λ Y ≤ (X * V).hull (w.restrict s) (e · + θ) Λ' (Y * V.lat) + 3 * ε * θ * Λ' := by
  have ⟨dx, dc⟩ := Set.disjoint_union_left.1 d'
  have := v.lies
  have i := x.mul_le v dx l (by sites)
  obtain ⟨J, j, n, min, o⟩ := (x.mul v dx).exists_min (w.restrict s) (e · + θ) i.within q'
  obtain ⟨Y', l', n', y', a, b⟩ := x.petridis (w.restrict s) (f := (e · + θ)) z v d d' l y (j.trans i) (o subset_rfl (by rw [AmbientSystem.mul_sites]; sites)) n c0
  replace up := up Y' l' y'
  replace deep := (x.share_mono w l' l.within).trans deep
  replace l' := l'.trans l
  have b := b (2 * μ) (by positivity) ν ⟨n0.le, by nlinarith⟩
  have down := le_hull_mul w s x (z.mul v dc) (Set.disjoint_union_right.2 ⟨d, dx⟩) wide l' (by rw [AmbientSystem.mul_sites]; sites) p n0.le bd
  rw [← mul_assoc X, AmbientSystem.mul_lat, ← mul_assoc Y'] at down
  set σ := X.share (w.restrict s) (e · + θ) Y'
  have t0 : t * σ ≤ (X * V).share (w.restrict s) (e · + θ) J + (3 - t) * ε * θ :=
    le_of_mul_le_mul_left (by linear_combination down + b + c * up + (σ + ε * θ) * eq + ν * deep) n0
  have : 0 ≤ c * Λ * ε * θ := by positivity
  grw [x.hull_le (w.restrict s) l'.within n' q, ← min]
  linear_combination a + Λ' * t0 + (σ + ε * θ) * eq' + this

end

variable {𝓢 : Component.Surface K P} {X T : Frame K P} {C V : Samp K P} {k η r r' A A' : ℝ}

theorem le_pairHull (x : X.Valid) (o : T.Valid) (d : Disjoint X.sites T.sites) (hV : ∀ z, V.rank z = r) (hC : ∀ z, C.rank z = r')
    (wide : (C * T.toSample₂ * V).BalancedAt 𝓢.w θ ε (A * A' * T.κ)) (l : Y ≤ X.lat) (deep : X.share 𝓢.w e Y ≤ ε * θ) (gauss : X.share 𝓢.g (fun _ => k) Y ≤ η)
    (up : ∀ N : Frame K P, N.pair = (X.toSample₂ * C, X.κ) → N.Valid → ∀ J ≤ N.lat, N.share 𝓢.g (fun _ => k) J ≤ η →
      (𝓢.w.restrict s).lenHull (2 * ((1 - t) * μ * A' * N.κ)) J (N.vanish (e · + θ)) / N.rank ≤ (1 - t) * μ * A' * N.κ * (N.share (𝓢.w.restrict s) (e · + θ) J + ε * θ))
    (t1 : t ≤ 1 / 2) (bd : Bdd e) (pos : 0 < θ ∧ 0 < t ∧ 0 < ε ∧ 0 < μ ∧ 0 < Λ ∧ 0 < A ∧ 0 < A' ∧ 0 < r ∧ 0 < r') :
    (𝓢.w.restrict s).lenHull (Λ * X.κ) Y (X.vanish (e · + θ)) / (X.κ * X.rank) ≤
      μ / A * pairHull (X, T) Y (𝓢.w.restrict s) (e · + θ) V r (A * (Λ / (μ * t))) + 3 * ε * Λ / t * θ := by
  obtain ⟨p, _, _, _, _, _, _, r0, r1⟩ := pos
  have := x.κ_pos; have := o.κ_pos; have := x.rank_pos; have := o.rank_pos; have : 0 < 1 - t := by linarith
  rw [← mulHull_one x.1 l, pairHull]
  obtain ⟨Z, i, off, share, hull⟩ := exists_move_off x.1 l o.countable d
  simp only [← hull (e · + θ) (by fun_prop), ← share] at deep gauss ⊢
  obtain ⟨S, sub, layer⟩ := exists_layer x.1 i e
  replace layer := layer.off x.1 d off
  replace sub : X.sites ⊆ S ∩ T.sitesᶜ := Set.subset_inter sub d.subset_compl_right
  let X' : Space K P := { X.toSpace with sites := S ∩ T.sitesᶜ }
  have x' : X'.Valid := ⟨layer.countable, On.mono x.source_on sub, fun z => On.mono (x.kernel_on z) sub, x.rank_eq, x.rank_pos⟩
  obtain ⟨V, v, dV, rfl, rfl⟩ := Space.exists_off hV r0 (x'.countable.union o.countable)
  rw [Set.disjoint_union_left] at dV
  have u := v.mul o.1 dV.2.symm
  obtain ⟨C, c, dC, rfl, rfl⟩ := Space.exists_off hC r1 (x'.countable.union u.countable)
  rw [Set.disjoint_union_left] at dC
  have dX : Disjoint X'.sites (V * T.toSpace).sites := Set.disjoint_union_right.2 ⟨dV.1, disjoint_compl_left.mono_left Set.inter_subset_right⟩
  rw [mul_assoc C.toSample₂, mul_comm T.toSample₂, ← Space.toSample_mul v o.1 dV.2.symm] at wide
  have h := ruzsa 𝓢.w s (valid_plainLattice x') (valid_plainLattice c) (valid_plainLattice u) dC.1 (Set.disjoint_union_left.2 ⟨dX, dC.2.symm⟩) (μ := (1 - t) * μ * A' * X.κ)
    (ν := A * A' * T.κ) (c := A / μ * (T.κ / X.κ)) (Λ := Λ * X.κ) (Λ' := A * (Λ / (μ * t)) * T.κ)
    ((((plainLattice_is_samp c).mul (valid_plainLattice c) (plainLattice_is_samp u) (valid_plainLattice u) dC.2.symm).low_iff 𝓢.w ((valid_plainLattice c).mul (valid_plainLattice u) dC.2.symm) p).2 ((mul_assoc ..).trans_le wide))
    i layer.lies ?_ deep (by field_simp) t1 (by field_simp) bd
  · rw [mulHull_one x.1 i, ← Space.toSample_mul v o.1 dV.2.symm, mulHull_space x.1 i u (dX.mono_left sub) (Lies.mono layer.lies dX.subset_compl_right)]
    rw [← plainLattice_mul x' u dX] at h
    change _ * (Weight.lenHull _ _ Z (X.vanish _) / X.rank) ≤ Weight.lenHull _ _ (Z * (V * T.toSpace).lat) ((X.toSpace * (V * T.toSpace)).vanish _) / (X.rank * (V.rank * T.rank)) + _ at h
    generalize Weight.lenHull _ _ Z _ = a, Weight.lenHull _ _ (Z * _) _ = b at *
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ μ / (A * T.κ) by positivity) using 1 <;> field_simp
  · intro J j lies
    have lies := Lies.mono lies dC.1.subset_compl_right
    have e (v f) := plainLattice_mul x' c dC.1 ▸ (valid_plainLattice x').share_mul v (f := f) (valid_plainLattice c) dC.1 (j.trans i).within lies
    rw [← plainLattice_mul x' c dC.1, ← e]
    exact up ⟨X' * C, X.κ⟩ (Prod.ext (Space.toSample_mul x' c dC.1) rfl) ⟨x'.mul c dC.1, x.κ_pos⟩ _
      (((valid_plainLattice x').mul_le (valid_plainLattice c) dC.1 (j.trans i) lies).trans (Space.lat_mul x' c dC.1).ge)
      ((e ..).trans_le (((valid_plainLattice x').share_mono _ j i.within).trans gauss))

end RankTwoForms.Same.Twist.Width
