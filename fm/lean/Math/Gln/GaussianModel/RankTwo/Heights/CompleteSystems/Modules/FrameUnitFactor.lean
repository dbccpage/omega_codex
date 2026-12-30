import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.LatticeMaps
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.GaussHullMultiplications

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {T : Frame K P} {C : K.Mod Unit} {U : Set Site} {τ : Kind} {a b c k θ θ' ε Λ : ℝ}

theorem exists_maps (t : T.Valid) (i : C ≤ T.lat) (o : Lies T.sites C) (cU : U.Countable) (d : Disjoint U T.sites) (p : 0 < θ)
    (lo : T.share 𝓢.g (fun _ => k) C ≤ ε * θ / 2) (hi : θ - ε * θ / 2 ≤ T.share 𝓢.g (fun _ => k + θ) C) :
    ∃ (M : Space K P) (s : K.Map Unit Unit), Maps 𝓢.g M T.toSpace s k θ ε ∧ s.act M.lat = C ∧ M.rank = T.rank ∧ Disjoint U M.sites := by
  obtain ⟨s, off, e⟩ : ∃ s : K.Map Unit Unit, On Uᶜ s.graph ∧ s.act (ball 0) = C := by
    obtain ⟨a, -, e, -⟩ := exists_act_lat_off cU (Lies.compl o d)
    obtain ⟨π, -, -, e'⟩ := exists_proj_act (ball 0) (span C)
    obtain ⟨g, _, f, -, -, _, _⟩ := exists_perm_fresh t.countable cU (a.comp π).graph
    refine ⟨(perm g).onMap (a.comp π), by rw [← Hom.map_graph]; sites, ?_⟩
    rw [← move_ball g, ← move_act, act_comp, e', inf_comm]; exact (congrArg _ e).trans (Lies.fixed o f)
  obtain ⟨M, v, source, rank, dM, sub, os, ker⟩ := exists_space t.1 cU d off (by simpa [e])
  obtain ⟨z⟩ := 𝓢.g.nonempty
  replace rank : M.rank = T.rank := by simpa [rank, ← t.rank_eq z] using (excess_le_rk₂ ..).trans (rk_le_one _)
  replace e : s.act M.lat = C := by simpa [Space.lat, source]
  have le : s.act M.lat ≤ T.lat.pow Unit := by simpa [e]
  have share (l) : 𝓢.g.lenShare (pull T.toSpace s l) M.lat = T.rank * T.share 𝓢.g (fun _ => l) C := by
    rw [lenShare_pull _ le, ← t.lenShare_eq, e]; simp only [pow_unit]
  have r := t.rank_pos.le
  refine ⟨M, s, ⟨v, t.1, sub, os, le, ker, p, ?_, ?_⟩, e, rank, dM⟩ <;> simp only [share, rank] <;>
    linarith [mul_le_mul_of_nonneg_left lo r, mul_le_mul_of_nonneg_left hi r, mul_nonneg r (t.share_nonneg 𝓢.g (fun _ => k) C)]

variable (𝓢) in
def HasFactor (B : Samp K P) (θ ε z l Λ D : ℝ) (y : Frame K P × K.Mod Unit) : Prop := ∀ U : Set Site, U.Countable → ∃ C : Frame K P, C.Valid ∧
  Disjoint U C.sites ∧ (B * C.toSample₂).BalancedAt 𝓢.g θ ε (z * C.κ) ∧ (y.1.toSpace • C).hull 𝓢 l Λ (y.2 * C.lat) ≤ D

namespace Frames
variable (𝓕 : Frames 𝓢) (pa : 0 < a) (pb : 0 < b)

theorem eventually_hull_le (v : τ.Valid) (p : 0 ≤ θ) (q : 0 ≤ Λ) (e : 0 < ε) :
    ∃ η > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∀ J ≤ X.lat, X.defect 𝓢 τ.m τ.k J ≤ η → X.hull 𝓢 (τ.k + θ) Λ J ≤ θ * 𝓕.dim τ θ + ε := by
  obtain ⟨η, η0, h⟩ := 𝓕.len_le v (half_pos e)
  refine ⟨η, η0, ?_⟩
  filter_upwards [𝓕.eventually_exists v (h.and ((𝓕.hull_le_dim v p q (half_pos e)).and (𝓕.eventually_holds τ e)))] with X ⟨Y, _, h, hull, x, y⟩ J j d
  have := y.le; have := y.within
  linarith [x.hull_le_hull 𝓢 (τ.k + θ) (le_refl Λ) J Y, h J j d]

include pa pb

theorem unit_le : ∀ᶠ X in 𝓕.frames a b, X.κ * X.rank * (a * b) ≤ 2 := by
  filter_upwards [𝓕.balanced pa pb one_pos (half_pos (mul_pos pa pb)), eventually_valid] with X h x
  have h := h (twist 1 X.lat) (twist_le _ zero_le_one) (by within)
  rw [Space.share, 𝓢.w.lenShare_eq_zero (by simp), Frame.len, len_twist_self _ zero_le_one, zero_div] at h
  linarith [(le_div_iff₀ x.unit_pos).1 (by linarith : a * b / 2 ≤ 1 * rk (span X.lat) / _), rk_le_one (span X.lat)]

variable [Counted 𝓢]

theorem tendsto_κ : Tendsto Frame.κ (𝓕.frames a b) atTop := atTop_basis_Ioi' 0 |>.tendsto_right_iff.2 fun A A0 => by
  obtain ⟨t, t0, ht⟩ := exists_pos_mul_lt (lt_min (lt_min pa pb) one_pos) (A * (2 * a + 2 * b + 5) + 2)
  obtain ⟨⟨ta, tb⟩, t1⟩ : (t < a ∧ t < b) ∧ t < 1 := by simpa using (le_mul_of_one_le_left t0.le (by nlinarith)).trans_lt ht
  have v : Kind.Valid ⟨a, b, 0, t⟩ := ⟨pa, pb, le_rfl, t0.le⟩
  have lo := 𝓕.le_vol v; have hi := 𝓕.dim_le v (t := t) t0 tb.le (by simp [ta.le, tb.le, t0.le]) (by simpa using t0.le)
  simp [density, posPart_of_nonneg, ta.le, tb.le] at lo hi
  have e := mul_pos t0 t0
  filter_upwards [𝓕.eventually_exists v ((𝓕.generates v t0.le (by nlinarith) e).and ((𝓕.exists_len_le v t0.le e).and (𝓕.eventually_holds _ e)))]
    with X ⟨Y, _, gen, ⟨R, _, r, l⟩, x, y⟩
  have := y.le; have := r.le; have := r.within; have d := r.defect
  have h := 𝓢.g.lenShare_le_add_len (X.vanish fun _ => t + t) Y R
  rw [x.lenShare_eq, x.lenShare_eq, x.len_eq, Weight.IsMean.mass_eq, one_mul, mul_comm X.κ, mul_assoc, ← mul_add, mul_le_mul_iff_right₀ x.rank_pos] at h
  by_contra n
  have : X.κ * X.len Y R ≤ A * (t * t * (2 * a + 2 * b + 5)) := mul_le_mul (not_lt.1 n) (by nlinarith [mul_le_mul_of_nonneg_left t1.le e.le]) (x.len_nonneg ..) A0.le
  linarith [x.gauss_le 𝓢 0 (t + t) R, mul_lt_mul_of_pos_left (ht.trans_le (min_le_right ..)) t0]

theorem hasFactor {B : Samp K P} {r z e : ℝ} (v : τ.Valid) (hB : ∀ x, B.rank x = r) (r0 : 0 < r) (c0 : 0 < c) (z0 : 0 < z) (ε0 : 0 < ε) (e0 : 0 < e) (p : 0 < θ')
    (l : θ' ≤ θ) (q : 0 ≤ Λ) (h : ∀ᶠ X in 𝓕.frames a b, ∀ (V : Space K P) C k, V.Valid → V.toSample₂ = B → Disjoint V.sites X.sites → C ≤ X.lat → Lies V.sitesᶜ C →
      X.share 𝓢.g (fun _ => k) C ≤ c * θ' → (1 - c) * θ' * (a * b) ≤ X.hull 𝓢 (k + θ') (a * b) C → (1 - ε) * θ' * z ≤ (V • X).hull 𝓢 (k + θ') z (V.lat * C)) :
    ∀ᶠ y in 𝓕.complete τ, Lies y.1.sites y.2 → HasFactor 𝓢 B θ' (2 * ε) z (τ.k + θ) Λ (θ * 𝓕.dim (τ + ⟨a, b, 0, b⟩) θ + e) y := by
  have w : Kind.Valid ⟨a, b, 0, b⟩ := ⟨pa, pb, le_rfl, pb.le⟩
  obtain ⟨η, η0, hull⟩ := 𝓕.eventually_hull_le (v.add w) (p.le.trans l) q (half_pos e0)
  have k0 := v.k; have θ0 := p.trans_le l
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt (lt_min (half_pos e0) ε0) (Λ * (τ.k + θ) + 1)
  obtain ⟨δ₁, δ₂⟩ := lt_min_iff.1 hδ
  have : 0 ≤ Λ * (τ.k + θ) * δ := by positivity
  have vol : a * b ≤ 𝓕.vol ⟨a, b, 0, b⟩ := by simpa [density] using 𝓕.le_vol w
  have ab := mul_pos pa pb; have d0 : 0 < δ * θ' / 2 := by positivity
  have ex := 𝓕.eventually_exists w <| (𝓕.eventually_holds _ (lt_min (half_pos η0) (lt_min (mul_pos c0 p) d0))).and <|
    (𝓕.generates w p.le (ab.trans_le vol) d0).and (𝓕.le_hull' w p.le ab vol (mul_pos (mul_pos c0 p) ab))
  filter_upwards [(𝓕.tendsto_frames τ).eventually (𝓕.eventually_mul v.a v.b pa pb hull), 𝓕.eventually_holds τ (half_pos η0)] with ⟨X, Y⟩ hull ⟨x, y⟩ oY U cU
  obtain ⟨V, vV, -, -, rfl⟩ := Space.exists_off hB r0 countable_empty
  have := 𝓕.neBot_frames pa pb; have cS := cU.union (vV.countable.union x.countable)
  obtain ⟨T, t, d, hull, h, C, oC, ⟨-, holds⟩, gen, flat⟩ := exists_off (hull.and (h.and ex)) cS
  have i := holds.le; have j := y.le; have small := y.defect; dsimp only at *
  have deep := (t.gauss_le 𝓢 0 b C).trans holds.defect
  simp only [le_min_iff] at deep
  obtain ⟨M, s, maps, eq, rank, dM⟩ := exists_maps t i oC cS d p deep.2.2 gen
  simp only [disjoint_union_left] at d dM
  have := vV.lies; have := x.lies; have := maps.valid.lies; have := maps.on_sites; have κ0 := t.κ_pos
  refine ⟨⟨M, T.κ⟩, ⟨maps.valid, κ0⟩, dM.1, ?_, ?_⟩
  · have n := t.smul vV d.2.1; have top := Space.mul_le_lat vV t.1 d.2.1 le_rfl i vV.lies oC
    have a := (le_div_iff₀ n.unit_pos).1 (h V C b vV rfl d.2.1 i (Lies.compl oC d.2.1) deep.2.1 (by linarith))
    have b := (maps.mul vV dM.2.1).le_hull top (twist_le _ (by positivity : 0 ≤ b + θ')) (by within) (mul_pos z0 κ0).le
    rw [len_of_le (le_sup_of_le_left (by rw [maps.act_lat vV dM.2.1, eq, pow_unit]; rfl)), 𝓢.g.lenShare_eq_zero (by simp)] at b
    rw [← Space.toSample_mul vV maps.valid dM.2.1, Samp.BalancedAt, hullAt_space (vV.mul maps.valid dM.2.1), le_div_iff₀ p]
    simp only [(vV.mul maps.valid dM.2.1).rank_toSample, Weight.const, Weight.IsMean.mass_eq, Nat.card_unique, Nat.cast_one, toSpace_smul, κ_smul, Space.mul_rank, rank] at a b ⊢
    linarith [mul_le_mul_of_nonneg_left (by linarith : δ ≤ ε) (mul_pos (mul_pos z0 p) (mul_pos κ0 (mul_pos vV.rank_pos t.rank_pos))).le]
  have n := t.smul x.1 d.2.2; have top := Space.mul_le_lat x.1 t.1 d.2.2 j i oY oC
  have a := (div_le_iff₀ n.unit_pos).1 <| hull d.2.2 _ top <| by
    have a := Frame.share_mul_le t x.1 d.2.2 j i oY (Lies.compl oC d.2.2) 𝓢.w (fun z => τ.m (𝓢.plane z)) fun _ => 0
    have b := Frame.share_mul_le t x.1 d.2.2 j i oY (Lies.compl oC d.2.2) 𝓢.g (fun _ => τ.k) fun _ => b
    exact (add_le_add a b).trans ((add_add_add_comm ..).trans_le ((add_le_add small (holds.defect.trans (min_le_left ..))).trans_eq (add_halves η)))
  have b := ((maps.mono (by linarith : θ' ≤ τ.k + θ)).mul x.1 dM.2.2).hull_le (Space.mul_le_lat x.1 maps.valid dM.2.2 j le_rfl oY maps.valid.lies)
    (by have := dM.2.2; rw [mul_eq_smul, act_smul .., eq, pow_unit]; rfl) top (mul_nonneg q κ0.le)
  rw [← add_assoc, add_comm _ τ.k] at b; rw [Frame.hull]
  simp only [Nat.card_unique, Nat.cast_one, toSpace_smul, κ_smul, Space.mul_rank, rank, Kind.add_k] at a b ⊢
  have u := mul_pos κ0 (mul_pos x.rank_pos t.rank_pos)
  rw [div_le_iff₀ u]; linarith [mul_le_mul_of_nonneg_left (by linarith : Λ * (τ.k + θ) * δ ≤ e / 2) u.le]

end Frames
end RankTwoForms.Heights.Complete
