import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Defs

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

variable {K : Lin} {P : Type} {X T : Frame K P} {V : Space K P}

@[simp] theorem toSpace_smul : (V • X).toSpace = V * X.toSpace := rfl
@[simp] theorem κ_smul : (V • X).κ = X.κ := rfl

instance : MulAction (Space K P) (Frame K P) where
  one_smul X := congrArg (Frame.mk · X.κ) (one_mul _)
  mul_smul _ _ X := congrArg (Frame.mk · X.κ) (mul_assoc ..)

variable [Tensor K] [ValuedField K] {𝓢 : Surface K P} {a b c k ε η H : ℝ} {m : Level} {J R Y : K.Mod Unit}

namespace Frame
variable (v : V.Valid) (x : X.Valid) (d : Disjoint V.sites X.sites)
include v x d

theorem lat_smul : (V • X).lat = V.lat * X.lat := Space.lat_mul v x.1 d

theorem defect_left (o : Lies V.sitesᶜ Y) (w : Y ≲ X.lat := by within) : (V • X).defect 𝓢 m k (V.lat * Y) = X.defect 𝓢 m k Y :=
  congrArg₂ _ (Space.share_mul_left v x.1 d _ _ o w) (Space.share_mul_left v x.1 d _ _ o w)

omit v x d in
theorem defect_right (x : X.Valid) (t : T.Valid) (d : Disjoint X.sites T.sites) (o : Lies T.sitesᶜ Y) (w : Y ≲ X.lat := by within) :
    (X.toSpace • T).defect 𝓢 m k (Y * T.lat) = X.defect 𝓢 m k Y :=
  congrArg₂ _ (Space.share_mul_right x.1 t.1 d _ _ o w) (Space.share_mul_right x.1 t.1 d _ _ o w)

end Frame

variable (𝓢) in
structure Frame.Spans (T X : Frame K P) (H ε : ℝ) (R : K.Mod Unit) : Prop where
  le : R ≤ (X.toSpace • T).lat
  within : (X.toSpace • T).lat ≲ R
  lies : Lies (X.sites ∪ T.sites) R
  defect : (X.toSpace • T).defect 𝓢 H H R ≤ ε
  len : ∀ J ≤ X.lat, X.lat ≲ J → Lies T.sitesᶜ J → (X.toSpace • T).len (X.toSpace • T).lat (J * T.lat ⊔ R) ≤ X.len X.lat J + ε

theorem Frame.Spans.holds (s : T.Spans 𝓢 X H η R) (x : X.Valid) (t : T.Valid) (d : Disjoint X.sites T.sites) (h : X.Holds 𝓢 m k c ε Y)
    (o : Lies T.sitesᶜ Y) (hm : m ≤ H) (hk : k ≤ H) : (X.toSpace • T).Holds 𝓢 m k c (ε + η) (Y * T.lat ⊔ R) := by
  have n := t.smul x.1 d; have := x.lies; have := t.lies; have := s.le; have := h.le
  have i : Y * T.lat ≤ (X.toSpace • T).lat := by rw [lat_smul x.1 t d]; gcongr
  refine ⟨sup_le i s.le, by within [s.within], (n.defect_sup_le 𝓢 ..).trans ?_, by linarith [s.len Y h.le h.within o, h.len]⟩
  rw [defect_right x t d o]; exact add_le_add h.defect ((n.defect_mono 𝓢 le_rfl hm hk).trans s.defect)

namespace Frames
variable (𝓕 : Frames 𝓢) (pa : 0 < a) (pb : 0 < b)
include pa pb

theorem spans (p : 0 < H) (e : 0 < ε) : ∀ᶠ y in 𝓕.pairs a b, ∃ R, y.2.Spans 𝓢 y.1 H ε R := by
  have C0 : 0 < a * b * H := by positivity
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt (half_pos e) (a * b * H)
  obtain ⟨E, E0, hE⟩ := exists_pos_mul_lt (mul_pos δ0 (half_pos e)) (1 + δ)
  obtain ⟨s, s0, hs⟩ := exists_pos_mul_lt (lt_min E0 one_pos) (a * b * H + 2 * (a * b) + 2)
  obtain ⟨hs, s1⟩ := lt_min_iff.1 hs
  have ab := mul_pos (mul_pos pa pb) s0; have Cs := mul_pos C0 s0
  replace s1 : s < 1 := by linarith
  have ss : s * s ≤ s := by nlinarith
  have Eε : E ≤ ε := by nlinarith
  filter_upwards [𝓕.eventually_base pa pb (𝓕.exists_relations pa pb p.le (mul_pos s0 s0)), 𝓕.eventually_fst (𝓕.balanced pa pb p s0),
    𝓕.keeps_points pa pb (t := 1 - s) H ⟨by linarith, by linarith⟩ (mul_pos s0 s0), 𝓕.valid_pairs a b] with ⟨X, T⟩ ⟨R, o, r⟩ bal keeps ⟨x, t, d⟩
  dsimp only at *
  have n := t.smul x.1 d; have := x.lies; have := t.lies; have eq := Frame.lat_smul x.1 t d
  have w : X.lat * T.lat ≲ R := eq ▸ r.within
  have := x.κ_pos; have := t.κ_pos; have := x.rank_pos; have := t.rank_pos
  have pen : IsPencil T.sites T.lat X.lat R := ⟨t.countable, by rwa [← mul_eq_smul, mul_comm], by sites, by sites⟩
  obtain ⟨Y, y⟩ := pen.exists_isHallMin ((1 + δ) * (T.κ * T.rank / X.κ))
  have := y.le; have := y.within; have := y.off
  let N := X.toSpace • T
  have ratio (A B : K.Mod Unit) : (1 + δ) * (T.κ * T.rank / X.κ) * len A B / (N.κ * N.rank) = (1 + δ) * X.len A B := by
    simp only [N, Frame.len, κ_smul, toSpace_smul, Space.mul_rank]; field_simp
  have cost : (1 + δ) * X.len X.lat Y + N.len (Y * T.lat) R ≤ N.len N.lat R := by
    rw [← ratio, eq, mul_comm Y, mul_comm X.lat]
    exact (add_div ..).ge.trans (div_le_div_of_nonneg_right (y.eq.trans_le (pen.hallLen_le_len _)) n.unit_pos.le)
  have split : N.len N.lat R = N.len N.lat (Y * T.lat ⊔ R) + N.len (Y * T.lat) R := by
    rw [eq, mul_comm Y, mul_comm X.lat]; exact (congrArg (· / _) (pen.len_eq y.le)).trans (add_div ..)
  have total : N.len N.lat R ≤ _ := r.len
  have small : N.len N.lat (Y * T.lat ⊔ R) ≤ ε / 2 := by
    obtain ⟨J, i, j, -, sh, ln⟩ := keeps d Y y.le y.off R (eq ▸ r.le) w
    have sh : X.share 𝓢.w (fun _ => H) J ≤ 2 * s := le_of_mul_le_mul_left (by
      have := (n.points_le 𝓢 H H R (by within [r.le])).trans r.defect
      simp only [MeasureTheory.SimpleFunc.const_apply] at sh this; linarith) s0
    have low : a * b * H - X.len X.lat Y - 2 * (a * b) * s - s ≤ X.len Y J := by
      linarith [bal J (i.trans y.le) (by within), x.len_triangle X.lat Y J, mul_le_mul_of_nonneg_left sh (mul_pos pa pb).le]
    have u := x.len_nonneg X.lat Y
    have low : a * b * H + s - X.len X.lat Y - E ≤ N.len (Y * T.lat) R := by
      linarith [mul_le_mul_of_nonneg_left low (sub_pos.2 s1).le, n.len_nonneg (J * T.lat) R, mul_nonneg u s0.le, mul_pos ab s0, mul_pos s0 s0]
    refine le_of_mul_le_mul_left ?_ δ0
    linarith [mul_le_mul_of_nonneg_left (by linarith : N.len N.lat (Y * T.lat ⊔ R) ≤ X.len X.lat Y + E) δ0.le]
  have := r.within
  refine ⟨R, r.le, r.within, o, by linarith [r.defect], fun J i j o => ?_⟩
  rcases le_total (a * b * H) (X.len X.lat J) with h | h
  · linarith [n.len_mono (le_refl N.lat) (le_sup_right (a := J * T.lat)) r.within]
  have grow := div_le_div_of_nonneg_right (y.hasRatio (Y ⊓ J) inf_le_left (by within) (by sites)) n.unit_pos.le
  rw [len_inf, ratio, ← mul_eq_smul, ← mul_eq_smul, mul_comm T.lat, mul_comm T.lat] at grow
  have : Y * T.lat ≤ X.lat * T.lat := by gcongr
  have step : N.len (Y * T.lat ⊔ R) (J * T.lat ⊔ R) ≤ (1 + δ) * X.len X.lat J := by
    rw [Frame.len, len_sup_of_le le_sup_right]
    exact (n.len_mono le_rfl (sup_le_sup_right (by gcongr; exact inf_le_right) R)).trans (grow.trans (by gcongr; exact x.len_mono y.le le_rfl))
  linarith [n.len_triangle N.lat (Y * T.lat ⊔ R) (J * T.lat ⊔ R), mul_le_mul_of_nonneg_left h δ0.le]

theorem descends (m k) {s} (o : s ∈ Set.Ioo (0 : ℝ) 1) (e : 0 < η) : ∀ᶠ y in 𝓕.pairs a b, letI X := y.1; letI N := X.toSpace • y.2
    ∀ J ≤ N.lat, N.lat ≲ J → ∃ Y ≤ X.lat, X.lat ≲ Y ∧ s * X.defect 𝓢 m k Y ≤ N.defect 𝓢 m k J + 2 * η ∧ (1 - s) * X.len X.lat Y ≤ N.len N.lat J := by
  have m1 : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 o.2, sub_lt_self _ o.1⟩
  filter_upwards [𝓕.keeps_points pa pb m m1 e, 𝓕.keeps_gauss pa pb k m1 e .one 𝓕.pad_one, 𝓕.valid_pairs a b] with ⟨X, T⟩ h h' ⟨x, t, d⟩ J j v
  dsimp only at *
  rw [Frame.lat_smul x.1 t d] at j v ⊢; rw [one_smul] at h'
  obtain ⟨Y, i, w, y, sh, ln⟩ := h d X.lat le_rfl (by sites [x.lies]) J j v
  obtain ⟨Z, i', w', -, sh', ln'⟩ := h' (by simp) d Y i y J j v
  refine ⟨Z, i'.trans i, w.trans w', ?_, ?_⟩
  · unfold Frame.defect; linarith [mul_le_mul_of_nonneg_left (x.share_mono 𝓢.w i' (fun z => le_refl (m (𝓢.plane z)))) o.1.le]
  · linarith [mul_le_mul_of_nonneg_left (x.len_triangle X.lat Y Z) m1.1.le, (t.smul x.1 d).len_nonneg (Z * T.lat) J]

end Frames
end RankTwoForms.Heights.Complete
