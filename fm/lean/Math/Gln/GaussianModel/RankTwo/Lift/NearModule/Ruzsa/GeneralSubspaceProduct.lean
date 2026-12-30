import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.BalancedFrameSplitting
import Gln.GaussianModel.RankTwo.Foundations.Cuts.LatticeCuts

namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Heights Heights.Space Set
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {U : Set P} {S S' : Set Site} {θ κ μ μ' a a' τ e : ℝ}
  {Y W R R' R₂ Γ Γ' : K.Sub Unit} {T O F F' C C' : Space K P} {X J : K.Mod Unit}

structure General (F : Space K P) (S : Set Site) (R : K.Sub Unit) (ρ η : ℝ) (Γ : K.Sub Unit) : Prop where
  on_sites : On S Γ
  rk_le : rk Γ ≤ ρ * F.rank
  hall {X : K.Mod Unit} {W : K.Sub Unit} {θ U} : 0 ≤ θ → X ≤ lat W → Lies U X → Disjoint S U → On U W → Indep W R → On (F.sites ∪ U) R →
    ∃ I ≤ X, X ≲ I ∧ Lies U I ∧ ρ * F.rank * len X I + len I (modulo θ R) ≤ len (X ⊓ sub Γ) (modulo θ R) + ρ * F.rank * η * θ * rk W

structure IsCore (v : Weight P) (θ e κ : ℝ) (T O : Space K P) (Y W : K.Sub Unit) : Prop where
  frame : T.Valid
  valid : O.Valid
  disjoint : Disjoint T.sites O.sites
  le : Y ≤ T.source ⊓ W
  le' : W ≤ O.source
  on_sites : On (T.sites ∪ O.sites) Y
  on_sites' : On O.sites W
  pos : 0 < rk W
  hull : ∀ I ≤ lat Y, lat Y ≲ I → 2 * (κ * T.rank * rk W) * (θ * (1 - e) - (T * O).share v (fun _ => θ) I) ≤ len (lat Y) I

structure HasUnitSideAlong (v : Weight P) (θ e κ : ℝ) (T O : Space K P) (Y : K.Sub Unit) (U : Set P) (F F' C : Space K P) (a μ : ℝ) (R : K.Sub Unit) : Prop where
  block : F.Valid
  source : F.source = ⊤
  later : C.Valid
  off : Disjoint (T.sites ∪ O.sites) F.sites
  off' : Disjoint (T.sites ∪ O.sites) C.sites
  apart : Disjoint F.sites C.sites
  apart' : Disjoint F'.sites C.sites
  pos : 0 < a
  pos' : 0 < μ
  mixed : (F * C).toSample₂.BalancedAt v θ e (a * μ)
  both : ∃ Z, Full (T * O * C) Z ∧ (T * O * C).share v (fun _ => θ) Z ≤ θ * e ∧ ∀ I ≤ lat Y, Lies (T * O).sites I →
    len (I * C.lat) Z ≤ μ * ((T * O).rank * C.rank) * ((T * O).share v (fun _ => θ) I + 2 * (T * O).share v (depthOn θ Uᶜ) I + θ * e)
  page : ∃ Z, Full (T * O * C) Z ∧ (T * O * C).share v (depthOn θ U) Z ≤ θ * e ∧ ∀ I ≤ lat Y, Lies (T * O).sites I →
    len (I * C.lat) Z ≤ μ * ((T * O).rank * C.rank) * ((T * O).share v (depthOn θ U) I + θ * e)
  wide : (T * F' * C).toSample₂.BalancedAt v θ e (2 * μ) ∧ ∃ R, (T * F' * C).IsRel v R e (2 * μ)
  balanced : (T * F).toSample₂.BalancedAt v θ e (2 * a * κ)
  rel : (T * F).IsRel v R e (2 * a * κ)
  le : R ≤ T.source
  splits : ∃ J, Splits (T * F) v U θ (2 * a * κ) e J

namespace IsCore
variable (h : IsCore v θ e κ T O Y W)
include h

theorem part : Part (T * O) (lat Y) := ⟨h.frame.mul h.valid h.disjoint, lat_mono (h.le.trans (inf_le_inf_left _ h.le')), by have := h.on_sites; simp only [mul_sites]; sites⟩

theorem le_inf : lat Y ≤ T.lat ⊓ sub W := _root_.le_inf (lat_mono (h.le.trans inf_le_left)) (inf_le_of_left_le (sub.mono (h.le.trans inf_le_right)))

theorem exists_full (j : Full (T * F) J) (d : Disjoint (T.sites ∪ O.sites) F.sites) :
    ∃ J', Full (T * O * F) J' ∧ (∀ m, (T * O * F).share v m J' = (T * F).share v m J) ∧ ∀ I ≤ lat Y, len I J' = len I J := by
  have := h.disjoint; have := h.valid.source_on; have : Lies (T.sites ∪ F.sites) J := j.lies
  have d : Disjoint (T.sites ∪ F.sites) O.sites := by sites
  rw [mul_right_comm]
  refine ⟨_, j.times h.valid d, j.share_times h.valid d v, fun I i => ?_⟩
  rw [mul_lat, len_inf_of_le (i.trans (h.le_inf.trans (inf_le_of_right_le (sub.mono h.le'))))]

variable [v.IsMean] (w : HasUnitSideAlong v θ e κ T O Y U F F' C a μ R) (p : 0 < θ) (k0 : 0 < κ) (t0 : 0 < τ)
include w p k0 t0

theorem exists_other (small : e ≤ τ ^ 2) (t1 : τ ≤ 1 / 2) : ∃ X ≤ lat Y, lat Y ≲ X ∧ Lies (T * O).sites X ∧ (T * O).share v (depthOn θ U) X ≤ 6 * θ * τ ∧
    len (lat Y) X ≤ 2 * (κ * T.rank * rk W) * θ * (v.prob U + 4 * τ) ∧
      ∃ J, Full (T * F) J ∧ (T * F).share v (depthOn θ U) J ≤ θ * e ∧ len X J ≤ a * F.rank * (κ * T.rank * rk W) * θ * (18 * τ) := by
  obtain ⟨⟨J, j⟩, Z, z, sz, mult⟩ := And.intro w.splits w.page
  obtain ⟨J', j', sj, eq⟩ := h.exists_full j.toFull w.off
  have := w.pos; have := w.pos'; have := h.pos; have := h.frame.rank_pos; have := w.block.rank_pos; have := w.later.rank_pos; have := h.part.valid.rank_pos
  have one : e ≤ τ := by nlinarith
  obtain ⟨X, x, u, o, s, k⟩ := h.part.ruzsa (τ := τ) w.block w.later w.off w.off' w.apart j' z (depthOn_mem p U) w.mixed ((sj _).trans_le j.share) sz
    (fun I i o => by linear_combination mult I i o + μ * (T * O).rank * C.rank * θ * (small + 2 * τ * t0)) small (by linarith)
  have k := k _ le_rfl .rfl h.part.lies
  simp only [Space.lat, w.source, lat_top, mul_ball_eq, twist_zero, len_self, eq X x, eq _ le_rfl] at k
  have hi : len (lat Y) J ≤ rk W * (2 * a * κ * (T.rank * F.rank) * θ * (v.prob U + e)) := by
    have := h.disjoint; have := w.off; have := h.on_sites'; have := h.frame.lies; have : Lies (T.sites ∪ F.sites) J := j.lies
    have a := j.length; have b := j.within
    simp only [Space.lat, mul_source, w.source, inf_top_eq, mul_rank] at a b
    grw [len_mono_left h.le_inf J, len_inf_apart, a]
  have lo : 2 * (κ * T.rank * rk W) * θ * (v.prob U - 7 * τ) ≤ len (lat Y) X := by
    have b := h.part.valid.share_le v (x.trans h.part.le) fun z => (depthOn_mem p Uᶜ z).1
    rw [mean_depthOn] at b
    linear_combination h.hull X x u + 2 * (κ * T.rank * rk W) * (s + b - share_depthOn_add_share_depthOn_compl v θ U (x.trans h.part.le) + θ * (one + prob_add_prob_compl₂ v U))
  have t2 : 0 < 1 - τ := by linarith
  refine ⟨X, x, u, o, s, le_of_mul_le_mul_left (a := (1 - τ) * a * F.rank) ?_ (by positivity), J, j.toFull, j.share, ?_⟩
  · linear_combination k + hi + len_nonneg X J + a * F.rank * (2 * (κ * T.rank * rk W)) * θ * (one + τ * (v.prob_le_one U + 4 * t1))
  · linear_combination k + hi + (1 - τ) * a * F.rank * lo + a * F.rank * (2 * (κ * T.rank * rk W)) * θ * (one + τ * (v.prob_le_one U + 7 * t0))

variable (w' : HasUnitSideAlong v θ e κ T O Y Uᶜ F' F C' a' μ' R') (d : Disjoint F.sites F'.sites) (g' : General F' S' R₂ (a' / 2) (τ * (2 * a * κ * T.rank * F.rank)) Γ')
  (o' : Disjoint S' (T.sites ∪ O.sites ∪ F.sites)) (r : (T * F * F').IsRel v R₂ e (a * a' * κ)) (le : R₂ ≤ T.source) (t1 : τ ≤ 1) (e0 : 0 ≤ e)
include w' d g' o' r le t1 e0

theorem le_len_frame (small : e ≤ τ ^ 2) : a * a' * κ * (T.rank * F.rank * F'.rank) * θ * (1 - 9 * τ) ≤ len (T.lat ⊓ sub Γ') (modulo θ R₂) := by
  obtain ⟨b, Z, z⟩ := w'.wide
  have := w.pos; have := w'.pos; have := w'.pos'; have := h.frame.rank_pos; have := w.block.rank_pos; have := w'.block.rank_pos; have := w'.later.rank_pos
  have n := w.rel.valid; have := n.rank_pos; have := w'.off; have := w'.off'; have := w'.apart'
  have tf : (T * F).lat = T.lat := by simp [Space.lat, w.source]
  obtain ⟨I, i, u, o, k⟩ := g'.hall (X := (T * F).lat) (W := ⊤) (U := T.sites ∪ F.sites) p.le (lat_mono le_top) n.lies (by sites) (by sites) (by sites)
    (union_comm .. ▸ r.on_sites)
  have s := (Full.lat n).expands (ρ := a' / 2) (μ := 2 * μ') (h := 1 - e) (Λ := 2 * a * κ * (T * F).rank) w'.block w'.later (by simp only [mul_sites]; sites)
    (by simp only [mul_sites]; sites) w'.apart (.zero r θ) (.zero z θ) (fun _ => ⟨p.le, le_rfl⟩) (by convert w'.mixed using 1; ring)
    (r.share_zero fun _ => le_rfl) (z.share_zero fun _ => le_rfl)
    (fun I i o => (len_zero_le z b (Part.times ⟨n, i, o⟩ w'.later (by simp only [mul_sites]; sites)).le).trans (by
      rw [mul_rank _ C', Part.share_times ⟨n, i, o⟩ w'.later (by simp only [mul_sites]; sites)]; gcongr)) small t1
    (fun I i u => by simpa [mul_sub, sub_right_comm] using n.le_len w.balanced (fun _ => ⟨p.le, le_rfl⟩) i u) i u o (by linarith)
  rw [show I * F'.lat = I by simp [Space.lat, w'.source], ← len_modulo (by simpa [w.source, w'.source]) (by simpa [Space.lat, w'.source] using i)] at s
  rw [mul_rank] at s; rw [tf] at s k
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at k
  linear_combination s + k + a * a' * κ * (T.rank * F.rank * F'.rank) * θ * (small + τ * t1)

theorem fills (g : General F S R a (τ * (2 * κ * T.rank)) Γ) (o : Disjoint S (T.sites ∪ O.sites ∪ F'.sites ∪ S')) (le' : R ≤ R₂) (small : e ≤ (τ ^ 2 / 5) ^ 2) :
    ∃ J, Full (T * F * F') J ∧ (T * F * F').share v (depthOn θ Uᶜ) J ≤ θ * e ∧
      rk W * (a * a' * κ * (T.rank * F.rank * F'.rank) * θ * (v.prob U - 23 * τ)) ≤ len (lat Y ⊓ sub (Γ ⊓ Γ') ⊓ J) (modulo θ R₂) := by
  have sq : τ ^ 2 ≤ τ := by nlinarith only [t0, t1]
  have one : e ≤ τ ^ 2 / 5 := by nlinarith only [small, sq, t1, sq_nonneg τ]
  have two : e ≤ τ ^ 2 := by linarith only [one, sq_nonneg τ]
  obtain ⟨X, x, u, lies, s, co, J, j, sj, lj⟩ := h.exists_other w' p k0 (by positivity) small (by linarith only [sq, t1])
  have frame := h.le_len_frame w p k0 t0 w' d g' o' r le t1 e0 two
  have := w.pos; have := w'.pos; have := w.pos'; have := h.pos; have := h.frame.rank_pos; have := w.block.rank_pos; have := w'.block.rank_pos
  have := h.disjoint; have := w.off; have := w'.off; have := h.on_sites'; have := h.frame.lies; have := g.on_sites; have := g'.on_sites
  have : On (T.sites ∪ F.sites) R := w.rel.on_sites
  have : On (T.sites ∪ F.sites ∪ F'.sites) R₂ := r.on_sites
  have : Lies (T.sites ∪ F'.sites) J := j.lies
  rw [mul_sites] at lies
  have xl := x.trans h.le_inf
  have tf : (T * F).lat = T.lat := by simp [Space.lat, w.source]
  have first : 2 * a * κ * (T.rank * F.rank) * rk W * θ * (v.prob U - 9 * τ) ≤ len (X ⊓ sub Γ) (modulo θ R) := by
    obtain ⟨Z, z, sz, mult⟩ := w.both
    obtain ⟨J, j, sj, eq⟩ := h.exists_full (.zero w.rel θ) w.off
    obtain ⟨I, i, u', o, k⟩ := g.hall (W := W) p.le (x.trans (lat_mono (h.le.trans inf_le_right))) lies (by sites) (by sites) (by sites) (by sites)
    have := w.later.rank_pos; have := h.part.valid.rank_pos; have xn := x.trans h.part.le
    have s := Part.expands (τ := τ) (h := v.prob U - τ) (Λ := 2 * (κ * T.rank * rk W)) w.block w.later w.off w.off' w.apart j z (fun _ => ⟨p.le, le_rfl⟩)
      ⟨h.part.valid, xn, lies⟩ w.mixed ((sj _).trans_le (w.rel.share_zero fun _ => le_rfl)) sz (fun I i o => by
        linear_combination mult I (i.trans x) o + μ * (T * O).rank * C.rank * (2 * s + θ * (one + 2 / 5 * τ * t0) +
          2 * h.part.valid.share_mono v i (fun z => le_refl (depthOn θ Uᶜ z)) xn.within)) two t1
      (fun I i u' => by
        linear_combination h.hull I (i.trans x) (u.trans u') + co - len_add i x (u.trans u') + 2 * (κ * T.rank * rk W) * θ * (prob_add_prob_compl₂ v U + one + sq))
      i u' o (by linarith only [v.prob_le_one U, t0])
    rw [show I * F.lat = I by simp [Space.lat, w.source], eq I (i.trans x), ← len_modulo (by simpa [w.source] using w.le) (tf ▸ i.trans (xl.trans inf_le_left))] at s
    linear_combination s + k
  have hi := w.rel.len_zero θ
  rw [← len_modulo (by simpa [w.source] using w.le) le_rfl, tf, mul_rank] at hi
  have h₁ := len_eq_of_le_left (inf_le_of_left_le (b := sub Γ) xl) (modulo θ R)
  have h₂ := len_triangle (T.lat ⊓ sub W ⊓ sub Γ') ((X ⊓ sub Γ ⊔ modulo θ R) ⊓ sub Γ') (modulo θ R₂) (by within) (by within [sub.mono le'])
  rw [len_inf_apart] at h₁
  rw [len_inf_of_le inf_le_right, len_inf_apart (R := X ⊓ sub Γ ⊔ modulo θ R), inf_right_comm T.lat, len_inf_apart (M := W) (R := modulo θ R₂),
    ← mul_lat (I := _ ⊔ _), sup_mul_eq, mul_lat, mul_lat, len_sup_of_le (inf_le_of_left_le (sup_le_sup_right (sub.mono le') _))] at h₂
  have within : X ≲ J := (xl.trans inf_le_left).trans_within (by simpa [Space.lat, w'.source] using j.within)
  have h₃ := len_triangle (X ⊓ sub Γ ⊓ sub Γ') (lat Y ⊓ sub (Γ ⊓ Γ') ⊓ J) (modulo θ R₂) (by rw [Hom.map_inf]; within)
  have h₄ := len_mono_left (inf_le_left (a := X ⊓ sub Γ) (b := sub Γ')) J
  rw [len_inf_apart (Y := X)] at h₄
  rw [inf_comm _ J, len_inf_of_le (by rw [Hom.map_inf, inf_assoc]; exact inf_le_inf_right _ x), inf_comm J] at h₃
  have d : Disjoint (T.sites ∪ F'.sites) F.sites := by sites
  have one : J * F.lat = J := by simp [Space.lat, w.source]
  rw [mul_right_comm T]
  refine ⟨J, one ▸ j.times w.block d, (one ▸ j.share_times w.block d v _).trans_le sj, ?_⟩
  linear_combination rk W * frame + h₂ + h₃ + h₄ + mul_le_mul_of_nonneg_right g.rk_le (len_nonneg X J) + a * F.rank * lj +
    mul_le_mul_of_nonneg_right g'.rk_le (len_nonneg (T.lat ⊓ sub W) (X ⊓ sub Γ ⊔ modulo θ R)) + a' / 2 * F'.rank * (first + rk W * hi - h₁) +
    rk W * a * a' * κ * (T.rank * F.rank * F'.rank) * θ * (two + 23 / 5 * sq + 2 / 5 * t0)

end IsCore
end RankTwoForms.Lift.Near
