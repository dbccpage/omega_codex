import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.AmbientSystem
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.PetridisInequality

namespace RankTwoForms.Component.Ruzsa.AmbientSystem.Valid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) {X C V Z : AmbientSystem K P} {Y J : K.Mod Unit} {f : P → ℝ} {δ μ ν ε t c Λ Λ' : ℝ}
  (x : X.Valid)
include x

theorem petridis (z : C.Valid) (v : V.Valid) (d : Disjoint X.sites C.sites) (d' : Disjoint (X * C).sites V.sites) (l : Y ≤ X.lat) (y : Lies X.sites Y)
    (j : J ≤ (X * V).lat) (o : Lies (X * V).sites J) (n : Y * V.lat ≲ J) (p : 0 ≤ c) (b : Bdd f := by fun_prop) :
    ∃ Y' ≤ Y, Y ≲ Y' ∧ Lies X.sites Y' ∧ c * (len Y Y' / X.rank) ≤ len (Y * V.lat) J / (X * V).rank ∧ ∀ Λ ≥ 0, ∀ ν ∈ Set.Icc 0 (c * Λ),
      (X * C * V).hull w f ν (Y' * C.lat * V.lat) ≤ c * (X * C).hull w f Λ (Y' * C.lat) + ν * (X * V).share w f J := by
  have ⟨dx, dc⟩ := Set.disjoint_union_left.1 d'
  have lv := v.lies; have lc := z.lies; have := x.pos; have := v.pos; have := z.pos
  rw [mul_sites] at o
  have pen : IsPencil V.sites V.lat Y J := ⟨v.countable, by rwa [mul_comm] at n, lv, by sites⟩
  obtain ⟨Y', h⟩ := pen.exists_isHallMin (c * V.rank)
  have y' : Lies X.sites Y' := h.lies y (by sites)
  refine ⟨Y', h.le, h.within, y', ?_, fun Λ q ν ⟨n0, n1⟩ => ?_⟩
  · have := h.eq.trans_le (pen.hallLen_le_len _)
    rw [mul_rank, mul_comm Y, mul_eq_smul]; field_simp; linarith [len_nonneg (V.lat • Y') J]
  have xc := x.mul z d; have xv := x.mul v dx; have all := xc.mul v d'; have := all.pos
  have i := x.mul_le z d (h.le.trans l) (by sites)
  obtain ⟨R, r, u, e, s⟩ := xc.exists_min w f i.within q
  have s : Lies (X.sites ∪ C.sites) R := s subset_rfl (by sites)
  have main := h.petridis (Z := C.lat) (V := R) (by rwa [mul_comm] at r) (by rwa [mul_comm] at u) (b := z.bounded)
  simp only [← mul_eq_smul, mul_comm V.lat, mul_comm C.lat] at main
  have dv : Disjoint (X * V).sites C.sites := Set.disjoint_union_left.2 ⟨d, dc.symm⟩
  have i₁ := xc.mul_le v d' (r.trans i) (by sites)
  have i₂ := xv.mul_le z dv j (by sites)
  have e₂ := xv.share_mul w (f := f) z dv j.within (by sites)
  rw [mul_right_comm X] at i₂ e₂
  grw [all.hull_le w (sup_le i₁ i₂).within ((u.mul .rfl).trans_le le_sup_left) n0, all.share_sup_le w i₁.within i₂.within, e₂,
    xc.share_mul w v d' (r.trans i).within (by sites), main, ← e]
  have : c * V.rank * len (Y' * C.lat) R / (X * C * V).rank = c * (len (Y' * C.lat) R / (X * C).rank) := by simp only [mul_rank]; field_simp
  linear_combination this + mul_le_mul_of_nonneg_right n1 (xc.share_nonneg w (f := f) (r.trans i).within)

theorem ruzsa [w.IsMean] (z : C.Valid) (v : V.Valid) (d : Disjoint X.sites C.sites) (d' : Disjoint (X * C).sites V.sites)
    (lo : (X * C).Low w δ μ ε) (hi : (X * C).High w δ μ ε) (wide : (C * V).Low w δ ν ε) (l : Y ≤ X.lat) (y : Lies X.sites Y)
    (e : c * μ = (1 - t) * ν) (t1 : t ≤ 1 / 2) (e' : c * Λ = t * Λ') (p : 0 < δ := by positivity) (c0 : 0 ≤ c := by positivity)
    (m0 : 0 ≤ μ := by positivity) (n0 : 0 < ν := by positivity) (q : 0 ≤ Λ := by positivity) (q' : 0 ≤ Λ' := by positivity)
    (e0 : 0 ≤ ε := by positivity) :
    c * X.hull w (fun _ => δ) Λ Y ≤ (X * V).hull w (fun _ => δ) Λ' (Y * V.lat) + 3 * ε * δ * Λ' := by
  have ⟨dx, dc⟩ := Set.disjoint_union_left.1 d'
  have := v.lies
  have i := x.mul_le v dx l (by sites)
  obtain ⟨J, j, n, eq, o⟩ := (x.mul v dx).exists_min w (fun _ => δ) i.within q'
  obtain ⟨Y', l', n', y', a, b⟩ := x.petridis w (f := fun _ => δ) z v d d' l y (j.trans i) (o subset_rfl (by rw [mul_sites]; sites)) n c0
  replace l' := l'.trans l
  have b := b (2 * μ) (by positivity) ν ⟨n0.le, by nlinarith⟩
  have up := (x.mul z d).hull_le_share w lo hi (x.mul_le z d l' (by sites)) p.le m0
  rw [x.share_mul w z d l'.within (by sites)] at up
  have down := x.le_hull_mul w (z.mul v dc) (Set.disjoint_union_right.2 ⟨d, dx⟩) wide l' (by rw [mul_sites]; sites) p n0.le
  rw [← mul_assoc X, mul_lat, ← mul_assoc Y'] at down
  have t0 : t * X.share w (fun _ => δ) Y' ≤ (X * V).share w (fun _ => δ) J + (3 - 2 * t) * ε * δ := le_of_mul_le_mul_left (by
    linear_combination down + b + c * up + (X.share w (fun _ => δ) Y' + 2 * ε * δ) * e) n0
  have : 0 ≤ c * Λ * ε * δ := by positivity
  grw [x.hull_le w l'.within n' q, ← eq]
  linear_combination a + Λ' * t0 + (X.share w (fun _ => δ) Y' + 2 * ε * δ) * e' + 2 * this

theorem newton_step (v : V.Valid) (d : Disjoint X.sites V.sites) (top : V.lat = 1) (l : Y ≤ X.lat) (y : Lies V.sitesᶜ Y) (j : J ≤ Y) (p : 0 ≤ Λ)
    (q : 0 ≤ Λ') (b : Bdd f := by fun_prop) :
    X.hull w f Λ J + V.rank * (X * V).hull w f Λ' Y ≤ X.hull w f (Λ + V.rank * Λ') Y + V.rank * Λ' * (X * V).share w f J := by
  have := v.pos; have := x.pos; have xv := x.mul v d
  have e : (X * V).lat = X.lat := by rw [mul_lat, top, mul_one]
  obtain ⟨R, r, n, eq, o⟩ := x.exists_min w f l.within (Λ := Λ + V.rank * Λ') (by positivity)
  have s := x.share_mul w (f := f) v d (r.trans l).within (o d.subset_compl_right y)
  rw [top, mul_one] at s
  grw [x.hull_le w (Y := J) (r.trans l).within (by within) p, xv.hull_le w (Y := Y) (J := J ⊔ R) (by within) (by within) q,
    xv.share_sup_le w (Y := J) (J := R) (by within) (by within), s, ← eq, len_eq_of_le_left j R, mul_rank]
  apply le_of_eq; field_simp; ring

theorem newton [w.IsMean] (z : Z.Valid) (d : Disjoint X.sites Z.sites) (lo : Z.Low w δ μ ε) {σ r : ℝ} (p : 0 < δ) (m0 : 0 ≤ μ) (n0 : 0 ≤ ν) (r0 : 0 ≤ r)
    (n : ℕ) (V : ℕ → AmbientSystem K P) (Y : ℕ → K.Mod Unit) (anti : ∀ l, Y (l + 1) ≤ Y l)
    (y : ∀ l ≤ n, Y l ≤ X.lat ∧ Lies Z.sitesᶜ (Y l) ∧ σ ≤ X.share w (fun _ => δ) (Y l))
    (v : ∀ l < n, (V l).Valid ∧ Disjoint (X * Z).sites (V l).sites ∧ (V l).lat = 1 ∧ (V l).rank = r ∧ Lies (V l).sitesᶜ (Y l) ∧ (Z * V l).Low w δ ν ε) :
    (μ + n * r * ν) * (σ - ε * δ) ≤ (X * Z).hull w (fun _ => δ) (μ + n * r * ν) (Y 0 * Z.lat) +
      r * ν * ∑ l ∈ range n, (X * V l).share w (fun _ => δ) (Y (l + 1)) := by
  induction n generalizing V Y with
  | zero =>
    obtain ⟨l, o, s⟩ := y 0 le_rfl
    simpa using le_trans (by gcongr) (x.le_hull_mul w z d lo l o p m0)
  | succ n ih =>
    have ih := ih (V <| · + 1) (Y <| · + 1) (fun _ => anti _) (fun l h => y _ (by omega)) fun l h => v _ (by omega)
    obtain ⟨l, o, s⟩ := y 0 (by omega)
    obtain ⟨l', o', -⟩ := y 1 (by omega)
    obtain ⟨v, d', top, e, off, wide⟩ := v 0 (by omega)
    have ⟨dx, dz⟩ := Set.disjoint_union_left.1 d'
    have := z.lies
    have step := (x.mul z d).newton_step w (f := fun _ => δ) (J := Y 1 * Z.lat) (Λ := μ + n * r * ν) v d' top (x.mul_le z d l o) (by sites)
      (mul_le_mul_of_apart (anti 0) le_rfl) (by positivity) n0
    have down := x.le_hull_mul w (z.mul v dz) (Set.disjoint_union_right.2 ⟨d, dx⟩) wide l (by rw [mul_sites]; sites) p n0
    rw [← mul_assoc X, mul_lat, top, mul_one] at down
    have sh := (x.mul v dx).share_mul w (f := fun _ => δ) z (Set.disjoint_union_left.2 ⟨d, dz.symm⟩) (Y := Y 1) (by rw [mul_lat, top, mul_one]; within) o'
    rw [mul_right_comm X] at sh
    rw [sh, e] at step
    rw [sum_range_succ', show μ + (n + 1 : ℕ) * r * ν = μ + n * r * ν + r * ν by push_cast; ring]
    linear_combination ih + step + r * down + r * ν * s

end RankTwoForms.Component.Ruzsa.AmbientSystem.Valid
