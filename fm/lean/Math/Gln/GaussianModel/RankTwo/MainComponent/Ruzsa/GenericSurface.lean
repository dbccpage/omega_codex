import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.CastelnuovoBound
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SlopeBounds
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.PaddingImage
import Gln.GaussianModel.MaassForms.Variety.Cut.Rulings

namespace RankTwoForms.Component.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Member Heights.Complete.Near

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {X : Sys Ω} {b y z ε τ C D : ℝ}

theorem eventually_hull_le {d : Fin 2 → ℝ} (x : X.Over S.const ⊤) (t : ∀ i, ∀ Λ ≥ 0, (S.height i).tilt X Λ ≤ d i) (p : 0 < b) (q : 0 ≤ C) (e : 0 < ε) :
    ∀ᶠ a in atTop, S.hull X ![b, a] (a * C) ≤ a * (b + d 0 + ε) := by
  have o := Bases.over_family (V := S.variety) x
  obtain ⟨r, deg⟩ := o.rational (a := d) fun i Λ => o.tilt_le Λ.cast_nonneg (.of_forall fun _ => (t i _ (by simp)).trans (by simp))
  obtain ⟨B, row⟩ := Varieties.exists_axis S.variety.family 0 p.le
  have all := row.even.rational.mul r
  filter_upwards [eventually_hullOver_le (Finset.mem_univ 1) all.over q e, eventually_gt_atTop 0] with a h a0
  obtain ⟨V, v⟩ := Varieties.exists_axis S.variety.family 1 a0.le
  have box : S.variety.family.Box (B * V) ![b, a] := by convert row.mul v; ext i; fin_cases i <;> simp
  rw [← S.variety_hull, ← Bases.hullAt_family, (Variety.modest (V := S.variety) x).hullAt_eq box (by simp [*]) (by positivity), mul_right_comm,
    ← hullOver_univ (all.over.mul v.even.over) (by positivity)]
  grw [h V v, show Finset.univ.erase (1 : Fin 2) = {0} by decide, all.hullOver_le_deg 0 q, deg_mul row.even.rational r, row.even.deg_eq, deg]; simp

theorem exists_seq {p : ℝ × ℕ → Prop} (h : ∃ᶠ q in 𝓝[>] 0 ×ˢ atTop, p q) : ∃ (b : ℕ → ℝ) (n : ℕ → ℕ), (∀ k, p (b k, n k)) ∧
    ∀ i, ∀ z > 0, S.variety.family.Box (fun k => S.prod (block i z (b k) (n k))) (Pi.single i z) := by
  obtain ⟨q, t, h⟩ := exists_seq_forall_of_frequently (h.and_eventually (eventually_mem_nhdsWithin.prod_mk (eventually_gt_atTop 0)))
  obtain ⟨b, n, rfl⟩ : ∃ (b : ℕ → ℝ) (n : ℕ → ℕ), (fun k => (b k, n k)) = q := ⟨fun k => (q k).1, fun k => (q k).2, rfl⟩
  refine ⟨b, n, fun k => (h k).1, fun i z z0 => Even.box ?_ fun _ h => Pi.single_eq_of_ne h _⟩
  simp only [block, S.prod_replicate]
  refine S.even_members (k := n) (fun _ => rfl) (t.snd.mono_left Nat.hyperfilter_le_atTop) fun j => ?_
  have e (k) : n k * (axis i (z / n k) (b k / n k)).scale j / S.variety.family.unit k = if j = i then z else b k := by
    have : 0 < n k := (h k).2.2; have : 0 < b k := (h k).2.1
    rw [axis_scale (by positivity) (by positivity)]; split <;> simp <;> field_simp
  simp only [e, Pi.single_apply]; split
  exacts [tendsto_const_nhds, (tendsto_nhdsWithin_iff.1 t.fst).1.mono_left Nat.hyperfilter_le_atTop]

theorem exists_cut {p : ℝ → ℕ → Prop} (h : ∀ᶠ b in 𝓝[>] 0, ∀ᶠ n in atTop, p b n) (t0 : 0 ≤ τ) (d0 : 0 < D) (lt : τ * D < z) (e : 0 < ε) (y0 : 0 < y) :
    ∀ᶠ q in 𝓝[>] 0 ×ˢ atTop, ∃ (b n O C : _) (j : ℕ), p b n ∧ Small S y O ∧
      letI X := O * S.prod (block 0 z q.1 q.2 + block 1 z q.1 q.2); letI V := S.prod (block 1 D b n)
      Sys.IsCut S.const V j ε C X ∧ τ - ε ≤ j * V.rank ∧ 1 - τ - ε ≤ C.rank / X.rank := by
  by_contra no
  obtain ⟨ρ, m, no, box⟩ := exists_seq S (not_eventually.1 no)
  obtain ⟨b, n, h, v⟩ := exists_seq S (h.mono fun _ => Eventually.frequently).frequently.uncurry
  have z0 : 0 < z := lt.trans_le' (by positivity)
  have box := (box 0 z z0).mul (box 1 z z0); have v := (v 1 D d0).even
  obtain ⟨L⟩ := S.nonempty_layerBase (fun _ => rfl) fun r : ℕ => box.even.over.mul (v.over.pow r)
  obtain ⟨j, time⟩ := exists_timed v.over (v.thin (by simp [d0.ne'])) t0
  have pad := L.isPad (j := 0) (by simpa only [pow_zero, mul_one] using box) (by simp [z0])
  rw [pow_zero, mul_one] at pad
  obtain ⟨σ, C, le, cut⟩ := pad.hasCut_exact time v (fun r => by simpa only [mul_assoc] using L.absorbed r) (by simpa)
  obtain ⟨k, a, ⟨-, s⟩, t, r⟩ := ((cut.cut ε e).and <| (L.small y y0).and <| (time.time.eventually_const_le (sub_lt_self τ e)).and <|
    L.box.even.over.and (cut.share.eventually_const_le (show 1 - τ - ε < σ by linarith [Real.add_one_le_exp (-τ)]))).exists
  refine no k ⟨b k, n k, L.O k, C k, j k, h k, ⟨r.1, fun u i Λ l => ?_⟩, S.prod_add ▸ ⟨a, t, r.2⟩⟩
  have pos := r.1.pos; have ⟨ν, ν'⟩ := L.prices k
  rw [L.eq] at s pos ⊢
  exact (Diagonals.Scale.tilt_layer S _ ν.le (ν.trans ν').le l i).trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).2 (by simpa using s)) (u.pos i).le)

end RankTwoForms.Component.Ruzsa
