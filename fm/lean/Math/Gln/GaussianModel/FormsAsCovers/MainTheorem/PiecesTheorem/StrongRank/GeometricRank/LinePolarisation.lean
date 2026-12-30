import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.SmallSlopePolarisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.SmallSlopeNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport Robustness.ExactTestTheory
open Grand.Limit (Divisors IsConvex)
open Fibres (polars)
open StrongRankDescent (SmallSlopeLinePolarisation)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {u v : P → ℝ} {Ω : P × ℝ → ℝ} {c ε : ℝ}

theorem convex_fst (c : IsConvex u) : IsConvex (u ∘ Prod.fst : P × ℝ → ℝ) := Robustness.Link.pulls_line c

theorem convex_mid (c : IsConvex Ω) : IsConvex (Ω ⟨·, 0⟩) := FormsAsCovers.Summit.Line.isConvex_middle c

theorem convex_snd (t : ℝ) : IsConvex fun x : P × ℝ => t * x.2 := (le_total 0 t).elim Robustness.Link.flat_line.1.const_mul fun l =>
  (Robustness.Link.flat_line.2.const_mul (neg_nonneg.2 l)).congr fun _ => neg_mul_neg ..

theorem convex_ends : IsConvex fun x : P × ℝ => |x.2| := IsConvex.congr (Divisors.sup_mem (convex_snd 1) (convex_snd (-1))) fun _ => by simp [abs_eq_max_neg]

theorem mem_deg (c : IsConvex u) (m : v ∈ Deg H) (le : IsConvex (v - u)) : u ∈ Deg H :=
  have cv : IsConvex v := (le.add c).congr (by simp)
  Fibres.deg_le (H := ⟨v, cv⟩) m ⟨1, by simpa only [one_smul] using ⟨cv.add c, le⟩⟩

theorem eventually_deg (c : IsConvex u) : ∀ᶠ H in polars P, u ∈ Deg H := Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) c)

variable (X H H') in
structure IsAbove : Prop where
  polar : (H'.1 ⟨·, 0⟩) = H.1
  big : X.line.IsBig H'
  dom : H.1 ∘ Prod.fst ∈ Deg H'
  ends : (|·.2|) ∈ Deg H'
  le (x : P × ℝ) : H.1 x.1 + |x.2| ≤ H'.1 x

theorem IsAbove.point (k : IsAbove X H H') : (max ·.2 0) ∈ Deg H' :=
  mem_deg (Divisors.sup_mem Robustness.Link.flat_line.1 IsConvex.zero) k.ends (IsConvex.congr (Divisors.sup_mem Robustness.Link.flat_line.2 IsConvex.zero) fun x =>
    eq_sub_of_add_eq' (max_zero_add_max_neg_zero_eq_abs_self x.2))

variable (X) in
theorem eventually_above {S} (large : S ∈ polars (P × ℝ)) : ∀ᶠ H in polars P, X.IsBig H.1 → ∃ H' ∈ S, IsAbove X H H' := by
  obtain ⟨G, cG, all⟩ := Fibres.exists_polar large
  filter_upwards [eventually_deg (convex_mid cG)] with H mem big
  obtain ⟨r, (r0 : 0 < r), ⟨-, (dom : IsConvex (r • H.1 - (G ⟨·, 0⟩)))⟩, -, slope⟩ :=
    ((eventually_gt_atTop 0).and (((IsAmple.polar (A := X.self.all.rich H)).eventually ⟨_, mem⟩).and (eventually_sloped cG))).exists
  have mix (a b c : ℝ) (x : 0 ≤ a := by positivity) (y : 0 ≤ b := by positivity) (z : 0 ≤ c := by positivity) :=
    ((convex_fst dom).const_mul (c := (2 * r)⁻¹) (by positivity)).add ((((convex_fst H.2).const_mul x).add (cG.const_mul y)).add (convex_ends.const_mul z))
  obtain ⟨H', eq⟩ : ∃ H' : (convex (P × ℝ)).Convex, ∀ x, H'.1 x = H.1 x.1 + (2 * r)⁻¹ * (G x - G (x.1, 0)) + 2 * |x.2| := ⟨⟨_, mix 2⁻¹ (2 * r)⁻¹ 2⟩, fun _ => by dsimp; field_simp; ring⟩
  have inside {u} (c : IsConvex u) (t : ℝ) {v} (k : IsConvex v) (e : ∀ x, t * v x = t * H'.1 x - u x) (z : 0 ≤ t := by positivity) : u ∈ Deg H' :=
    mem_deg c (t • (convex _).polar H').2 ((k.const_mul z).congr e)
  have more (x : P × ℝ) : H.1 x.1 + |x.2| ≤ H'.1 x := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (slope x)) (show 0 ≤ (2 * r)⁻¹ by positivity)
    rw [show (2 * r)⁻¹ * -(r * |x.2|) = -|x.2| / 2 by field_simp] at this
    linarith only [eq x, this, abs_nonneg x.2]
  have le : H.1 ∘ Prod.fst + (1 : ℝ) • FormsAsCovers.Near.Line.pt ≤ H'.1 := fun x => (add_le_add le_rfl ((one_mul _).trans_le (max_le (le_abs_self x.2) (abs_nonneg _)))).trans (more x)
  have flat : X.line.IsBig (H.1 ∘ Prod.fst + (1 : ℝ) • FormsAsCovers.Near.Line.pt) :=
    ⟨Divisors.add_mem (convex_fst H.2) (Divisors.smul_mem zero_le_one (Divisors.sup_mem Robustness.Link.flat_line.1 IsConvex.zero)),
      fun x => add_nonneg (big.nonneg x.1) (mul_nonneg zero_le_one (le_max_right ..)), by rw [X.vol_line_pt H.2 zero_le_one, one_mul]; exact big.pos⟩
  exact ⟨H', all H' (inside cG (2 * r) (mix 2⁻¹ 0 2) fun _ => by rw [eq]; dsimp; field_simp; ring), funext fun _ => by simp [eq],
    ⟨H'.2, flat.nonneg.trans le, flat.pos.trans_le (Free.vol_mono X.line flat.1 H'.2 le)⟩,
    inside (convex_fst H.2) 2 (mix 0 (2 * r)⁻¹ 2) fun _ => by rw [eq]; dsimp; field_simp; ring, 
    inside convex_ends 1 (mix 2⁻¹ (2 * r)⁻¹ 1) fun _ => by rw [eq]; dsimp; field_simp; ring, more⟩

set_option maxHeartbeats 800000 in
theorem IsAbove.exists_linePolarisation (k : IsAbove X H H') {N Λ : ℕ} {h : Deg H} {κ δ : ℝ} (N0 : 0 < N) (κ0 : 0 < κ) (mem : Ω ∈ Deg H' ∧ (Ω ⟨·, 0⟩) ∈ Deg H) (cv : IsConvex Ω)
    (above : IsConvex (h.1 - κ • H.1 - (Ω ⟨·, 0⟩))) (slope : IsSloped (κ • H'.1 + Ω) δ) (pos : 0 < δ) (long : 2 * δ ≤ Λ) (slight : 2 * δ ≤ ε * Λ) :
    ∃ (p : Deg H') (s : SmallSlopeLinePolarisation h p N ε), (s.L : ℕ) = 3 * N * Λ ∧ ∀ x, p.1 x = h.1 x.1 + (κ * (H'.1 x - H.1 x.1) + (Ω x - Ω (x.1, 0))) + Λ * |x.2| := by
  have up {u} (m : u ∈ Deg H) : u ∘ Prod.fst ∈ Deg H' := (X.toLine.isPull.deg k.dom ⟨u, m⟩).2
  have Λ0 : 0 < Λ := Nat.cast_pos.1 (long.trans_lt' (by positivity))
  have one : (1 : ℝ) ≤ N := mod_cast N0
  obtain ⟨s, eq⟩ := StrongRankDescent.exists_linePolarisation (N := N) (ε := ε) (L := ⟨3 * N * Λ, by positivity⟩) (e := ⟨_, k.ends⟩) (q := ⟨_, add_mem (up (sub_mem (h - κ • (convex P).polar H).2 mem.2))
    (add_mem (κ • (convex _).polar H').2 mem.1)⟩) k.polar (up h.2) (fun _ => rfl) (Divisors.add_mem (convex_fst above) (Divisors.add_mem (Divisors.smul_mem κ0.le H'.2) cv))
    (fun x => le_of_eq_of_le (congrArg _ (show h.1 x.1 - κ * H.1 x.1 - Ω (x.1, 0) + (κ * H'.1 x + Ω x) - _ = κ * H'.1 x + Ω x - (κ * H'.1 (x.1, 0) + Ω (x.1, 0)) by
      rw [← k.polar]; ring)) (slope.2 x)) pos long (by simp only [PNat.mk_coe]; push_cast; nlinarith only [slight, pos, one]) (by simp only [PNat.mk_coe]; push_cast; linarith only)
  exact ⟨_, s, congrArg _ eq, fun x => show h.1 x.1 - κ * H.1 x.1 - Ω (x.1, 0) + (κ * H'.1 x + Ω x) + Λ * |x.2| = _ by ring⟩

end FormsAsCovers.Summit.Prime.Strong
