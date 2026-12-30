import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.StandardLatticePatch

noncomputable section
namespace FormsAsCovers.Tests.Global
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField Filter Topology
variable {n N : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ}

theorem summand {G : Type} [Nonempty G] {ρ : G → ℝ} (pos : ∀ g, 0 < ρ g) (g : G) :
    letI := copies P ρ pos
    (space S).Summand (space {q : G × P | q.2 ∈ S}) fun p => ⟨(g, p), p.2⟩ := by
  classical
  refine ⟨by rintro _ ⟨v, h, rfl⟩; exact ⟨_, h.2 g, rfl⟩, ?_⟩
  rintro _ ⟨v, h, rfl⟩
  obtain ⟨M, le⟩ := Divisors.exists_le h
  refine ⟨_, ⟨fun q => if q.1 = g then v q.2 else 0, ⟨⟨|M| / ρ g, fun q => ?_⟩, fun x => ?_⟩, rfl⟩, by ext; simp,
    fun q m => ite_eq_right fun e => m ⟨⟨_, q.2⟩, by simp [← e]⟩⟩
  · have := majorant_pos q.2; have := pos g; have := pos q.1
    dsimp only; split_ifs with e
    · grw [e, le, ← mul_assoc, div_mul_cancel₀ _ (pos g).ne', ← le_abs_self]
    · rw [abs_zero]; positivity
  · dsimp only; split_ifs
    exacts [h, Divisors.unit_mem (zero_mem _)]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem position_toGL (x : Frame n) : position (Frame.toGL x) = -Real.log |x.1.1.det| := by
  have : absDet (Frame.toGL x) = absDet (adelic x) := by
    rw [Frame.toGL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]
  rw [position, this]
  exact congrArg (-Real.log ·) (absDet_joinGL _ ⟨x.2, rfl⟩)

variable [NeZero n] [NeZero N]

theorem exists_charts (U : Flat.IsUnits c) (two : 2 ≤ frank n) (f : ∀ p ∈ S, (c p).IsFixed) (s : ∀ p ∈ S, (c p).z = 0) (t : ∀ p ∈ S, Tropical (c p) (τ p))
    {r : ℝ} (hr : 0 < r) : ∃ K : Charts S c τ N, K.ε ≤ r := by
  obtain ⟨m, V⟩ := exists_isUnits (isUnits_view U 1) fun h : frames n => h.1
  have pos (h : frames n) := pow_pos (size_pos h.1.1) m
  let _ := copies P _ pos
  have e (h : Frame n) (c : Chain n) (g) : view ((Frame.toGL h)⁻¹ • c) g = view c (Frame.toGL h * g) := by simp [view, mul_smul]
  have see (h x : Frame n) (c : Chain n) : look (view ((Frame.toGL h)⁻¹ • c) 1) x = look (view c 1) (h * x) := by rw [e, mul_one, view_toGL, look_look]
  have add (g h : GL (Fin n) 𝔸) : position (g * h) = position g + position h := by
    simp [position, Real.log_mul ((Group.isUnit g).map absDet).ne_zero ((Group.isUnit h).map absDet).ne_zero, add_comm]
  obtain ⟨ε, cvx, hε, l⟩ := ((eventually_all.2 fun i => V.convex_age (t := (coords n).vec (Pi.single i 1)) (by simp)).and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hr (by norm_num : (0 : ℝ) < 20⁻¹)))))).exists
  obtain ⟨δ, p, π, k⟩ := Flat.IsUnits.exists_chart (S := {q : frames n × P | q.2 ∈ S}) (c := fun q => (Frame.toGL q.1.1)⁻¹ • c q.2)
    (τ := fun q σ => τ q.2 (position (Frame.toGL q.1.1) + σ)) (by simpa [look, view, Frame.toGL, mul_smul] using V.smul (ratGL (coords n).mat)) two (NeZero.ne N)
    (fun q m => (f _ m).smul ((linearGL n).inv_mem q.1.2)) (fun q m => by simpa using s _ m)
    (fun q m g l => by simpa only [e, add] using t _ m _ ((linearGL n).mul_mem q.1.2 l)) hε
  obtain ⟨g, eg⟩ : ∃ g : frames n × P → Flat.Label n, ∀ q, g (Subtype.val q) = π.label q := ⟨_, Subtype.val_injective.extend_apply π.label 0⟩
  choose u cu eu using fun i => cvx i (Subtype.val '' {q | 0 < π.e q}) g
    ⟨by rintro _ ⟨q, m, rfl⟩; grw [eg, (Flat.norm_transpose_sub _).1, ← k.frame m, k.near m],
      by rintro _ ⟨q, m, rfl⟩; simpa only [eg, seen_eq, look_look, move, one_mul, see] using k.stays m⟩
  obtain ⟨H, b⟩ := π.exists_bounded
  obtain ⟨v, cv, rfl⟩ := (b.left ⟨0, two_pos.trans_le π.two_le⟩).convex
  obtain ⟨M, le⟩ := cv.1
  refine ⟨⟨δ, ε, p, l.trans (min_le_right ..), U, fun h => (summand pos h).patch π, fun h => ?_,
    fun h i => ⟨_, ⟨_, (cu i).2 h, rfl⟩, fun p m => .trans (by simp only [eg ⟨(h, p), p.2⟩, seen_eq, look_look]; rfl) (eu i ⟨⟨(h, p), p.2⟩, m, rfl⟩)⟩, |M|, abs_nonneg M, m, fun h =>
    ⟨_, cv.2 h, fun p => (le (h, p)).trans ?_, (summand pos h).bounded b ⟨0, Divisors.unit_mem (zero_mem _), sub_self _⟩⟩⟩, l.trans (min_le_left ..)⟩
  swap
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self M) (mul_pos (pos h) (majorant_pos p)).le
  have zp (c : Chain n) : (view ((Frame.toGL h.1)⁻¹ • c) 1).zp N = (view c 1).zp N := by rw [e, view_zParameter, view_zParameter]
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, core⟩ := k
  simp only [move, one_mul, see] at k₄ k₅ k₆ k₇ k₈ k₉ core
  refine ⟨k₁, k₂, k₃, k₄, k₅, fun q => (k₆ q).trans_eq (congrArg _ (zp _)), k₇, k₈, fun q => (k₉ q).trans ?_, fun {p g} => ?_⟩
  · rw [← position_toGL (move ..), move, map_mul, add, position_toGL (_, 1)]; rfl
  · rw [← zp]; exact core (p := ⟨(h, p), p.2⟩)

end FormsAsCovers.Tests.Global
