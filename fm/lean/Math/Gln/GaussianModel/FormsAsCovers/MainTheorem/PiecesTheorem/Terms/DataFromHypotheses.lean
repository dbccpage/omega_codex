import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TermStructure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.RelationsBetweenSteps

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

open Products.Generic (relations)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {g : Products.Lat.Point} {s t : ℚ≥0}

omit [NeZero d] in
theorem eventually_room {e : Products.Lat.Point} (lt : ∀ i, e i < g i) {a} (near : F.Near e a) {b} (tiny : F.Near 0 b) : ∀ᶠ n in F.𝒰, Cv (F.deg g n + b n - a n).1 := by
  have : Nonempty Dir := ⟨.one⟩
  obtain ⟨i, least⟩ := Finite.exists_min fun i => g i - e i
  obtain ⟨θ, pos, r, rfl⟩ : ∃ θ > (0 : ℚ≥0), ∃ r, g = e + (fun _ => θ) + r :=
    ⟨_, tsub_pos_of_lt (lt i), exists_add_of_le (show e + (fun _ => g i - e i) ≤ g from fun j => add_le_of_le_tsub_left_of_le (lt j).le (least j))⟩
  filter_upwards [near (θ / 2) (by positivity), tiny (θ / 2) (by positivity)] with n x y
  refine Eq.subst (motive := fun u : Deg H => Cv u.1) (a := _ + _ + F.deg r n) ?_ (Limit.IsConvex.add (show Cv (_ + _ : Deg H).1 from Limit.Divisors.add_mem x.2 y.1) (F.convex_deg r n))
  rw [F.deg_add, F.deg_add, show F.deg (fun _ => θ) n = (θ : ℝ) • F.deg 1 n by simp [Products.Lat.Frame.deg, Finset.smul_sum]]
  simp only [show F.deg 0 n = 0 by simp [Products.Lat.Frame.deg], Pi.sub_apply]; module

omit [NeZero d] in
theorem eventually_shifts (r : Presented E) (pos : g.Pos) (zero : r.e none = 0) (has : r.Has (g + Dir.two.by t + Dir.one.by s)) :
    ∀ᶠ n in F.𝒰, ∀ x ∈ Ends.shifts r s t n, Cv (F.deg g n + x).1 := by
  have tiny : F.Near 0 (r.u none).shift := Eq.subst (motive := (F.Near · (r.u none).shift)) zero (r.u none).near
  filter_upwards [eventually_all.2 fun i => eventually_room (g := g + Dir.two.by t + Dir.one.by s) (fun j => (has.2 (some i) j).trans_eq (by rw [zero]; exact add_zero _)) (r.u _).near tiny,
    eventually_room (e := 0) (a := 0) has.1 (fun θ p => .of_forall fun n => by
      simpa [show F.deg 0 n = 0 by simp [Products.Lat.Frame.deg]] using! Limit.Divisors.smul_mem p.le (F.convex_deg 1 n)) tiny] with n k l
  simp only [F.deg_add, add_assoc, add_sub_assoc, Pi.zero_apply, sub_zero] at k l
  rintro _ (rfl | rfl | ⟨i, rfl⟩)
  exacts [by rw [add_zero]; exact F.convex_deg g n, l, by simpa only [add_sub_assoc] using k i]

theorem vol_pos (big : X.IsBig H) {h : Deg H} {δ : ℝ} (p : 0 < δ) (k : Cv (h - δ • Tests.Space.polar H).1) : 0 < X.vol h :=
  (big.smul p).3.trans_le ((Effective.of_convex k).vol_le (big.smul p).1 (sub_add_cancel h.1 _ ▸ Limit.Divisors.add_mem k (big.smul p).1))

theorem isAmple_of {Y : X.Over} {h : Deg H} {δ : ℝ} (p : 0 < δ) (k : Cv (h - δ • Tests.Space.polar H).1) : Transport.IsAmple (Y.all.rich H) h := ⟨δ, p, k⟩

abbrev Job.of (h : Ready E) (ν ν' : Mult ι) (p r : Presented ((E.pow ν').pow ν)) (L : Leg ι) (given : g.Pos ∧ g .slow = 1 ∧ r.e none = 0 ∧ r.Has (g + Dir.two.by t + Dir.one.by s))
    {M : Margins} {𝒯 m v} (stable : (h.site ν ν' p (relations (r.copy ((h.copy.pow ν').pow ν)) s t) g L).IsStable M 𝒯 (h.stage.natural ν ν') m v)
    {A : ℝ} (label : ∃ τ ∈ 𝒯, -v τ ≤ A * m) (ω : Windows) (Δ : StepScaleParameters d (F.r₁ + 1)) {ζ : ℝ} {k c j : ℕ}
    (pos : 0 < m ∧ 0 < ζ ∧ 0 < M.q ∧ 0 < ω.total (h.site ν ν' p (relations (r.copy ((h.copy.pow ν').pow ν)) s t) g L))
    (margins : 1 ≤ M.C ∧ M.δ ∈ Set.Ioc 0 M.ε ∧ M.η ∈ Set.Icc 0 M.ε) (slope : M.l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1))) (mesh : k * ω.q = M.q ∧ ω.step = 2 ^ Δ.i)
    (fits : ∀ i, Δ.A * 2 ^ Δ.i ≤ ω.start i ∧ ω.start i + (Δ.A ⊔ (d + 1)) * 2 ^ Δ.i ≤ ω.q) (card : (4 * Yoneda.size 1 c + 13) * (2 ^ (d + 1) * (ω.count + 2)) = M.c + 1)
    (small : letI a := m / (2 * ω.total (h.site ν ν' p (relations (r.copy ((h.copy.pow ν').pow ν)) s t) g L)); 12 * ζ < M.ζ * a ∧ 8 * ζ ≤ M.ε * a ∧ (j + 2 : ℝ)⁻¹ ≤ M.ε * a)
    {e} (tiny : F.Tiny e ∧ ∀ n, Cv (e n).1 ∧ 0 ≤ (e n).1) (ample : ∀ n, ∃ δ > (0 : ℝ), Cv (e n - δ • Tests.Space.polar H).1) (β : ι → ℕ) (large : Tendsto β F.𝒰 atTop) : Job h ν ν' :=
  { p, g, L, M, m, ζ, c, ω, Δ, 𝒯, v, stable, margins, small, e, tiny, β, large, level := A + 1, t := k, s := j, N₀ := relations r s t, N := _, 𝔥 := _, step := fun _ => rfl
    follows := h.follows ν ν' r s t
    formula := fun _ => Products.Generic.formula_relations given.2.2.2 given.1
    tied := (eventually_shifts r given.1 given.2.2.1 given.2.2.2).mono fun n k => ⟨_, _, Ends.isTied_relations r s t n, .inl rfl, Ends.finite_shifts r s t n, k⟩
    legs := ⟨given.2.1, given.1 _, L.pos⟩
    pos := ⟨pos.1, pos.2.1, Nat.pos_of_mul_pos_right (mesh.1 ▸ pos.2.2.1), pos.2.2.2⟩
    slope := ⟨div_nonneg (slope.1.trans' (by positivity)) (by positivity), (div_le_iff₀ (by positivity)).2 (slope.2.trans (by gcongr; norm_num))⟩
    mesh := ⟨mesh.1, mesh.2, fun
      | (U, .inl i) => le_trans (by simp only [Windows.level, Windows.first, Windows.stride, Sum.elim_inl, mesh.2]; gcongr; exact le_sup_of_le_right (card_finset_fin_le U)) (fits i).2
      | (_, .inr b) => by cases b <;> simp [Windows.level, Windows.first, Windows.stride], fun i => (fits i).imp_right (le_trans (by gcongr; exact le_sup_left))⟩
    card := by simpa using card
    top := by
      obtain ⟨τ, mem, low⟩ := label
      have k := (abs_le.1 (Ends.abs_growth_le (S := h.site ν ν' p (relations (r.copy ((h.copy.pow ν').pow ν)) s t) g L) given.2.1
        (fun _ => Products.Generic.formula_relations (u := r.copy ((h.copy.pow ν').pow ν)) given.2.2.2 given.1) stable mem pos.2.2.1)).2
      have q := (Nat.pos_of_mul_pos_left (mesh.1 ▸ pos.2.2.1)).ne'
      simp only [Prime.Ends.generic, show tick .one ω.q ω.q = tick .one 1 1 by simp [tick, q], show tick .one ω.q 0 = tick .one 1 0 by simp [tick]] at k ⊢
      linarith only [k, mul_le_mul_of_nonneg_left low (margins.2.1.1.le.trans margins.2.1.2), mul_le_mul_of_nonneg_right margins.2.1.2 pos.1.le]
    ample := fun n => by
      obtain ⟨δ, δ0, k⟩ := ample n
      replace k : Cv (F.deg (tick .one ω.q 1) n + e n - δ • Tests.Space.polar H).1 := by rw [add_sub_assoc]; exact (F.convex_deg _ n).add k
      exact ⟨vol_pos F.big δ0 k, isAmple_of δ0 k, isAmple_of (δ := ω.step * δ) (by rw [mesh.2]; positivity)
        (Near.Second.convex_of (a := 0) .zero k ω.step.cast_nonneg (by module))⟩ }

end FormsAsCovers.Summit.Prime.Term
