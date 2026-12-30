import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.TwoInteriors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.Polytope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfDensities

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Main.Choices
open Grand Grand.Limit Filter Topology Robustness.Polytopes
open Products.Lat (Dir)
open Prime.Interior (Side twists)
open Products.Rough (convex_add convex_smul)
open scoped NNRat

variable {G : Given} (C : Choices G) [C.HasGrids] {Q : Fin 2 → C.T.P → ℝ} {H : (Summit.convex C.Top).Convex}

theorem _root_.FormsAsCovers.Summit.Prime.Interior.smul_mem_twists {P ι : Type} [Divisors P] {d} {X : Model P d} {H} {F : Products.Lat.Frame ι X H} {v : Deg H} {x y : ι → ℝ} (i)
    (plus : IsConvex v.1 ∧ 0 ≤ v.1) (h : ∀ n, 0 ≤ x n ∧ 0 < y n ∧ IsConvex (F.dir i n - y n • v).1) (lim : Tendsto (x / y) F.𝒰 (𝓝 0)) : (x · • v) ∈ twists F := by
  refine ⟨fun θ p => (lim.eventually_le_const p).mono fun n l => ?_, fun n => ⟨Divisors.smul_mem (h n).1 plus.1, fun p => mul_nonneg (h n).1 (plus.2 p)⟩⟩
  have key {c} (l : c ≤ θ * y n) : IsConvex (θ • F.deg 1 n - c • v).1 := convex_add (convex_smul (t := θ) (convex_add (h n).2.2
    (Products.Lat.Frame.convex_sub (F := F) (g := i.by 1) (e := 1) (s := 1) (t := 1) (fun j => by by_cases e : j = i <;> simp [e]) n) rfl) p.le) (convex_smul plus.1 (sub_nonneg.2 l))
    (by rw [F.deg_by]; push_cast; module)
  exact ⟨by simpa using key (c := -x n) (by nlinarith [h n]), key ((div_le_iff₀ (h n).2.1).1 l)⟩

variable {C} in
theorem Frame.exists_twist (F : C.Frame Q H) {a b : Deg H} (fast : a.1 = C.fast ∘ C.place 0 ∧ IsConvex a.1 ∧ 0 ≤ a.1) (slow : b.1 = C.slow ∘ C.place 0 ∧ IsConvex b.1 ∧ 0 ≤ b.1) :
    ∃ θ : ℕ → ℝ, (∀ L, 0 < θ L) ∧ ∀ K : ℕ → ℕ, ∃ ν : twists F.frame, ∀ n, (ν.1 n).1 = θ (F.L n) • H.1 + (K (F.L n) : ℝ) • C.poles := by
  obtain ⟨γ, pos, e⟩ := F.early
  refine ⟨fun L => γ L / (L + 1), fun L => div_pos (pos L) L.cast_add_one_pos, fun K => ?_⟩
  have u : 0 < legUnit := by unfold legUnit; positivity
  have small {y : F.ι → ℝ} (l : ∀ᶠ n in F.frame.𝒰, legUnit * F.N n ≤ y n) : Tendsto (fun n => K (F.L n) / y n) F.frame.𝒰 (𝓝 0) := tendsto_order.2
    ⟨fun _ p => l.mono fun n l => p.trans_le (div_nonneg (by simp) ((mul_pos u (F.pos n).1).le.trans l)), fun ε p => by
      filter_upwards [l, F.lim.eventually (show ∀ᶠ x : ℕ × ℝ in atTop.curry atTop, K x.1 / (legUnit * x.2) < ε from
        eventually_curry_iff.2 (.of_forall fun L => ((tendsto_id.const_mul_atTop u).const_div_atTop (K L : ℝ)).eventually_lt_const p))] with n l k
      exact (div_le_div_of_nonneg_left (by simp) (mul_pos u (F.pos n).1) l).trans_lt k⟩
  have one n : (1 : ℝ) ≤ ⌈Real.exp (F.L n / 9)⌉₊ := by simpa using Real.exp_pos _
  refine ⟨⟨_, add_mem (Prime.Interior.smul_mem_twists (v := Tests.Space.polar H) (x := fun n => γ (F.L n) / (F.L n + 1)) (y := γ ∘ F.L) .rest ⟨H.2, F.frame.big.nonneg⟩
    (fun n => ⟨(div_pos (pos _) (by positivity)).le, pos _, ((F.pad.isConvex (F.L n)).1.add (Divisors.smul_mem (F.pos n).1.le (F.pad.isConvex (F.L n)).2)).congr fun _ => by simp [Products.Lat.Frame.dir, F.rest, e, Tests.Space.polar]⟩)
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.comp (F.lim.mono_right curry_le_prod))).congr fun n => by have := pos (F.L n); dsimp; field_simp)) <| add_mem
    (Prime.Interior.smul_mem_twists (y := (legUnit * F.N' ·)) .fast fast.2 (fun n => ⟨by simp, mul_pos u (F.pos n).2.1, by simpa [Products.Lat.Frame.dir, F.fast, fast.1] using! IsConvex.zero⟩)
      (small ((F.between.1.eventually_le_const one_pos).mono fun n l => by grw [(div_le_one (F.pos n).2.1).1 l])))
    (Prime.Interior.smul_mem_twists (y := fun n => legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n) .slow slow.2
      (fun n => ⟨by simp, by have := (F.pos n).1; positivity, by simpa [Products.Lat.Frame.dir, F.slow, slow.1] using! IsConvex.zero⟩)
      (small (.of_forall fun n => by have := (F.pos n).1; grw [← one n, mul_one])))⟩, fun n => ?_⟩
  ext; simp [fast.1, slow.1, poles, C.poles_add, mul_add, Tests.Space.polar]

theorem isPencil_line {P : Type} [Divisors P] {d} {X : Model P d} {H : (Summit.convex P).Convex} {υ} (h : X.InChart υ) {t : ℚ} (pos : 0 ≤ (t : ℝ)) {v : Deg H} (e : v.1 = (t : ℝ) • (υ ⊔ 0))
    (cv : IsConvex (υ ⊔ 0)) (Y : X.Over) : Prime.Ends.IsPencil Y v := by
  obtain ⟨n, φ, rfl⟩ := h
  exact ⟨e ▸ Divisors.smul_mem pos cv, _, (_ : ℝ) • v, Products.Lat.divides_units (v := v.1) (φ := ![0, t • φ]) Y fun p => by
    simp only [e, Pi.smul_apply, Pi.sup_apply, smul_eq_mul, mul_max_of_nonneg _ _ pos]
    convert isGreatest_pair (γ := ℝ) using 1; ext; simp [Fin.exists_fin_two, eq_comm, or_comm, map_rat_smul, Rat.smul_def]⟩

section
variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {H : (Summit.convex P').Convex}

def HasSide (F : Products.Lat.Frame ι X' H) (ρ : P' → P) (edge : ℕ → P → ℝ) (Z : P' → ℝ) (p : Products.Lat.Point) (D : Deg H) : Prop := ∃ z v : ι → Deg H, Nonempty (Side F p D z) ∧
  ∀ n, (∃ l, (z n).1 = edge l ∘ ρ) ∧ 0 ≤ v n ∧ X'.Negligible Z (v n) ∧ IsConvex (z n - v n).1 ∧ IsConvex (F.deg p n - (z n - v n)).1

theorem eventually_side {ρ} (k : FormsAsCovers.Summit.Fibres.Lifting X X' ρ) {Q R B Z : P → ℝ} {u : ℕ → P → ℝ} {υ : Fin 3 → P' → ℝ} {η : ℝ} {K : ℕ} (η0 : 0 ≤ η) (K0 : 0 < K) (cQ : IsConvex Q) (cR : IsConvex R)
    (cB : IsConvex B) (le : R ∈ Set.Icc 0 B) (linear : ∀ l, u l ∈ units P) (under : X.ExcessTendstoZero Z atTop (fun _ => B - R) fun l => (η / K) • (Q + u l))
    (nonneg : ∀ l, X.AtMost Z 0 (Q + u l)) (lines : ∀ o, X'.InChart (υ o) ∧ IsConvex (υ o ⊔ 0)) : ∃ edge : ℕ → P → ℝ, (∀ l, IsConvex (edge l) ∧ 0 ≤ edge l) ∧
    ∀ᶠ H in Fibres.polars P', ∃ E : Deg H, E.1 = (B - R) ∘ ρ ∧
      ∀ {ι : Type} (F : Products.Lat.Frame ι X' H) (p) (t : Fin 3 → ι → ℚ) (L : ι → ℕ), (∀ o n, 0 ≤ (t o n : ℝ)) →
        (∀ n x, (F.deg p n).1 x = η * (Q + R) (ρ x) + ∑ o, t o n * max (υ o x) 0) →
        (∃ θ : ℕ → ℝ, (∀ L, 0 < θ L) ∧ ∀ K : ℕ → ℕ, ∃ ν : twists F, ∀ n, (ν.1 n).1 = θ (L n) • H.1 + (K (L n) : ℝ) • Z ∘ ρ) → HasSide F ρ edge (Z ∘ ρ) p (K • E) := by
  obtain ⟨⟨f⟩, unit⟩ := k
  replace cQ := Divisors.add_mem cQ cR
  have deg {u} (c : IsConvex u) := Near.Top.eventually_deg (f.isPull.convex c)
  replace linear l := Submodule.smul_mem _ η (linear l)
  have cx l : IsConvex ((η • (Q + R) + η • u l) ⊔ 0) := Divisors.sup_mem (Divisors.add_mem (Divisors.smul_mem η0 cQ) (Divisors.unit_mem (linear l))) IsConvex.zero
  refine ⟨_, fun l => ⟨cx l, le_sup_right⟩, ?_⟩
  filter_upwards [deg cR, deg cB, deg cQ, eventually_countable_forall.2 fun l => (deg (cx l)).and (deg (Divisors.unit_mem (linear l))),
    eventually_all.2 fun o => Near.Top.eventually_deg (lines o).2] with H dR dB dQ dx dυ
  refine ⟨⟨_, dB⟩ - ⟨_, dR⟩, rfl, fun F p t L t0 eq ⟨θ, θ0, twist⟩ => ?_⟩
  replace K0 : (0 : ℝ) < K := mod_cast K0
  choose l N eff using fun L => ((under.smul K0.le).pull f (F.big.smul (θ0 L))).exists.imp fun _ h => (tendsto_natCast_atTop_atTop.eventually h).exists
  obtain ⟨ν, val⟩ := twist N
  let e o n : Deg H := (t o n : ℝ) • ⟨_, dυ o⟩
  have sum n : F.deg p n = η • ⟨_, dQ⟩ + ∑ o, e o n := by ext; simp [eq, e, mul_add]
  have plus p := mul_nonneg η0 (le.1 (ρ p))
  refine ⟨fun n => ⟨_, (dx (l (L n))).1⟩, fun n => ⟨_, (dx (l (L n))).1⟩ - (η • ⟨_, dQ⟩ + ⟨_, (dx (l (L n))).2⟩), ⟨_, fun n => ⟨_, (dx (l (L n))).2⟩, ν, e, sum,
    fun o n => isPencil_line (lines o).1 (t0 o n) rfl (lines o).2, fun n => ⟨Model.Effective.mono (eff (L n)) fun p => ?_,
      ⟨Divisors.unit_mem (unit _ (linear _)), Divisors.unit_mem (neg_mem (unit _ (linear _)))⟩, Divisors.smul_mem η0 (f.isPull.convex cQ),
      nsmul_nonneg (fun _ => sub_nonneg.2 (le.2 _)) K, fun _ => le_sup_right, fun _ => le_sup_left⟩⟩,
    fun n => ⟨⟨l (L n), rfl⟩, fun _ => sub_nonneg.2 le_sup_left, Model.Negligible.mono (((nonneg (l (L n))).smul η0).pull f) fun p => ?_, ?_, ?_⟩⟩
  · rw [val]; refine sub_le_sub_left (max_le_max ?_ le_rfl) _; dsimp
    rw [nsmul_eq_mul]; field_simp; linarith [plus p]
  · dsimp [posPart_def]; have := plus p; clear * - this; grind
  · rw [sub_sub_cancel]; exact Divisors.add_mem (Divisors.smul_mem η0 (f.isPull.convex cQ)) (Divisors.unit_mem (unit _ (linear _)))
  rw [sub_sub_cancel, sum, add_sub_add_left_eq_sub]
  exact Divisors.add_mem ((X'.self.all.rich H).nef.sum_mem (t := .univ) (f := (e · n)) fun o _ => Divisors.smul_mem (t0 o n) (lines o).2) (Divisors.unit_mem (neg_mem (unit _ (linear _))))

end

theorem exists_sides (ins : C.total.NearlyContainsPolytopes) (Θ) {r : ℝ} (pos : 0 < r) : ∃ ρ : (C.T.P → ℝ) → ℝ, (∀ D, IsConvex D → 0 < ρ D) ∧
    ∀ᶠ j in atTop, ∀ D, IsConvex D → ∀ η > (0 : ℚ≥0), ∀ K > (0 : ℕ), ∃ k R B,
    IsPolytope R ∧ R ∘ C.total.val k ∈ Set.Icc 0 majorant ∧ IsConvex (B - ρ D • D) ∧ R ∘ C.total.val k ≤ B ∧
    ∀ i, ∃ edge : ℕ → C.T.P → ℝ, (∀ l, IsConvex (edge l) ∧ 0 ≤ edge l) ∧ ∀ᶠ H in Fibres.polars C.Top, ∃ E : Deg H,
      E.1 = (B - R ∘ C.total.val k) ∘ C.place i ∧ ∀ {Q} (F : C.Frame Q H), Q i = C.polytope Θ r j + R ∘ C.total.val k →
        HasSide F.frame (C.place i) edge C.poles ((![.two, .one] i : Dir).by η) (K • E) := by
  have real := C.T.isShtukas C.atlases.one
  refine (Prime.Split.exists_polytope real ins Θ).imp fun ρ ⟨ρ0, h⟩ => ⟨ρ0, (h.and (real.div_nonneg Θ)).mono fun j ⟨h, nonneg⟩ D cv η η0 K K0 => ?_⟩
  obtain ⟨k, R, B, poly, mem, round, le, under⟩ := h D cv (η * r / K) (by positivity)
  refine ⟨k, R, B, poly, mem, round, le, fun i => ?_⟩
  have same l : r • Θ.div (fun p => (C.pr p).chain) j l = C.polytope Θ r j + r • fun p => (C.pr p).chain.G (Θ.γ l - Θ.γ 0) := by rw [Θ.div_eq, smul_add]
  have legs := Near.Top.plus_legs C
  refine (eventually_side (C.lifting_place i) (Q := C.polytope Θ r j) (Z := C.T.poles)
    (u := fun l => r • fun p => (C.pr p).chain.G (Θ.γ l - Θ.γ 0)) (υ := fun o => Near.Top.unit C (![![5, 4, 1], ![3, 2, 0]] i o)) η.cast_nonneg K0
    (Divisors.smul_mem pos.le (Θ.isHull real.units j).convex) (C.total.isConvex poly) (sub_add_cancel B _ ▸ Divisors.add_mem round (Divisors.smul_mem (ρ0 D cv).le cv)) ⟨mem.1, le⟩
    (fun _ => Submodule.smul_mem _ _ (real.units.unit _)) (by simp only [← same, smul_smul, div_mul_eq_mul_div]; exact under)
    (fun l => by rw [← same, ← smul_zero r]; exact (nonneg l).smul pos.le) fun _ => ⟨Near.Top.inChart_unit C _, (Near.isPlus_point ((Near.Top.boxes C).unit _)).1⟩).imp
      fun _ => .imp_right fun all => ?_
  filter_upwards [Near.Top.eventually_deg legs.1.1, Near.Top.eventually_deg legs.2.1, all] with H fast slow h
  refine h.imp fun E => .imp_right fun h Q F eq => ?_
  choose a b ea eb using F.rational
  rw [C.poles_eq, ← eq] at h
  refine h _ _ (fun o n => η * ![a n, a n, b n] o) _ (fun o n => ?_) (fun n x => ?_) (F.exists_twist (a := ⟨_, fast⟩) (b := ⟨_, slow⟩) ⟨rfl, legs.1⟩ ⟨rfl, legs.2⟩)
  · push_cast; refine mul_nonneg η.cast_nonneg ?_; fin_cases o; exacts [(F.pos n).1.le.trans_eq (ea n), (F.pos n).1.le.trans_eq (ea n), (F.pos n).2.1.le.trans_eq (eb n)]
  rw [F.frame.deg_by]; clear * - ea eb
  fin_cases i <;> simp [Products.Lat.Frame.dir, F.one, F.two, Fin.sum_univ_three, Near.Top.unit, farPoints, ea, eb] <;> ring

end FormsAsCovers.Summit.Main.Choices
