import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.PolytopeDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Decomposition

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Good
open Filter Topology Summit.Main _root_.FormsAsCovers.Summit.Joint Far.Short
open Real (exp exp_pos)
open Grand (resGL frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Fibres (polars)
open FormsAsCovers.Summit.Transport (IsAmple Dom cost cost_twist_constant_pos)
open FormsAsCovers.Summit.Exact (Pulls)
open Degrees (IsLean)

variable {G : Given} {C : Choices G} [C.HasGrids] (a : Choices.signs) (Λ : Subgroup (Special G.n)) (s : ℝ)

structure IsSlight {P : Type} [Divisors P] (𝓑 𝓘 : Set (P × ℝ → ℝ)) (t σ : ℝ) (M Z : P × ℝ → ℝ) : Prop where
  mem : Z ∈ 𝓑
  nonneg : 0 ≤ Z
  lean : IsLean Z t σ
  cut : IsConvex fun x => Z x - t * |x.2|
  middle : (fun x => Z (x.1, 0)) ∈ 𝓘 ∧ IsConvex fun x => M x - Z (x.1, 0)

variable (C) in
def HasBases (𝓑 𝓘 : Set (C.T.P × ℝ → ℝ)) : Prop := (∀ j, (core (C.shortWing a) s [] j)⁺ ∈ (convex _).Div) ∧
  ∃ c, ExactTestTheory.IsSloped C.classes.far.Z c ∧ ∃ t > (0 : ℚ), ∃ M ∈ 𝓘, (∀ x, M x = M (x.1, 0)) ∧ ∃ Z Ω, IsConvex Z ∧ IsConvex Ω ∧
    ∀ σ > 0, ∀ᶠ K : ℝ in atTop, IsSlight 𝓑 𝓘 t σ M (Z + K⁻¹ • Ω) ∧ IsBase C a Λ s c K (Z + K⁻¹ • Ω)

set_option maxHeartbeats 800000 in
theorem hasBases_of {d} {X : Summit.Model (C.T.P × ℝ) d} (R : Diagonal.True.Footed C.𝓖 X fun g : Unit → _ => turn C (g ())) [Fact (R.size ∘ (·.1, 0) ≤ R.size)]
    (size : R.Both (·.1, 0) R.size) (S0 : 0 ≤ R.size) (unit : ∀ f, R.IsInner fun p => (C.pr p.1).det.G f) (line : ∀ t : ℝ, R.IsInner (t • Prod.snd))
    (wide : R.IsInner (-placeClassProfile (C.shortWing a) s)) (wall : R.Both (·.1, 0) (C.classes.far.Z ∘ spot C s))
    (solid : IsSolid C (R.size ⟨·, 0⟩) ∧ IsSolid C fun p => C.classes.far.Z (Summit.Exact.place C.k (-s) p, 0)) :
    HasBases C a Λ s {Z | (R.Comes Z ∧ ∃ a > (0 : ℝ), R.size ≤ a • Z) ∧ R.IsInner Z} {Z | R.IsInner Z ∧ IsSolid C (Z ⟨·, 0⟩)} := by
  have zero : R.Both (·.1, 0) 0 := (size.smul le_rfl).same
  replace line (t) : R.Both (·.1, 0) ((t : ℝ) • Prod.snd) := (line t).both (zero.2.1.same (by ext; simp))
  have leg {c : C.T.P × ℝ → Grand.Chain (Graph.base G.n)} (k : ∀ f, R.IsInner fun p => (c p).G f) : R.IsInner (c · |>.z) :=
    have neg (f) : R.IsInner fun p => -(c p).G f := by simpa only [map_neg] using k (-f)
    (((show R.IsInner fun p => -(c p).anomaly 2 from neg _).sup zero.2.1).smul (inv_pos.2 (Real.log_pos one_lt_two)).le).same (funext fun _ => inv_mul_eq_div ..)
  have fast : R.Both (·.1, 0) (C.fast ·.1) := (leg unit).both (leg unit)
  have slow : R.IsInner (C.slow ·.1) := leg fun f => by simpa only [Grand.Chain.mirror_G] using unit _
  have tip : R.Both (·.1, 0) (FormsAsCovers.Near.Line.pt ∘ spot C s) := (line (exp s)).sup zero
  have tips : R.Both (·.1, 0) (|·.2|) := ((line 1).sup (line (-1))).same (by ext; simp [abs_eq_max_neg])
  have mid {u} (k : R.Both (·.1, 0) u) : R.Both (·.1, 0) fun x => u (x.1, 0) := k.2.2.both k.2.2
  have middle : R.Both (·.1, 0) fun x => C.classes.far.Z ((spot C s x).1, 0) := (mid wall).same (by ext; simp [place])
  have deep (j) : R.Both (·.1, 0) (-core (C.shortWing a) s [] j) := by
    have shape {v e f} (x : R.Both (·.1, 0) (-v)) (y : R.Both (·.1, 0) e) (z : R.Both (·.1, 0) f) : R.Both (·.1, 0) (-(v - e - j • f)) := ((x.add y).add (z.smul j.cast_nonneg)).same
    have flat {u : C.T.P → ℝ} (k : R.IsInner (-(u ∘ Prod.fst))) : R.Both (·.1, 0) (-(u ∘ Prod.fst)) := k.both k
    rw [core]
    exact shape (flat (u := C.classes.V ∘ Summit.Exact.place C.k (-s)) wide) (tip.add zero) fast
  have above : R.Both (·.1, 0) ((walls (C.shortWing a) s).sum + pencils (C.shortWing a)) := (wall.add (tip.add zero)).add (fast.add (by
    rw [Fin.sum_univ_two]; exact ((line 1).same (one_smul ..) |>.sup zero).add (slow.both slow)))
  obtain ⟨c, sloped⟩ := (ExactTestTheory.eventually_sloped (convex_wall C)).exists
  have round : R.Both (·.1, 0) (ExactTestTheory.half C.classes.far.Z c ∘ spot C s + C.classes.far.Z ∘ spot C s) := (wall.sup (middle.add ((line (exp s)).smul sloped.1))).add wall
  obtain ⟨W, bW, large, sW⟩ : ∃ W, R.Both (·.1, 0) W ∧ R.size ≤ W ∧ IsSolid C (W ⟨·, 0⟩) := ⟨_, size, le_rfl, solid.1⟩
  have null (x : ℝ) : IsSolid C fun _ => x * 0 := by simpa using! IsSolid.zero (C := C)
  have ends (x : ℝ) : IsSolid C fun _ => x * |0| := by simpa using! IsSolid.zero (C := C)
  have sZ : IsSolid C fun p => C.classes.far.Z (spot C s (p, 0)) := by simpa [place] using! solid.2
  have sA : IsSolid C (((walls (C.shortWing a) s).sum + pencils (C.shortWing a)) ⟨·, 0⟩) := (sZ.add (((null (exp s)).sup .zero).add .zero)).add (IsSolid.fast.add (by
    rw [Fin.sum_univ_two]; exact (IsSolid.zero.sup .zero).add .slow))
  obtain ⟨n, n0, low⟩ := (round.add above).1.exists_abs_le
  have most := (round.add above).add (size.smul n0.le)
  obtain ⟨e, e0, lip⟩ := (ExactTestTheory.eventually_sloped (most.add bW).1.convex).exists
  obtain ⟨Ω, bΩ, lean, sΩ, le, cR, cA⟩ : ∃ Ω, R.Both (·.1, 0) Ω ∧ IsLean Ω 0 (2 * e) ∧ IsSolid C (Ω ⟨·, 0⟩) ∧ W ≤ Ω ∧
      IsConvex (Ω - (ExactTestTheory.half C.classes.far.Z c ∘ spot C s + C.classes.far.Z ∘ spot C s)) ∧ IsConvex (Ω - ((walls (C.shortWing a) s).sum + pencils (C.shortWing a))) := by
    have other := ((size.smul n0.le).add bW).add (tips.smul e0)
    refine ⟨_, (most.add bW).add (tips.smul e0), fun x => ?_,
      (((((sZ.sup (solid.2.add ((null (exp s)).smul sloped.1))).add sZ).add sA).add (solid.1.smul n0.le)).add sW).add (ends e), fun x => ?_, (Diagonal.True.Footed.Both.same (above.add other)).1.convex,
      (Diagonal.True.Footed.Both.same (round.add other)).1.convex⟩
    · have := abs_le.1 (lip x); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_zero] at this ⊢; constructor <;> linarith only [this]
    · have := (abs_le.1 (low x)).1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith only [this, mul_nonneg e0 (abs_nonneg x.2)]
  obtain ⟨t, long⟩ := exists_rat_gt ((2 * c + 1) * exp s)
  have t0 : (0 : ℝ) < t := lt_of_le_of_lt (by have := sloped.1; positivity) long
  have first := middle.add (tips.smul t0.le)
  have Z0 : 0 ≤ (fun x => C.classes.far.Z ((spot C s x).1, 0)) + (t : ℝ) • (|·.2|) := fun x => add_nonneg (C.classes.far.nonneg _) (mul_nonneg t0.le (abs_nonneg x.2))
  have div {u : C.T.P × ℝ → ℝ} (k : R.Both (·.1, 0) u) := Tests.Space.mem_div (Y := convex _) k.1.convex
  refine ⟨fun j => Set.mem_of_eq_of_mem ((eq_add_of_sub_eq' (posPart_sub_negPart _)).trans (sub_neg_eq_add ..).symm) (sub_mem (div ((deep j).sup zero)) (div (deep j))),
    c, sloped, t, Rat.cast_pos.1 t0, _, ⟨(middle.add (mid bΩ)).2.1, solid.2.add sΩ⟩, fun _ => rfl, _, Ω, first.1.convex, bΩ.1.convex, fun σ σ0 => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * e / σ)] with K K1 K2
  have K0 := one_pos.trans_le K1; have κ0 := inv_pos.2 K0
  have all := first.add (bΩ.smul κ0.le)
  have more := (smul_le_smul_of_nonneg_left le κ0.le).trans (le_add_of_nonneg_left Z0)
  have pos := (smul_nonneg κ0.le (S0.trans large)).trans more
  have cΩ := (bΩ.smul κ0.le).1.convex
  refine ⟨⟨⟨⟨all.1, K, K0, large.trans ((inv_smul_le_iff_of_pos K0).1 more)⟩, all.2.1⟩, pos,
      (((IsLean.flat fun p => C.classes.far.Z ((spot C s (p, 0)).1, 0)).add (.ends t)).add (lean.smul κ0.le)).mono (by simp)
        (by simpa [inv_mul_le_iff₀ K0] using (div_le_iff₀ σ0).1 K2),
      (middle.1.convex.add cΩ).congr fun _ => by dsimp; ring, ⟨all.2.2, (solid.2.add (ends t)).add (sΩ.smul κ0.le)⟩,
      ((mid bΩ).smul (sub_nonneg.2 (inv_le_one_of_one_le₀ K1))).1.convex.congr fun _ => by simp [place]; ring⟩,
    ⟨pos, ((first.smul K0.le).1.convex.add cR).congr fun _ => by dsimp; field_simp; ring, ?_, ?_, ((first.smul K0.le).1.convex.add cA).congr fun _ => by dsimp; field_simp; ring,
      fun g _ => ⟨all.1.fixed fun _ => g, wall.1.fixed fun _ => g⟩⟩⟩
  · exact ((tips.smul (add_pos (sub_pos.2 long) (exp_pos s)).le).1.convex.add cΩ).congr fun _ => by simp [place]; ring
  · refine (((middle.add (tips.smul (show 0 ≤ t - exp s by nlinarith only [long, sloped.1, exp_pos s]))).add ((line (-exp s)).sup zero)).1.convex.add cΩ).congr fun x => ?_
    have eq (m o y : ℝ) : m + (t - exp s) * |y| + max (-exp s * y) 0 + o = m + t * |y| + o - max (exp s * y) 0 := by
      have := max_zero_add_max_neg_zero_eq_abs_self (exp s * y)
      rw [abs_mul, abs_of_pos (exp_pos s)] at this
      rw [neg_mul]; linarith only [this]
    exact eq (C.classes.far.Z ((spot C s x).1, 0)) (K⁻¹ * Ω x) x.2

set_option maxHeartbeats 1600000 in
theorem hasBases {A : C.T.counted.Atlas} {R : Far.ModelWithoutLines C.o C.𝓖 A.model (fun (g : Unit → Special G.n) p => (g ())⁻¹ • p) (C.T.place · |>.1.det)}
    (k : Summit.Total.IsInnerBase C.target.square.full R.toFooted) : letI L := R.toFooted.line
    HasBases C a Λ s {Z | (L.Comes Z ∧ ∃ a > (0 : ℝ), L.size ≤ a • Z) ∧ L.IsInner Z} {Z | L.IsInner Z ∧ IsSolid C (Z ⟨·, 0⟩)} :=
  have _ : Fact (R.toFooted.line.size ∘ (·.1, 0) ≤ R.toFooted.line.size) := ⟨fun _ => by simp [Diagonal.True.Footed.size_line]⟩
  have chain (p : C.T.P × ℝ) := (Far.exists_scale (G := G) (-s)).choose_spec (C.pr p.1)
  hasBases_of a Λ s R.toFooted.line (k.size.size.both (k.size.line.same (by ext; simp [Diagonal.True.Footed.size_line])))
    (let ⟨_, z, l⟩ := k.size.size.1.exists_abs_le; fun p => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (l p)) z) k.own.1 (k.own.2 none)
    (R.seeded.line.isInner_comp_of_isOwn k.own.1 k.own.2 C.classes.outer.own (Summit.Exact.place C.k (-s) ∘ Prod.fst) _ chain (.inl rfl))
    ((R.seeded.line.isInner_comp_of_isOwn k.own.1 k.own.2 C.classes.far.own (spot C s) _ chain (.inr ⟨exp s, none, rfl⟩)).both
      (R.seeded.line.isInner_comp_of_isOwn k.own.1 k.own.2 C.classes.far.own (fun x => spot C s (x.1, 0)) _ chain (.inl (funext fun _ => mul_zero _))))
    ⟨by simpa [Diagonal.True.Footed.size_line, k.size_eq] using! IsSolid.size (C := C), .wall k s⟩

end FormsAsCovers.Summit.Robustness.Good
