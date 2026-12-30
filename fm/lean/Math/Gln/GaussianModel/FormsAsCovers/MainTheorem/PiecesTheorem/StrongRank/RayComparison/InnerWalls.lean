import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.SlightBases
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Factor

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

variable {G : Given} {C : Choices G} [C.HasGrids] (a : Choices.signs) (s : ℝ)

variable (C) in
def InnerWalls (𝓘 : Set (C.T.P × ℝ → ℝ)) : Prop := (∀ c ≥ 0, Prime.Strong.rounds C a s c ∈ 𝓘 ∧ (fun x => Prime.Strong.rounds C a s c (x.1, 0)) ∈ 𝓘) ∧
  (|·.2|) ∈ 𝓘 ∧ ∀ i, -core (C.shortWing a) s [] i ∈ 𝓘 ∧ (-core (C.shortWing a) s [] i)⁺ ∈ 𝓘

set_option maxHeartbeats 1600000 in
theorem innerWalls_of_isInner {d} {X : Summit.Model (C.T.P × ℝ) d} (R : Diagonal.True.Footed C.𝓖 X fun g : Unit → _ => turn C (g ())) [Fact (R.size ∘ (·.1, 0) ≤ R.size)]
    (size : R.Both (·.1, 0) R.size) (S0 : 0 ≤ R.size) (unit : ∀ f, R.IsInner fun p => (C.pr p.1).det.G f) (line : ∀ t : ℝ, R.IsInner (t • Prod.snd))
    (wide : R.IsInner (-placeClassProfile (C.shortWing a) s)) (wall : R.Both (·.1, 0) (C.classes.far.Z ∘ spot C s)) :
    InnerWalls C a s {Z | R.IsInner Z} := by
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
  exact ⟨fun c pos => (((wall.sup (middle.add ((line (exp s)).smul pos))).add wall).add above).2, tips.2.1, fun i => ⟨(deep i).2.1, ((deep i).sup zero).2.1⟩⟩

set_option maxHeartbeats 1600000 in
theorem innerWalls_of_isInnerBase {A : C.T.counted.Atlas} {R : Far.ModelWithoutLines C.o C.𝓖 A.model (fun (g : Unit → Special G.n) p => (g ())⁻¹ • p) (C.T.place · |>.1.det)}
    (k : Summit.Total.IsInnerBase C.target.square.full R.toFooted) : letI L := R.toFooted.line
    InnerWalls C a s {Z | L.IsInner Z} :=
  have _ : Fact (R.toFooted.line.size ∘ (·.1, 0) ≤ R.toFooted.line.size) := ⟨fun _ => by simp [Diagonal.True.Footed.size_line]⟩
  have chain (p : C.T.P × ℝ) := (Far.exists_scale (G := G) (-s)).choose_spec (C.pr p.1)
  innerWalls_of_isInner a s R.toFooted.line (k.size.size.both (k.size.line.same (by ext; simp [Diagonal.True.Footed.size_line])))
    (let ⟨_, z, l⟩ := k.size.size.1.exists_abs_le; fun p => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (l p)) z) k.own.1 (k.own.2 none)
    (R.seeded.line.isInner_comp_of_isOwn k.own.1 k.own.2 C.classes.outer.own (Summit.Exact.place C.k (-s) ∘ Prod.fst) _ chain (.inl rfl))
    ((R.seeded.line.isInner_comp_of_isOwn k.own.1 k.own.2 C.classes.far.own (spot C s) _ chain (.inr ⟨exp s, none, rfl⟩)).both
      (R.seeded.line.isInner_comp_of_isOwn k.own.1 k.own.2 C.classes.far.own (fun x => spot C s (x.1, 0)) _ chain (.inl (funext fun _ => mul_zero _))))

end FormsAsCovers.Summit.Robustness.Good
