import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Compactness
import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Rationality
import Gln.GaussianModel.SteinbergRankThree.Line.Theta.ClassField
import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.Main
import Gln.GaussianModel.SteinbergRankThree.Line.Frames.ExactFrameReduction
import Gln.GaussianModel.SteinbergRankThree.Line.Legs.ConstantLeg
import Gln.GaussianModel.SteinbergRankThree.Line.Box.Main
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Legs Filter Topology SteinbergRankThree.Line.Theta
open GaussianFoundations.Ideles (primeClass)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {v : Ideles.Place F} {j : F →+* Qbar} {τ : Scale} {L L' : Lin} [World L] [World L'] {W : AllFields τ L}
  {𝒯 𝒱 : Ultrafilter ℕ} {e : ℕ → ℕ+} (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (S : Design v (W.wide j)) {x : Away v}

namespace Theta.Design

def stretch : Design v ((AllFields.stretch Λ fun _ => W).wide j) :=
  { S with
    P₀ := Stretch.pattern Λ S.P₀
    balanced := S.balanced.stretch Λ
    big := by rw [Stretch.pattern_comap]; exact Stretch.unstable Λ W j _ S.big
    dial := Stretch.dial Λ S.dial
    spec := ⟨S.spec.1, S.spec.2.1, fun y => (Stretch.const Λ).on (S.spec.2.2 y)⟩ }

theorem B_stretch : (S.stretch Λ).B = S.B := Set.ext fun _ => forall₂_congr fun _ _ => by simp [μ, stretch]; rfl

def seq (x : Away v) (c : Cl F) (m : ℕ) : L.Sub Unit := S.V x (c⁻¹ * primeClass v ^ m) (.exp (Ideles.pos c))

end Theta.Design

namespace DeepLine
variable [Datum]

def const (D : DeepLine v j W 𝒱) : PartialFieldEmb (constants L) D.K :=
  (D.point.toPPoint _).toPartialFieldEmb fun _ _ _ _ x y => ((D.point.rk_eq _).symm.trans (congrArg rk (D.deep.hat_sup x y))).le

def setting (D : DeepLine v j W 𝒱) : SteinbergRankThree.Line.Theta.Setting (W.wide j) D.deep.hat D.const D.C where
  toDesign := S
  le := D.deep.free
  const _ := rfl
  bridge := D.line.bridge _ _ (ExactLines.out _) fun R a l b => by
    have e : (fun i => (a i).map (D.deep.num.comp j)) = fun i => ((a i).map D.Q.pos).map (algebraMap D.𝕜.field _) := by ext; exact D.num_eq _
    rw [adic_op, ← e]
    exact D.deep.hat_act j R a l (e ▸ b)

variable {Λ S} {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L} {N : Cover Θ Z} {A : Artin Z F} {ψ : PartialFieldEmb N.field L'} (D : DeepLine v j (.stretch Λ fun _ => W) 𝒱)
  (st : Stretches N Λ ψ) (flows : ∀ x ∈ S.B, Flows N A.group (S.V x)) (b : x ∈ S.B)
include st flows b

theorem Θ_eq (c) {s : ℝ} (p : 0 < s) : (D.setting (S.stretch Λ)).Θ x c s = lower ψ D.deep.hat fun m => S.V x (c * primeClass v ^ m) s :=
  congrArg (Maass.Legs.Theta.red _) (funext fun _ => (st.box W j S.dial S.P S.off (S.unmarked b) (flows x b) _ p).symm)

omit b in
theorem eq_of_same {u : Cl F} (h : ∀ Φ, IsFormula Φ → Tendsto (fun n : ℕ =>
    rk (Φ fun x : S.B => lower ψ D.deep.hat fun m => S.V x (primeClass v ^ n * u * primeClass v ^ m) 1) -
      rk (Φ fun x => lower ψ D.deep.hat fun m => S.V x (primeClass v ^ n * primeClass v ^ m) 1)) 𝒱 (𝓝 0)) : ∃ a, u = Ideles.atFin v a := by
  obtain ⟨T, mem, eq⟩ : ∃ T : SteinbergRankThree.Line.Theta.Setting ((AllFields.stretch Λ fun _ => W).wide j) D.deep.hat D.const D.C, T.B = S.B ∧
      ∀ x ∈ S.B, ∀ c, T.Θ x c 1 = lower ψ D.deep.hat fun m => S.V x (c * primeClass v ^ m) 1 :=
    ⟨D.setting (S.stretch Λ), S.B_stretch Λ, fun _ b c => D.Θ_eq st flows b c one_pos⟩
  refine T.eq_of_same D.line 𝒱 fun Φ f => ?_
  specialize h _ (f.comp (Set.inclusion mem.le))
  simpa only [fun y : T.B => eq y (mem.le y.2)] using h

theorem rational [Sheaves L] [Places L] [Integers.Large L] (inert : IsInert N A v)
    (legs : TwoLegs N A.rel 𝒱 (primeClass v ^ ·) fun (x : S.B) c => S.V x c 1) (faithful : D.IsFaithful) :
    ∃ X, (idelic N A.rel X ∧ On (S.R ∪ S.dial.sites) X) ∧ ∀ z c, (z, c) ∈ A.rel → D.point (ψ (N.act z X)) = lower ψ D.deep.hat (S.seq x c) := by
  obtain ⟨emb, eq⟩ := faithful
  have t : Tendsto (fun m : ℕ => primeClass v ^ m) atTop (fine F) := by simpa using SteinbergRankThree.Line.Theta.tendsto_pow v 1
  obtain h | ⟨u, n, h⟩ := Frozen.dichotomy (V := fun (x : S.B) c => S.V x c 1) (ψ := ψ) (hat := D.deep.hat) (emb := emb.compPartialFieldEmb ψ) inert (fun _ _ X _ => eq (ψ X)) D.deep.free t S.finite.countable
    (fun (x : S.B) c => ⟨S.on_V x.2 one_pos c, (flows x x.2).mem c 1 one_pos⟩) (fun _ u x => S.V_unit x.2 one_pos u) legs
  · obtain ⟨X, m, h⟩ := h ⟨x, b⟩
    replace h z c (r : (z, c) ∈ A.rel) : emb (ψ (N.act z X)) = lower ψ D.deep.hat (S.seq x c) := (h z c r).symm.trans <| congrArg _ <| funext fun m => by
      rw [(flows x b).act z (A.mem_group.2 ⟨c, r⟩) _ 1 one_pos, mul_one, Flow.exp, A.pos_eq r]; rfl
    have one := h 1 1 (one_mem _)
    rw [N.act.one_apply m] at one
    refine ⟨X, ⟨mem_idelic.2 ⟨m, fun g r => (ψ.eq_iff (N.act.mem g m) m).1 (emb.eq_iff.1 ((h g 1 r).trans one.symm))⟩, ?_⟩, by simpa only [eq] using h⟩
    obtain ⟨X, rfl⟩ := N.field.exists_incl m
    rw [SitedFieldEmbedding.on_iff, ← ψ.toSitedFieldEmbedding.on_iff, ← emb.on_iff, PartialFieldEmb.toFEmb_apply, one]
    exact on_lower (fun _ => (flows x b).mem _ _ (Real.exp_pos _)) fun _ => S.on_V b (Real.exp_pos _) _
  exact ((D.eq_of_same st flows fun Φ f => (h Φ f).comp (t.mono_left D.deep.free)).elim n).elim

end DeepLine
end SteinbergRankThree.Line
