import Gln.GaussianModel.SteinbergForms.TrueCovers.Statement.Covers
import Gln.GaussianModel.SteinbergForms.TrueCovers.Patching.Main
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Main
import Gln.GaussianModel.SteinbergForms.Automorphic.Consequences
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.GaloisRepresentations
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.RiemannHypothesis
import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.Main
import Gln.GaussianModel.LanglandsGroup.Main

namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory SteinbergForms.Statement
open GaussianFoundations.Ideles (Place pnorm)
open SteinbergRankThree.Statement (charAt)
variable {F : Type} [Field F] [NumberField F] {α : Place F → Multiset ℂ} {L : Lin} [World L] [Integers.Large L]

theorem represents (Θ : Integers.Theta L) (h : Equipped L) (k : IsIrreducibleCover α) : Represents Θ α :=
  have ⟨Z, N, abs⟩ := CountablyMany.exists_absolute Θ
  have ⟨⟨Λ⟩, k⟩ := k L Θ Z N h abs
  have ⟨n, ρ, e, _⟩ := k Λ
  ⟨Z, N, Λ, n, ρ, e.mono fun _ => And.right⟩

theorem tensors {Form} (k : ∀ α, Form α → IsIrreducibleCover α) (t : IsProduct Form α) : LanglandsGroupTheory.Statement.Riemann α := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := exists_equipped
  refine Represents.riemann (Θ := Θ) ?_
  induction t with
  | form f => exact represents Θ h (k _ f)
  | object o =>
    obtain ⟨Z, N, abs⟩ := CountablyMany.exists_absolute Θ
    obtain ⟨⟨Λ⟩, all⟩ := LanglandsGroupTheory.Main.theorem2 L Θ h abs F
    exact ⟨Z, N, Λ, all Λ _ (o.imp_right (.imp_right .inl))⟩
  | tensor _ _ a b => exact a.tensor b
  | symmetric m _ a => exact a.symmetric m
  | exterior m _ a => exact a.exterior m
  | sum _ _ a b => exact a.add b
  | dual _ a => exact a.dual

theorem entireRiemann {n : ℕ} {α : Place F → Fin n → ℂ} (k : IsIrreducibleCover fun v => Finset.univ.val.map (α v))
    (h : ∀ χ, ∀ᶠ S : Finset (Place F) in atTop, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L s)) : EntireRiemann α := fun χ => by
  filter_upwards [h χ, tensors (fun _ => id) (.tensor (.object (.inr (.inl ⟨χ, rfl⟩))) (.form k))] with S ⟨L, d, e⟩ ⟨M, T, c, prod, zeros⟩
  have (z : ℂ) (s) : LanglandsGroupTheory.Statement.tensor {z} s = s.map (z * ·) := by simp [LanglandsGroupTheory.Statement.tensor, SProd.sprod, Multiset.product]
  simp only [this, Multiset.map_map] at prod
  have p : Differentiable ℂ fun s => (T.map fun τ : ℝ => s - (1 + τ * Complex.I)).prod := Multiset.induction_on T (by simp) fun _ _ _ => by simp; fun_prop
  refine ⟨L, d, e, fun s l z => zeros s l ((Analysis.agree_analytic (τ := 1) (c.analyticOnNhd (HeckeCharacters₂.isOpen_re 0)) (fun s _ => (d.fun_mul p).analyticAt s)
    (fun s l => (div_eq_iff fun z => ?_).1 ((prod s l).unique (e s l))) s l).trans (by simp [z]))⟩
  obtain ⟨τ, -, z⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 z)
  simp [sub_eq_zero.1 z] at l

variable [HasCovers]

theorem trueCovers : TrueCovers := fun _ _ _ _ ⟨_, _, _, _, _, a, st, r, e⟩ _ _ _ _ _ _ h abs => ⟨((Analysis.represents_one h).absolute abs).1, fun Λ =>
  have ⟨ρ, k, s⟩ := HasCovers.out Λ h abs a st r; ⟨_, ρ, Λ.eventually_exists.and (e ▸ k), s⟩⟩

theorem trueRationalCovers : TrueRationalCovers := fun t _ ⟨_, _, ⟨l, _, st⟩, e⟩ _ _ _ _ _ N h abs => ⟨⟨LanglandsGroupTheory.Forms.rationalLabels N⟩, fun Λ =>
  have ⟨ρ, k, s⟩ := exists_rational t h abs Λ l st; ⟨_, ρ, Λ.eventually_exists.and (e ▸ k), s⟩⟩

theorem trueClaims (old : Claims) : UnconditionalRiemannHypotheses where
  riemann a st r := entireRiemann (trueCovers _ _ ⟨_, _, _, _, _, a, st, r, rfl⟩) fun χ => (old.riemann a st r χ).mono fun _ => .imp fun _ => .imp_right And.left
  tensors := tensors (trueCovers _)
  galois a st r := have ⟨_, _, _, ⟨Θ⟩, h⟩ := exists_equipped; galois h a r (represents Θ h (trueCovers _ _ ⟨_, _, _, _, _, a, st, r, rfl⟩))

theorem trueRationalClaims : RationalGivenBaseChangeJacquetLanglands := fun t => by
  obtain ⟨_, _, _, ⟨Θ⟩, h⟩ := exists_equipped
  refine ⟨fun ⟨l, _, st⟩ => ?_, tensors (trueRationalCovers t), fun s => galois_of_cover h (three_pos.trans_le s.1) (represents Θ h (trueRationalCovers t _ ⟨_, _, s, rfl⟩))⟩
  obtain ⟨_, N, abs⟩ := CountablyMany.exists_absolute Θ
  obtain ⟨ρ, k, s⟩ := exists_rational t h abs (LanglandsGroupTheory.Forms.rationalLabels N) l st
  exact fun χ => (riemann_of_strong h abs (by omega) k s).mono fun _ h => h χ

end SteinbergForms.Actual
