import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Defs

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory

variable [Datum] {I J : Type}

namespace Map

variable {P Γ H P' Γ' H' : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H'] (f : Map P' Γ' H' P Γ H)

theorem sect_one {δ : H → P → ℝ} (h : IsVertical Γ δ) (l) : f.sect (.one h l) = .one (f.isVertical h) fun _ _ => l .. := by
  unfold sect Sect.one; congr 1; exact f.line_vert h

theorem sect_const (n) : f.sect (.const P Γ H n) = .const P' Γ' H' n := by unfold sect Sect.const; congr 1; exact f.line_vert (.intCast n)

theorem sect_mul (s t : Sect P Γ H) : f.sect (s.mul t) = (f.sect s).mul (f.sect t) := rfl

variable [LeafAction P Γ] {p : Polarisation P Γ} {p' : Polarisation P' Γ'} (h : (f.line (p.line H)).Tame p') (e : J → I)

def gen : Gen H p → Gen H' p' := Sum.map (fun c => let s := f.sect (Gen.sect (.inl c))
  ⟨s.line, c.α, s.Z, s.θ, s.measurable, s.unit, s.le, s.permutes, s.small, s.apart, f.tame h (Gen.tame _)⟩) id

@[simp] theorem sect_gen : ∀ c, (f.gen h c).sect = f.sect c.sect | .inl _ => rfl | .inr n => (f.sect_const n).symm

abbrev ring : Scalars H p J →ₐ[ℚ] Scalars H' p' I := MvPolynomial.rename (Sum.map (f.gen h) (Prod.map e id))

theorem rep {x s} (r : Rep x s) : Rep (f.ring h e x) (f.sect s) := by
  induction r with
  | gen c => simpa using Rep.gen (I := I) (f.gen h c)
  | one => rw [map_one, sect_one]; exact .one ..
  | mul _ _ a b => rw [map_mul]; exact a.mul b

variable [Fintype J]

open Classical in
def wt : LinePencilWeight H p J →+ LinePencilWeight H' p' I := .mk' (fun μ => (⟨f.line μ.1, f.tame h μ.1.2⟩, ∑ j, Pi.single (e j) (μ.2 j))) fun _ _ =>
  Prod.ext rfl (by simp [Pi.single_add, Finset.sum_add_distrib])

@[simp] theorem wt_fst (μ) : (f.wt h e μ).1.1 = f.line μ.1 := rfl

theorem wt_snd [DecidableEq I] (μ) : (f.wt h e μ).2 = ∑ j, Pi.single (e j) (μ.2 j) := by simp only [wt, AddMonoidHom.mk'_apply]; convert rfl

@[simp] theorem wt_line (μ) : f.wt h e (μ, 0) = (⟨f.line μ, f.tame h μ.2⟩, 0) := by simp [wt]

@[simp] theorem wt_pencil (j) : f.wt h e (.pencil j) = .pencil (e j) := by
  classical
  exact Prod.ext rfl (by rw [wt_snd, Fintype.sum_eq_single j] <;> simp +contextual)

theorem isMonomial {μ x} (m : IsMonomial μ x) : IsMonomial (f.wt h e μ) (f.ring h e x) := by
  induction m with
  | rep r => rw [wt_line]; exact .rep (f.rep h e r)
  | pencil j k => simpa using .pencil (e j) k
  | mul _ _ a b => rw [map_add, map_mul]; exact a.mul b

theorem isNet {n μ} {x : Fin n → Scalars H p J} (m : IsNet μ x) : IsNet (f.wt h e μ) fun c => f.ring h e (x c) := by
  cases m with
  | sectionSystem W t r => rw [wt_line]; exact .sectionSystem (f.sectionSystem W) _ fun c => f.rep h e (r c)
  | pencil j => simpa using .pencil (e j)

end Map

variable [TatePeriod] [Fintype I] [Fintype J] (e : J → I)

abbrev Map.factors := Map.pull e (Prod.map e (id : Fin 2 → Fin 2))

theorem wt_pull (j μ) : (Map.factors e).wt (Map.tame_pull _ _) e ((power J).pull j μ) = (power I).pull (e j) μ := Map.wt_line ..

@[simps] def weightsHom : (weights J).Hom (weights I) where
  φ := (Map.factors e).wt (Map.tame_pull _ _) e
  nef h := by classical exact ⟨Map.nef _ h.1, by rw [Map.wt_snd]; exact Finset.sum_nonneg fun j _ => Pi.single_nonneg.2 (h.2 j)⟩
  ψ := .mk' (fun δ => ⟨_, (Map.factors e).isVertical δ.2⟩) fun _ _ => rfl
  inf _ _ := rfl
  wt δ := Prod.ext (Subtype.ext ((Map.factors e).line_vert δ.2).symm) (by classical exact (Finset.sum_eq_zero fun _ _ => Pi.single_zero _).symm)
  ring := (Map.factors e).ring (Map.tame_pull _ _) e
  sec m := Submodule.span_mono (image_subset_iff.2 fun _ => Map.isMonomial _ _ e)
    (Submodule.apply_mem_span_image_of_mem_span ((Map.factors e).ring (Map.tame_pull _ _) e).toLinearMap m)
  net := Map.isNet _ _ e
  cones := by
    rintro _ ⟨j, rfl⟩
    refine ⟨_, ⟨e j, rfl⟩, (AddSubmonoid.closure_le (S := ((power I).cone (e j)).comap ((Map.factors e).wt (Map.tame_pull _ _) e))).2 ?_⟩
    rintro _ (rfl | ⟨μ, n, rfl⟩) <;> rw [SetLike.mem_coe, AddSubmonoid.mem_comap]
    exacts [by rw [Map.wt_pencil]; exact (power I).pencil_mem _, wt_pull e j μ ▸ (power I).pull_mem (e j) n]
  unit := rfl

variable (f : RealForm) (s : ℤˣ) (j : J)

theorem RealForm.bump_factor (U) : (f.factor s (e j)).bump U = (weightsHom e).ψ ((f.factor s j).bump U) := rfl

theorem RealForm.curve_factor (t i) : (f.factor s (e j)).curve t i = (weightsHom e).φ ((f.factor s j).curve t i) := by
  symm; fin_cases i; exacts [wt_pull e j _, wt_pull e j _, Map.wt_pencil _ (Map.tame_pull _ _) e j]

theorem RealForm.base_factor : (f.factor s (e j)).base = (weightsHom e).φ (f.factor s j).base :=
  ((map_add _ _ _).trans (congrArg₂ _ (wt_pull e j _) (Map.wt_pencil _ (Map.tame_pull _ _) e j))).symm

end SteinbergRankThree.Bundles
