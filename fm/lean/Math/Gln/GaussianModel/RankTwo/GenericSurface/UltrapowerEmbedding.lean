import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LegSymmetries
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.UltraproductTypes

noncomputable section
namespace RankTwoForms.Members.Realises
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Generic

variable {Ω Ω' : Lin} [Tensor Ω] [Sited Ω'] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {S : Members Ω} {Y : Coordinate W} (R : S.Realises Y)
  {I ι : Type} [Finite ι] {X : Ω.Sub ι} {𝒰 : Ultrafilter I} {l l' : I → Leg × Leg} {P : I → Problem} {B : G}

theorem base_le : R.base ≤ S.const := R.const_eq ▸ R.base.le_adjoin _

theorem ext_const (σ σ' : PartialFieldEmb S.const Ω') (b : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), R.base X → σ X = σ' X)
    (v : ∀ g m {e}, σ (S.value g m e) = σ' (S.value g m e)) (c : S.const X) : σ X = σ' X :=
  PartialFieldEmb.ext_adjoin (σ.restrict R.const_eq.ge) (σ'.restrict R.const_eq.ge) b (fun _ => v ..) (R.const_eq.le c)

theorem ext_letter (σ σ' : SitedFieldEmbedding Ω Ω') (b : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), R.base X → σ X = σ' X)
    (v : ∀ x, σ (S.letter x) = σ' (S.letter x)) (X : Ω.Sub ι) : σ X = σ' X := SitedFieldEmbedding.ext_adjoin σ σ' b v (R.generate.ge trivial)

section
variable (t : Tendsto l 𝒰 genericLegs) (t' : Tendsto l' 𝒰 genericLegs)

include t in
theorem exists_atLegs : ∃ σ : PartialFieldEmb S.const (FieldUltrapower 𝒰 L), (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), R.base X → σ X = udiag 𝒰 L (R.emb X)) ∧
    ∀ g m e, σ (S.value g m e) = ulim 𝒰 fun i => Y.member (.ofPoint g (l i).1 (l i).2 e) m :=
  let ⟨σ, a, b⟩ := (sameType_ultralimit (tendsToType_comp R.fixed t)).exists_emb
  ⟨σ.restrict R.const_eq.le, fun _ _ X x => by simp [a X x], fun g m e => b (⟨g, e⟩, m)⟩

@[irreducible] def atLegs : PartialFieldEmb S.const (FieldUltrapower 𝒰 L) := (R.exists_atLegs t).choose

theorem atLegs_base (h : R.base X) : R.atLegs t X = udiag 𝒰 L (R.emb X) := by unfold atLegs; exact (R.exists_atLegs t).choose_spec.1 ι X h

@[simp] theorem atLegs_value {e} (g m) : R.atLegs t (S.value g m e) = ulim 𝒰 fun i => Y.member (.ofPoint g (l i).1 (l i).2 e) m := by
  unfold atLegs; exact (R.exists_atLegs t).choose_spec.2 g m e

theorem atLegs_fixed {e} (g) : R.atLegs t (S.fixed g e) = ulim 𝒰 fun i => Y.val (.ofPoint g (l i).1 (l i).2 e) := by
  rw [← S.value_one, atLegs_value]; simp [Rules.member, Member.problem, Problem.ofPoint]

theorem atLegs_act (u : Member) (e : ∀ᶠ i in 𝒰, l' i = (u.leg 0 * (l i).1, u.leg 1 * (l i).2)) (c : S.const X) :
    R.atLegs t (S.act u X) = R.atLegs t' X := by
  refine R.ext_const ((R.atLegs t).comp ((S.act u).toPartialFieldEmb _) fun _ _ _ => S.const_act u) _ (fun X x => ?_) (fun g m _ => ?_) c
  · change R.atLegs t (S.act u X) = _
    simp [R.act_base u x, R.atLegs_base _ x]
  change R.atLegs t (S.act u _) = _
  simp only [S.act_value, atLegs_value]
  refine ultralimit_congr₄ ?_
  filter_upwards [e] with i e
  simp [e, Rules.member, problem_mul, problem_ofPoint u, mul_assoc]

theorem atLegs_mirror (e : ∀ᶠ i in 𝒰, l' i = (l i).swap) (c : S.const X) : R.atLegs t (S.mirror X) = R.atLegs t' X := by
  refine R.ext_const ((R.atLegs t).comp (S.mirror.toPartialFieldEmb _) fun _ _ _ => S.const_mirror) _ (fun X x => ?_) (fun g m _ => ?_) c
  · change R.atLegs t (S.mirror X) = _
    simp [R.mirror_base x, R.atLegs_base _ x]
  change R.atLegs t (S.mirror _) = _
  simp only [S.mirror_valueOn, atLegs_value]
  refine ultralimit_congr₄ ?_
  filter_upwards [e] with i e
  rw [e, ← flip_ofPoint]
  exact Y.val_eq (near_flip m rfl)

theorem atLegs_congr (e : ∀ᶠ i in 𝒰, l' i = l i) (c : S.const X) : R.atLegs t X = R.atLegs t' X := by
  simpa using R.atLegs_act t t' 1 (by simpa using e) c

end

variable (t : Tendsto P 𝒰 (genericLimit B))

include t in
theorem exists_atProblems : ∃ σ : SitedFieldEmbedding Ω (FieldUltrapower 𝒰 L), (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), R.base X → σ X = udiag 𝒰 L (R.emb X)) ∧
    ∀ x, σ (S.letter x) = ulim 𝒰 fun i => Y.letter (P i) x :=
  let ⟨σ, a, b⟩ := (sameType_ultralimit (tendsToType_comp (R.moving B) t)).exists_emb
  ⟨σ.after (.id Ω) fun _ _ _ => R.generate.ge trivial, fun _ _ X x => by simp [a X x], b⟩

@[irreducible] def atProblems : SitedFieldEmbedding Ω (FieldUltrapower 𝒰 L) := (R.exists_atProblems t).choose

theorem atProblems_base (h : R.base X) : R.atProblems t X = udiag 𝒰 L (R.emb X) := by
  unfold atProblems; exact (R.exists_atProblems t).choose_spec.1 ι X h

@[simp] theorem atProblems_letter (x) : R.atProblems t (S.letter x) = ulim 𝒰 fun i => Y.letter (P i) x := by
  unfold atProblems; exact (R.exists_atProblems t).choose_spec.2 x

@[simp] theorem atProblems_member (m) : R.atProblems t (S.member m) = ulim 𝒰 fun i => Y.member (P i) m := R.atProblems_letter t (none, m)

protected instance hasLim (e : R.Expr ι) : HasLim fun i => R.eval e (P i) :=
  (hasLim_eval (s := fun _ => Unit) (E := fun _ => L) (j := fun _ => R.emb) (B := fun i => Y.letter (P i)) e :)

theorem atProblems_generic (e : R.Expr ι) : R.atProblems t (R.generic e) = ulim 𝒰 fun i => R.eval e (P i) :=
  map_eval (j := fun _ => R.emb) _ (fun _ _ _ x => by simp [R.atProblems_base t x]) (R.atProblems_letter t) e

theorem atProblems_const (t' : Tendsto (fun i => ((P i).s, (P i).w)) 𝒰 genericLegs) (c : S.const X) : R.atProblems t X = R.atLegs t' X :=
  R.ext_const ((R.atProblems t).toPartialFieldEmb _) _ (fun _ x => (R.atProblems_base t x).trans (R.atLegs_base t' x).symm)
    (fun g m e => (R.atProblems_letter t (some ⟨g, e⟩, m)).trans (R.atLegs_value t' g m).symm) c

end RankTwoForms.Members.Realises
