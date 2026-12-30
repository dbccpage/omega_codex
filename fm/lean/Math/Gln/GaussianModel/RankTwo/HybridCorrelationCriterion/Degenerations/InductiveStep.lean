import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.TwistedSheafDegeneration
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.RestrictionToSurface

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Algebraicity₂ Multi
variable {A₀ A N N' P P' B B' C : Multi} {n : ℕ}

theorem Multi.Hom.homUltrapower_comp {I : Type} (g : P.Hom B) (f : A.Hom P) (𝒰 : Ultrafilter I) : (g.upow 𝒰).comp (f.upow 𝒰) = (g.comp f).upow 𝒰 :=
  Multi.Hom.ext (SitedFieldEmbedding.uprod_comp ..).symm

theorem Multi.Hom.ultrapower_cl_diag_cl {I : Type} (p : P.Hom B) (𝒰 : Ultrafilter I) (j α) : (p.upow 𝒰).cl j ((P.diag 𝒰).cl j α) = (B.diag 𝒰).cl j (p.cl j α) :=
  Prod.ext rfl <| (IsChange.prim_prim _ _ (((B.diag 𝒰).comp p).change j) (by simp) _).trans (IsChange.prim_prim _ _ _ rfl _).symm

namespace Links
variable (T : Links A₀ n) {g : A₀.Hom P} {g' : A₀.Hom P'} {p : P.Hom B} {p' : P'.Hom B} {i : C.Hom B}

theorem curve_apply (α t) : T.curve g α t =
    T.balls ⟨t.B, t.f.comp (g.upow T.𝒰), t.X⟩ + ∑ j, T.w j * dot (t.f.cl j ((P.diag T.𝒰).cl j (α j))) (t.B.fibre T.u t.X j) := by
  simp only [curve, Pi.add_apply, Finset.sum_apply]; rfl

theorem curve_agree {α α' X} (c : p.comp g = p'.comp g') (a : ∀ j : Fin n, Agree (i.change j) (p.cl j (α j)) (p'.cl j (α' j)))
    (x : ((C.upow T.𝒰).scaled T.u n).Rational X) :
    T.curve g α ⟨_, p.upow _, fun m => (i.upow _).sys (X m)⟩ = T.curve g' α' ⟨_, p'.upow _, fun m => (i.upow _).sys (X m)⟩ := by
  simp only [curve_apply, Hom.homUltrapower_comp, c, fibre_map (A := _) T.pos _ x]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  rw [p.ultrapower_cl_diag_cl, p'.ultrapower_cl_diag_cl]; exact ((a j).upow ((C.diag _).change j) ((i.upow _).change j) ((B.diag _).change j)).dot_eq _

theorem lowers [NeZero n] {base : A₀.Hom A} {g : A₀.Hom N} {g' : A₀.Hom N'} {near : N.Hom B} {near' : N'.Hom B'} {far : A.Hom B} {far' : A.Hom B'} {α₀ α₁ α₂ α₃} (𝓛)
    (c : near.comp g = far.comp base) (c' : near'.comp g' = far'.comp base)
    (blind : ∀ R : Set Site, R.Countable → R.Infinite → ∃ δ : Deg g.emb g'.emb R, δ.Rises near.emb near'.emb far.emb far'.emb)
    (c₀ : T.curve base α₀ ∈ curves _ T.u n) (c₁ : T.curve base α₁ ∈ curves _ T.u n) (c₂ : T.curve g α₂ ∈ curves _ T.u n) (c₃ : T.curve base α₃ ∈ curves _ T.u n)
    (a₃ : ∀ j : Fin n, Agree (far.change j) (far.cl j (α₃ j)) (near.cl j (α₂ j))) (a₂ : ∀ j : Fin n, Agree (near.change j) (near.cl j (α₂ j)) (far.cl j (α₁ j)))
    (a₁ : ∀ j : Fin n, Agree (near'.change j) (far'.cl j (α₁ j)) (far'.cl j (α₀ j))) :
    Lowers T.u 𝓛 (base.upow T.𝒰) (base.upow T.𝒰) (T.curve base α₃ ⟨_, Multi.id _, ·⟩) (T.curve base α₀ ⟨_, Multi.id _, ·⟩) := by
  have e := congrArg (·.emb) ((near.homUltrapower_comp g T.𝒰).trans (c ▸ (far.homUltrapower_comp base T.𝒰).symm))
  have e' := congrArg (·.emb) ((near'.homUltrapower_comp g' T.𝒰).trans (c' ▸ (far'.homUltrapower_comp base T.𝒰).symm))
  have one := Lowers.of_rises (𝓛 := 𝓛) (f := base.upow _) (f' := g.upow _) (i := far.upow T.𝒰) (i' := near.upow T.𝒰) (p := near.upow _) (p' := near.upow _) T.top c₂
    fun _ => exists_shadow e.symm _
  have two := Lowers.of_rises (𝓛 := 𝓛) (f := g.upow _) (f' := g'.upow _) (i := near.upow T.𝒰) (i' := near'.upow T.𝒰) (p := far.upow _) (p' := far'.upow _) T.top c₁
    fun R r i => (blind R r i).elim fun _ h => ⟨_, h.upow _⟩
  have three := Lowers.of_rises (𝓛 := 𝓛) (f := g'.upow _) (f' := base.upow _) (i := near'.upow T.𝒰) (i' := Multi.id _) (p := far'.upow _) (p' := Multi.id _) T.top c₀
    fun _ => exists_shadow e' _
  have id (X : Sys (MultiSurfaceFunctions n (A.upow T.𝒰).k)) : (Multi.id _).sys X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp
  simp only [id] at three
  exact (one.mono fun _ x => (T.curve_agree c.symm a₃ x.rational).ge.trans (curve_map (A := _) c₃ (Multi.id _) (far.upow _) x.rational).le).trans T.top <|
    (two.mono fun _ x => (T.curve_agree c a₂ x.rational).ge).trans T.top (three.mono fun _ x => (T.curve_agree rfl a₁ x.rational).ge)

end Links
end RankTwoForms.Hybrid
