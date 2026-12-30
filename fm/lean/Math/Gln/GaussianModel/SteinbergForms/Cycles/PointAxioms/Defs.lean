import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Defs

namespace SteinbergForms.Frames
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] (S : Frames Ω G P)

structure At {V : Type} (t : Width) (w : V → Width) (U : V → Frame Ω G P) : Prop extends S.IsFamily U where
  pos : t.Pos
  width (v) : (U v).width = t * w v

structure Listed : Prop where
  upper {ψ : Cell G} {w : Fin 2 → Width} : S.Small ψ → (∀ v, (w v).Pos ∧ S.bound • ψ.peak ≤ w v) → ∀ ε > 0, ∃ χ, ψ.Inside χ ∧ ∀ t U, S.At t w U →
    exc ((U 0).D (U 1) (t • ψ)) ((U 0).D (U 1) (t • χ)) ≤ ε * ∏ v, ((U v).unit * G.vol t)
  mul {ψ χ : Cell G} {w : Fin 2 → Width} : S.Small ψ → (∀ v, (w v).Pos ∧ S.bound • ψ.peak ≤ w v) → ψ.Inside χ → ∀ᶠ A in G.thin, ∀ t U, S.At t w U → ∀ x,
    (U 0).space ⊓ (U 1).K x (t • χ) ≤ (U 0).D (U 1) (t • ψ) ⊔ (U 0).K x (t • A)
  list {J : Type} [Fintype J] {ψ A : Cell G} {w : Option (Option J) → Width} (j) : S.Small ψ → (∀ v, (w v).Pos) → S.bound • ψ.peak ≤ w (some j) ⊓ w none → A ≠ 0 →
    ∃ (n : ℕ) (y : Fin n → P), ∀ᶠ α in Filter.pi fun _ : J => G.thin, ∀ t U, S.At t w U →
      letI N := (U (some j)).D (U none) (t • ψ) ⊔ univ.sup fun i => (U (some none)).D (U (some (some i))) (t • α i)
      Frame.joint U ⊓ (univ.inf fun k => N ⊔ (U (some none)).K (y k) (t • A)) ≤ N

structure Original : Prop extends S.Scalars where
  listed : S.Listed

end SteinbergForms.Frames
