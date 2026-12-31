import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinettiRanks
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.SymmetricSites
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Equiv

variable {M : Lin} [Sited M]

theorem State.isOrbits (s : State M) : IsOrbits s.orbits where
  mul h := fun ⟨A, e⟩ => ⟨{ A with X := perm h A.X }, fun g => by simp [← e, Formula.eval, perm_mul]⟩
  rk_eq := s.rk_orbits
  support := fun ⟨A, e⟩ => (Sited.exists_fixed A.X).imp fun _ h => ⟨h.1, fun g f => by simp [← e, Formula.eval, h.2 g f]⟩

abbrev State.of {F : Lin} [Sited F] (φ : Lax M F) (h : ∀ {ι : Type} [Finite ι] (g) (X : M.Sub ι), φ (perm g X) = perm g (φ X)) : State M :=
  ⟨F, φ, fun f g X => by simp [h, ← Hom.map_comap]⟩

theorem Exact.exists_field (T : Exact M) {P : Set (State M)} (closed : IsClosed P) (start : .self M ∈ P)
    (cut : ∀ s ∈ P, ∀ (c : s.Cut) b, c.state b ∈ P) :
    ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (φ : Lax M F) (h : _), T.Keeps φ ∧ .of φ @h ∈ P := by
  obtain ⟨s, p, k, pure⟩ := State.exists_pure T closed start cut
  obtain ⟨F, _, i, e⟩ := s.isOrbits.exists_sited
  let _ : Tensor F := .ofRepresentatives (fun S Y => ∃ A : Formula M _, On S A.X ∧ ∀ g, A.eval (s.φ.comp (perm g).toLax) = i (perm g Y))
    (fun Y => let ⟨A, h⟩ := (e _).2 ⟨Y, fun _ => rfl⟩; (exists_on A.X).imp fun _ o => ⟨o.1, A, o.2, h⟩)
    (fun g ⟨A, o, h⟩ => ⟨{ A with X := perm g A.X }, On.image o g, fun k => by rw [← perm_mul, ← h]; simp [Formula.eval, perm_mul]⟩)
    fun {_ _ _ _ _ _ X Y} _ _ d ⟨A, a, x⟩ ⟨B, b, y⟩ => by
      have := pure A B a (On.compl b d)
      rw [show A.eval s.φ = i X by simpa [Formula.eval] using x 1, show B.eval s.φ = i Y by simpa [Formula.eval] using y 1] at this
      rw [← i.rk_eq, ← i.rk_eq X, ← i.rk_eq Y, Lin.Sub.tens, i.map_inf, i.map_left, i.map_right]; exact this
  choose ψ q using fun (ι : Type) [Finite ι] (X : M.Sub ι) => (e _).1 (s.orbits_value X)
  have r (ι : Type) [Finite ι] (X) : i (ψ ι X) = s.φ X := by simpa using q ι X 1
  let φ : Lax M F := ⟨fun X => ψ _ X, i.eq_iff.1 (by simp [r]), i.eq_iff.1 (by simp [r]), fun l => i.le_iff.1 (by simpa [r] using s.φ.le_comap l)⟩
  have t {ι : Type} [Finite ι] (X : M.Sub ι) : i (φ X) = s.φ X := r ..
  have h {ι : Type} [Finite ι] (g) (X : M.Sub ι) : φ (perm g X) = perm g (φ X) := i.eq_iff.1 ((t _).trans (q ..).symm)
  let j := udiag (hyperfilter ℕ) F
  refine ⟨_, inferInstance, inferInstance, j.toLax.comp φ, fun g X => by simp [h, j.map_perm],
    Keeps.comp ⟨fun x => by rw [← i.rk_eq, t, k.rk_eq x], fun x a b => i.eq_iff.1 (by simpa [t] using k.map x a b)⟩ j.toEmb, ?_⟩
  refine ((State.inducing.inseparable_iff.1 (.of_eq (funext fun k => ?_))).mem_closed_iff closed).1 p
  simp only [State.type, Lax.comp_apply, ← t, ← Hom.map_comap, Emb.rk_eq]

end SteinbergRankThree.Bundles.DeFinettiTheory
