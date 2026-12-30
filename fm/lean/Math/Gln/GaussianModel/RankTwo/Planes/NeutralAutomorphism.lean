import Gln.GaussianModel.RankTwo.Planes.FactorExchange
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Lin.Sub
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Θ : L.Sub (Unit ⊕ Unit)} {P : Problem}

theorem turn_eq_relImage (X : L.Sub Unit) : turn Θ X = Θ.relImage X := by
  ext x; constructor
  · rintro ⟨y, h, rfl⟩
    simp [packAlong] at h
    exact ⟨fun k => y (Sum.map ((), ·) (fun _ => ()) k), ⟨by simpa using h.2 (), h.1 ()⟩, by simp⟩
  · rintro ⟨y, h, rfl⟩
    simp at h
    exact ⟨fun k => y (Sum.map (·.2) id k), by simpa [packAlong, Function.comp_def, show (fun _ : Unit => ()) = id from rfl] using ⟨h.2, fun _ => h.1⟩, by simp⟩

variable (Y : Rules W) (n : Neutral Θ) (k : IsPacking Θ) {S : Set Site} (c : S.Countable) (o : ∀ P : Problem, On S (turn Θ (Y.val P)))

def Rules.turned : Rules W where
  __ := Y
  val P := turnEmb k (Y.val P)
  sites := S
  countable := c
  on P := by rw [turnEmb_apply]; exact o _
  rk_val _ := (Emb.rk_eq ..).trans (Y.rk_val _)
  bdl P := by rw [turnEmb_apply, turn_eq_relImage]; exact Class.map _ (Class.inf _ (Class.comap _ (Y.bdl _)) n.1)
  dist_near h := by rw [Emb.dist_eq]; exact Y.dist_near h
  ht_bound h := by rw [turnEmb_apply, turn_eq_relImage]; exact (ht_relImage_le n.1 (Y.bdl _)).trans (by simpa [n.2] using Y.ht_bound h)
  dist_congruent m h := by
    have (X : L.Sub Unit) : X ∈ Set.Icc (Θ.comap .inl) (Θ.map .fst) := ⟨fun x h => by
      obtain rfl : x = 0 := by simpa [funext_iff] using k.injective.le ⟨h, by simp [funext_iff]⟩
      exact zero_mem _, le_top.trans (rk_eq_card.1 (by
        have a := rk_exact .fst Θ
        have b := rk_exact .snd Θ
        simp only [k.functional, k.injective, k.target, rk_bot, rk_top] at a b; linarith)).ge⟩
    rw [turnEmb_apply, turnEmb_apply, turn_eq_relImage, turn_eq_relImage, distAt_relImage m.toPosDiv n (this _) (this _)]
    exact Y.dist_congruent m h

variable {Y} in
theorem Rules.Moves.turned (h : Y.Moves) : (Y.turned n k c o).Moves := by
  obtain ⟨d, p, h⟩ := h
  refine ⟨d, p, fun ε e => ?_⟩
  obtain ⟨B, B', s, w, l, a, b, far⟩ := h ε e
  refine ⟨B, B', s, w, l, a, b, ?_⟩
  simpa only [Rules.turned, Emb.dist_eq]

theorem Rules.exists_dense : ∃ (I : Type) (_ : Countable I) (X : I → L.Sub Unit), ∀ P : Problem, Y.val P ∈ closure (Set.range X) := by
  have : Countable Motives.Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ _).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  obtain ⟨u, d⟩ := TopologicalSpace.exists_dense_seq (G × Leg × Leg)
  let X (α : _ × Cls) (x : G × Leg × Leg) := Y.val (.on α.2 x.1 x.2.1 x.2.2 α.1)
  refine ⟨(Motives.Qbar × Cls) × ℕ, inferInstance, fun i => X i.1 (u i.2), fun P => ?_⟩
  rw [show Y.val P = X (P.α, P.sheet) (P.B, P.s, P.w) from rfl]
  exact map_mem_closure (f := X (P.α, P.sheet)) (Y.continuous _) (d _) fun _ ⟨n, e⟩ => ⟨((P.α, P.sheet), n), congrArg _ e⟩

end RankTwoForms.Planes
