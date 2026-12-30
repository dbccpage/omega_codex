import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Specialisation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.ExplicitKernels

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter ValuedField

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

structure Shape.In (D : Shape W) (O : SubField L) : Prop where
  step (a) : O (D.step a)
  P (v) : O (D.P.polys Unit v)
  C (v) : O (D.C.polys Unit v)

theorem continuous_polys {M : Width τ} [M.Linear] (A : Frame W M) : Continuous (A.polys Unit) := by
  have r (v) : rk (A.polys Unit v) = min (max v 0) 1 := by
    simpa [Acts.polys, Acts.cut_eq, Gauss.len_max] using A.rk_polys_eq_min (κ := Unit) (le_max_right v 0)
  refine (LipschitzWith.mk_one fun s t => ?_).continuous
  wlog l : s ≤ t
  · simpa only [dist_comm] using this A r t s (le_of_not_ge l)
  rw [dist_of_le (A.polys_mono l), r, r, Real.dist_eq]; grind

theorem Shape.exists_part (D : Shape W) : ∃ O, IsPart O ∧ ∀ O' ≥ O, D.In O' := by
  have : D.Mc.Linear := ⟨D.M.short_of_ratio D.ratio_c⟩
  have k {M : Width τ} [M.Linear] (A : Frame W M) : ∃ O : SubField L, IsPart O ∧ ∀ v, O (A.polys Unit v) :=
    ⟨.gen fun v : ℚ => A.polys Unit v, .gen fun _ => ⟨_, A.finite, A.on_polys⟩, fun v =>
      let O := SubField.gen fun v : ℚ => A.polys Unit v
      Rat.denseRange_cast.induction_on (p := fun v => O (A.polys Unit v)) v ((O.closed Unit).preimage (continuous_polys A)) (SubField.gen_self fun v : ℚ => A.polys Unit v)⟩
  obtain ⟨⟨O, o, p⟩, O', o', c⟩ := And.intro (k D.P) (k D.C)
  exact ⟨_, (IsPart.gen (A := D.step) fun _ => ⟨_, D.P.finite, D.P.on_kernel⟩).sup (o.sup o'), fun _ l =>
    ⟨fun a => l (SubField.sup_left (SubField.gen_self _ a)), fun v => l (SubField.sup_right (SubField.sup_left (p v))),
      fun v => l (SubField.sup_right (SubField.sup_right (c v)))⟩⟩

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {Φ : HugePrime Q W} {x : Scene Φ} {P : x.F.Polys} {c : x.F.I → ℤ}
  {A : Frame W (.N τ)} {Λ : Gauss.Letter A} {R : Set Site} {D : Shape W} {k : ℕ} {K : Lin} [Tensor K] [ValuedField K]

def Smoothed.graph (s : Smoothed x P c Λ R D k) (a : Fld) (b : Bool) := (cond b (s.U a) (s.U a)⁻¹).1.graph

theorem Smoothed.exists_lift (s : Smoothed x P c Λ R D k) {p : RayPrime} (l : 5 ≤ Real.log (p : ℕ)) {a : Fld} (n : p.abv a ≤ 1) (b) :
    finitary (s.graph a b) ∧ ∃ V, x.Lift P c Λ R p V ∧ ValuedField.red V.graph = s.graph a b :=
  have ⟨V, v, e⟩ := s.lifts n l (cond b (s.U a) (s.U a)⁻¹) (by cases b <;> simp)
  ⟨v.finitary.imp fun _ h => ⟨h.1, by rw [graph, ← e]; exact ValuedField.red.on h.2⟩, V, v, e⟩

theorem Smoothed.derivatives (s : Smoothed x P c Λ R D k) {B O} (emb : PartialFieldEmb (ground P B c) K) (w : Galois.Point L K) (le : ground P B 1 ≤ x.σ.emb.range.fibres)
    (d : D.In O) (old : ∀ ⦃X : L.Sub Unit⦄, O X → ground P B c (fibre x.F fun _ => X) ∧ emb (fibre x.F fun _ => X) = w X)
    {p : RayPrime} (l : 5 ≤ Real.log (p : ℕ)) {G : {a : Fld // p.abv a ≤ 1} × Bool → _} (h : Specialises emb (fun j => s.graph j.1 j.2) G)
    (i : ∀ j, poleLen (G j) = 0) : Nonempty (Derivatives emb w p D k) := by
  have (a : Fld) : ∃ U : (K.Map Unit Unit)ˣ, (∀ n, U.1.graph = G (⟨a, n⟩, true)) ∧ finitary U.1.graph ∧ On D.sourcesᶜ U.1.graph ∧ U.1.act (ball 0) = ball 0 ∧
      ∀ ⦃X⦄, O X → (s.U a).1.image (fibre x.F fun _ => X) = fibre x.F (fun _ => X) → U.1.image (w X) = w X := by
    obtain n | n := em' (p.abv a ≤ 1)
    · exact ⟨1, fun m => (n m).elim, (finitary.subring Unit).one_mem, ((On _).subring Unit).one_mem, by simp, by simp⟩
    obtain ⟨U, e, b⟩ := exists_unit h i (s.U a) (a := (⟨a, n⟩, true)) (b := (⟨a, n⟩, false)) rfl rfl
    refine ⟨U, fun _ => e, (s.exists_lift l n true).1.imp fun _ o => ⟨o.1, e ▸ h.on o.2⟩, e ▸ h.on (s.off a), b, fun X o k => ?_⟩
    rw [← (old o).2]
    exact image_specialises (e ▸ h.comp fun _ => (⟨a, n⟩, true)) (old o).1 k
  choose U e f o b m using this
  refine ⟨U, f, o, b, fun a => m a (d.step a) (s.image_step a), fun a _ z => m a (d.C _) (s.image_polys a z), fun t J J' v _ j z u u' =>
    le_trans ?_ (s.bound t (fun a m => have ⟨_, o, g, _, e⟩ := j a m; ⟨o, le g, e⟩) z u u')⟩
  have k := h.comp fun a : t => (⟨a, (j a a.2).1⟩, true)
  simp only [← e] at k
  have := excess_specialisation_le k (old (d.P v)).1 fun a => Class.sup _ (old (d.step a)).1 (j a a.2).2.2.2.1
  have r (a : t) := (emb.map_sup (old (d.step a)).1 (j a a.2).2.2.2.1).trans (congrArg (· ⊔ _) (old (d.step a)).2)
  rw [← Finset.inf_attach t, ← Finset.inf_attach t]
  simpa only [r, (old (d.P v)).2, Finset.univ_eq_attach, Bool.cond_true] using this

end RankTwoForms.Integers.Series
