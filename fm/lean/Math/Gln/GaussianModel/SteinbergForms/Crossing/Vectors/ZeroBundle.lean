import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.ConjugateBasis
import Gln.GaussianModel.RankTwo.Points.Levels.Rescaling

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Cyc

section
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {S : Variety Ω G P} {F : S.Ground} [Tensor K] [Complete K]
  {j : PartialFieldEmb F.const K} {v w : ℝ} {y z : Cyc K F}

theorem Sheaf.IsBundle.zero {Y : Sheaf Ω G P ι} (b : Y.IsBundle F v) : Sheaf.IsBundle { Y with rel := ⊤ } F v := by
  refine ⟨b.within, b.fits, F.const.top, fun ε p cells => ?_, b.spare⟩
  have u : 0 < Y.unit := Finset.prod_pos fun _ _ => Frame.unit_pos _
  obtain ⟨s⟩ := b.split (ε * min 1 Y.unit) (by positivity) cells
  have c : 0 < rk s.C' * s.M'.unit := mul_pos s.pos (Finset.prod_pos fun _ _ => Frame.unit_pos _)
  refine ⟨s.M, s.M', s.C, s.C', s.φ, s.φ, s.sites, ⟨s.apart.1, Class.top _⟩, s.lies, s.within, s.fits, ⟨s.const.1, s.const.2.1, s.const.2.2.1, s.const.2.2.1⟩, s.pos, s.rk_le,
    s.onto, ?_, by simp; positivity, fun i x ψ m a b => (s.local_φ i x ψ m a b).trans (by grw [min_le_left, mul_one]), fun i x ψ m a b =>
      le_trans (excess_mono₃ (s.φ.image_mono (inf_le_inf_right _ inf_le_left)) le_rfl) ((s.local_φ i x ψ m a b).trans (by grw [min_le_right, mul_assoc]))⟩
  have a := (s.φ.image_mono (inf_le_left (b := Y.space))).trans s.onto.le
  have o : On s.sitesᶜ Y.space := Finset.inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i _ => On.mono (Y.frame i).on_space (s.apart.1 i)
  have b := (s.φ.image_mono (inf_le_right (a := s.C ⊓ s.M.space))).trans (RankTwoForms.Points.Levels.image_le_of_on s.lies.2.2.2 o)
  exact le_inf (a.trans inf_le_left) (le_sup_of_le_left (le_inf (le_inf b (a.trans inf_le_right)) le_top))

theorem Cyc.IsBundle.zero (b : y.IsBundle j v) : Cyc.IsBundle j { y with rel := ⊤ } v := b.imp fun R b => by simpa [Variety.Ground.Over.sheaf] using b.zero

theorem Cyc.IsBundle.pair_zero [IsRich Ω] [IsRich K] [S.Smooth] (b : y.IsBundle j v) (c : z.IsBundle j w) (e) : pair j e { y with rel := ⊤ } z = 0 := by
  replace b := b.zero.mono (le_max_left v w)
  obtain ⟨U, u, p⟩ := b.exists_valid
  obtain ⟨s, V, k, d, q⟩ := c.exists_apart u
  replace c := (c.mono (le_max_right v w)).move s
  have (g : G) : poly b.choose { y with rel := ⊤ } (z.move s) g = 0 := poly_ext F _ (u.union k) fun M m => by
    rw [← b.number_eq c _ p q d m, number, Term.pairing, excess_eq_zero₂.2 (le_sup_of_le_left (inf_le_inf_right _ (le_sup_of_le_left (by simp [term, Term.top]))))]; simp
  rw [← pair_move s, b.pair_eq_integral c b.choose]; simp [this]
end

theorem Crossing.coords_zero [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E}
    {𝓜 : Model 𝔰} [𝓜.S.Smooth] {e : 𝔾c → ℝ} {B : Descent.Basis 𝓜 e} {y v} (b : Cyc.IsBundle B.base y v) : coords B { y with rel := ⊤ } = 0 := by
  simp only [coords, b.pair_zero (B.isBundle _)]; exact Matrix.zero_vecMul _

end SteinbergForms
