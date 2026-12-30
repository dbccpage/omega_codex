import Gln.GaussianModel.RankTwo.Points.Grid.ColumnBound
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw
import Gln.GaussianModel.RankTwo.Points.Rows.Grids

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Planes Filter Component Topology ValuedField Finset Points.Grid

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Λ Λ' : Levels W} {M n : ℕ} {d Θ : ℝ}
  {A : F.Pt → F.K.Sub Unit} {Y Z : F.K.Mod Unit}

theorem Grid.Model.ae_row (E : Model F Λ Λ' M n) (r) (p : 0 ≤ Θ) (l : Y ≤ ball 0) (o : Lies (Λ.sites ∪ Λ'.sites)ᶜ Y)
    (k : ∀ z, On (Λ.sites ∪ Λ'.sites)ᶜ (A z)) : ∀ᶠ ω in (drawMean F).ae, |E.grid.rowLen A Y Θ r ω -
      M * lenAt univ Θ Y fun c => F.explicit (Λ'.frame M) Unit (n : ℝ)⁻¹ (fun i => (ω.pt n r c i).2) ⊔ A (ω.pt n r c)| ≤ M * (4 * M) / n := by
  filter_upwards [E.ae_plot, ae_good F n] with ω ⟨P, e⟩ g
  choose z hz using fun c i => LocalRingAtPrime.exists_div (F.p i) (LocalRingAtPrime.dir _) (ω.rows n r i) (ω.cols n c i)
  have hz := g.eventually.mono fun i h c => hz c i (h.ne (Sum.inl_ne_inr (a := r) (b := c)))
  simp only [LocalRingAtPrime.toQbar_dir, div_div] at hz
  have h := Pair.abs_row_le P E.level_snd r (z := (z · ·.1)) (hz.mono fun _ h => univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ c => (h c).1) p l o fun c => k (ω.pt n r c)
  have top : (Λ'.frame M).polys Unit 1 = ⊤ := Acts.polys_eq_top _ (by simp)
  simp only [E.zeros_snd, fun c => zeros_congr (Λ := Λ') (n := n) (l := fun _ => M) (hz.mono fun _ h => (h c).2)] at h
  simp only [zeros, Acts.kernel, top, top_inf_eq] at h
  rw [mul_div_assoc]; refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h M.cast_nonneg)
  rw [Component.Grid.rowLen, E.len_eq, ← mul_sub, abs_mul, Nat.abs_cast]
  simp only [Component.Grid.van, Cone.van, inf_singleton, e]; rfl

variable [HasModels F]

variable (F) in
def Far.gaussRows : F.grids.Gauss F.gauss where
  pt _ ω r := F.gaussPt (fun i => rowBasis (ω.1.1 i) (ω.1.2.1 r i)) ω.2
  law := .of_forall fun _ r f _ => .trans (by simp [drawMean, crossing, Draw.rows]; rfl) (drawMean_pt F r r fun z => F.index fun k => f (F.gaussPt (fun i => (z i).1) k))

theorem Far.Bezout.grids [HasLim A] (h : F.Bezout F.typicalPt A d) : F.gaussRows.Bezout A d := fun Θ p η q k hk Y y Z z kill => by
  choose T c e pos h using fun M : ℕ => h Θ p M _ (half_pos q) k hk Y y Z z kill
  refine (Grids.OnRows.on F.grids A).mp <| (Grids.OnRows.lies F.grids Z).mp <| (Grids.OnRows.lies F.grids (Y ⊔ Z)).mp ?_
  refine eventually_grid.2 <| .of_forall fun Λ => (eventually_disjoint (Set.countable_iUnion c)).mono fun Λ' d => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Θ + 1)] with M large
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).eventually_le_const (pos M),
    (tendsto_const_div_atTop_nhds_zero_nat (M * (4 * M) : ℝ)).eventually_le_const (by positivity : 0 < η / 4)] with n fine small E oy oz oa r
  have s := Λ'.scale_width (l := M) (by linarith); have := E.card_pos; have : Nonempty (Fin n) := ⟨r⟩
  have h := h M (Λ'.frame M) (Λ'.sites_frame M ▸ Set.disjoint_iUnion_right.1 d M) Unit (by simpa [s]) (n : ℝ)⁻¹ (by positivity) (by rwa [s, inv_mul_eq_div])
    (.ofLaw (F.lattice.prod (F.slope.sequence.prod F.slope.sequence)) (fun ω i => rowBasis (ω.1 i) (ω.2.1 r i))
      (fun ω (c : Fin n) i => (F.point ω.1 (ω.2.1 r) (ω.2.2 c) i).2) fun c f _ => .trans (by simp [drawMean, Draw.pt, Draw.rows, Draw.cols]; rfl) (drawMean_pt F r c f))
    (by simp [s, ← mul_assoc, E.card_pos.ne'])
  simp only [s, Far.Row.van, Lin.Sub.pow_unit] at h
  have b (c : ℝ) (V V' : Draw F → _) : Bdd fun ω => (c * len Y (Z ⊔ V ω) - Θ * len Y (Z ⊔ V' ω))⁺ :=
    have b (V : Draw F → _) := Grids.OnRows.bdd_len (V := (Z ⊔ V ·)) ⟨k, kill⟩ fun _ => le_sup_left
    (((Bdd.const _).mul (b V)).sub ((Bdd.const _).mul (b V'))).posPart
  refine ((drawMean F).mono_ae ?_ (b ..) ((b M (fun ω => univ.inf fun c => ball Θ ⊔ sub (F.explicit (Λ'.frame M) Unit (n : ℝ)⁻¹
    (fun i => (ω.pt n r c i).2) ⊔ A (ω.pt n r c))) fun ω => sub (A (F.gaussRows.pt E.grid ω r))).add (.const (η / 2)))).trans ?_
  · filter_upwards [E.ae_row r p.le (sup_le y z) oy oa, E.ae_row r p.le z oz oa] with ω u v
    have key {a b : ℝ} (h : a ≤ b + η / 2) : a⁺ ≤ b⁺ + η / 2 := sup_le (by linarith [le_posPart b]) (by positivity)
    simp only [Component.Grid.rowLen, Component.Grid.len, Component.Grid.van, Cone.van, inf_singleton, Grid.lenAt, abs_le] at u v ⊢
    apply key; rw [len_sup_eq _ _ _ (within_inf (sup_le y z)), len_sup_eq _ _ _ (within_inf (sup_le y z))] at u
    linarith [u.2, v.1]
  rw [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; exact (add_le_add_left h _).trans_eq (by ring)

end RankTwoForms.Points
