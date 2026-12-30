import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Q' : Width τ}

variable (Q Q') in
def Width.split (i) : Fin (Q.mul Q' i) ≃ Fin (Q i) × Fin (Q' i) := finProdFinEquiv.symm

theorem Frame.exists_kronecker (F : Frame W Q) (F' : Frame W Q') (d : Disjoint F.sites F'.sites) : ∃ G : Frame W (Q.mul Q'), G.sites = F.sites ∪ F'.sites ∧
    ∀ a b, Entries Adm a → Entries Adm b → (G.act fun i => (a i ⊗ₖ b i).submatrix (Q.split Q' i) (Q.split Q' i)) = F.act a * F'.act b := by
  let R := F.chart.tens F'.chart (Finset.disjoint_coe.1 d)
  let e := Q.split Q'
  let C := R.comap fun i => (e i).toEmbedding
  have k {K : Type} [Zero K] (a : ∀ i, Matrix _ _ K) : C.kernel (fun i => (a i).submatrix (e i) (e i)) = R.kernel a := by
    ext i x y
    by_cases! h : ∃ u v, C.Links u v x y
    · obtain ⟨u, v, h⟩ := h; exact (h.kernel _).trans (Chart.Links.kernel (R := R) h a).symm
    · rw [Chart.kernel_eq_zero fun u v l => (h u v l).elim, Chart.kernel_eq_zero ((e i).surjective.forall₂.2 fun u v l => (h u v l).elim)]
  have one {Q} (F : Frame W Q) : W.rat.act (F.chart.kernel fun _ => 1) = 1 := (F.act_eq (Rat.castHom _) .one).symm.trans (by simpa using F.act_one)
  obtain ⟨G, c⟩ := Frame.exists_of_chart W C <| by
    have := W.rat.act_tens F.chart F'.chart (Finset.disjoint_coe.1 d) .one .one
    rw [← k] at this; simpa only [one, one_kronecker_one, submatrix_one_equiv, mul_one] using this
  refine ⟨G, by simp [Planes.Frame.sites, c, C, R], fun a b p q => ?_⟩
  obtain ⟨_, _, _, f, a', s, r⟩ := p.exists_admissible
  obtain ⟨_, _, _, g, b', t, u⟩ := q.exists_admissible
  obtain ⟨n, ⟨f, rfl⟩, g, rfl⟩ := ((Adm.eventually_layer f).and (Adm.eventually_layer g)).exists
  let φ := algebraMap (Motives.Fields.layer n) Qbar
  rw [F.act_congr p r, F'.act_congr q u, G.act_congr (b := fun i => (((a' i).map f ⊗ₖ (b' i).map g).submatrix (e i) (e i)).map φ)
    ((p.kronecker q fun _ _ => Adm.mul).submatrix ..) ((r.and u).mono fun _ h => by rw [h.1, h.2]; rfl), G.act_eq, c, k]
  · exact (Matrices.act_tens _ _ _ _ (s.map f) (t.map g)).trans (congrArg₂ _ (F.act_eq φ (s.map f)) (F'.act_eq φ (t.map g))).symm
  · exact ((s.map f).kronecker (t.map g)).submatrix ..

@[simps sites] def Levels.move (Λ : Levels W) (g : Equiv.Perm Site) : Levels W :=
  ⟨Λ.width, fun l => (Λ.frame l).move g, g '' Λ.sites, by simp [Λ.sites_frame], Λ.scale_width, fun p p' => (Λ.coarser p p').map (perm g).toHom⟩

end RankTwoForms.Planes
