import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.StarDimension
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function Upper Lin.Sub

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem Upper.along_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {L : Label K (ι → Hs) (ι → Γ) (ι → G)} {s w o ψ} (h : s ∈ starKer L w o ψ)
    {F : List ι} (n : F.Nodup) (f : ∀ b, b ∈ F ↔ b ≠ o) {δ : ι → Dˣ} {t : ι → ℝ} {Z : Set (ι → G)} (m : MeasurableSet Z)
    (l : ∀ g ∈ Z, ∀ b ∈ F, t b ≤ ψ b (shift (g o) (g b) (δ b))) :
    L.only Z ((F.map fun b => L.app fun i => taylorAlong (expo (t b) i) b fun z => unitMat (δ b) • z o).prod s) = 0 := by
  by_cases! p : ∃ b ∈ F, t b ≤ 0
  · obtain ⟨b, i, p⟩ := p
    rw [List.prod_eq_zero (List.mem_map.2 ⟨b, i, (congrArg L.app (by ext; simp [taylorAlong, exponent_eq_zero_of_nonpos p])).trans Jets.app_zero⟩)]; simp
  let ε := update δ o 1
  have a := isOper_along (isCount_ord (σ := σ) o t) o (unitMat ∘ ε)
  have e (F : List ι) (f : ∀ b ∈ F, b ≠ o) : (F.map fun b => L.app fun i => taylorAlong (expo (t b) i) b fun z => unitMat (δ b) • z o).prod =
      L.app fun i => along (ord o t i) o (unitMat ∘ ε) F := by
    induction F with
    | nil => exact Jets.app_id.symm
    | cons b F k =>
      rw [List.map_cons, List.prod_cons, k fun c i => f c (.tail _ i), ← Jets.app_comp (by ordinary) (a F)]
      congr 1; ext i g : 2; simp [along, ord, ε, f b (.head _)]
  have z : L.app (jets w o ε t) (L.only Z s) = 0 := by
    simp only [starKer, Submodule.mem_iInf] at h
    exact (Cuts.only_app _ (isOper_jets ..) s).symm.trans (h ε t Z ⟨m, fun g z b n => ⟨p b ((f b).2 n), by
      simpa [thick, onChart, ε, n, shift] using l g z b ((f b).2 n)⟩⟩)
  have := (L.app_congr ((a F).comp (isOper_rest w o ε t)) .zero (.of_forall fun i g h => by
    obtain ⟨p, q⟩ := flat_rest h w o ε t i
    simp only [along_eq (m := unitMat ∘ ε) n f (ord_root o t i) (by simp [ε]) q, p.box])).trans Jets.app_zero
  rw [Jets.app_comp (a F) (isOper_rest ..)] at this
  rw [e F fun b => (f b).1, Cuts.only_app _ (a F)]
  simpa [app_rest, z] using LinearMap.congr_fun this (L.only Z s)

theorem Label.Source.rk_canonical_le {L : Label K Hs Γ G} {w : ℝ} (T : L.Source (canonical w)) (p : 0 < w) :
    rk T.space ≤ L.cellUnit * (rate * w) ^ 2 := by
  have d : Pairwise fun _ _ : Unit => Disjoint T.sites T.sites := Subsingleton.pairwise
  have h := dim_star_le (Label.pi _ (apart (fun _ : Unit => T) d)) (o := ()) (p := 0) (.pi fun _ => keeps_metric w) (fun _ => p) (fun _ => .zero) (by simp)
  rw [dim_map_eq fun s m z => (mem_sections.1 m).1.symm.trans
    (along_eq_zero (δ := 1) (t := 0) ((Submodule.Quotient.mk_eq_zero _).1 z) .nil (by simp) .univ (by simp))] at h
  have e := (pi (fun _ : Unit => T) d).rk_space
  rw [space_pi, iInf_const] at e
  exact e ▸ ENNReal.toReal_le_of_le_ofReal (by have := L.cellUnit_pos; positivity) (by simpa [Cuts.cellUnit, mul_div_assoc] using h)

end SteinbergRankThree.Lam
