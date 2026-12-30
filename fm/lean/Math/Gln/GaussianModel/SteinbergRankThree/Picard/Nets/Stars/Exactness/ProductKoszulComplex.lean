import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.SubspaceComplexes
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Distributivity
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Splitting

noncomputable section

namespace SteinbergRankThree.Picard.Stars

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem isMetric_spare (W : V → ℝ) : IsMetric (spare (σ := σ) W) := .pi fun _ => isMetric_metric _

omit [DecidableEq V] in
@[simp] theorem spare_ne_zero (W : V → ℝ) (i : σ) (g z) : spare W i g z ≠ 0 := (prod_pos fun _ _ => metric_pos ..).ne'

omit [DecidableEq V] in
theorem spare_eq {W W' : V → ℝ} (p : 0 ≤ W) (l : W ≤ W') : ∀ᶠ i : σ in σ.𝒰, ∀ g z, spare W' i g z = spare W i g z * spare (W' - W) i g z :=
  (eventually_all.2 fun a => eventually_exponent_eq_add_sub (p a) (l a)).mono fun i e g z => by simp [piWeight, metric, e, pow_add, prod_mul_distrib]

variable [Nonempty V] {R : Roots K V} {A : ℕ → R.At} {h : ℕ} {μ : Line (V → Hs) (V → Γ) (V → G)} {q : Fin h → σ → (V → G) → (V → Hs) → Cl} {v w : ℝ}
  {W : V → ℝ} {ν : σ → (V → G) → (V → Hs) → ℝ≥0} {ρ : ℕ → σ → (V → G) → (V → Hs) → ℝ≥0} {α : V → Profile 𝔾}

theorem acyclic_forest (F : Forest V) (net : IsNet μ w q) (w0 : 0 < w) (v0 : 0 < v) (sparse : ∀ u, Sparse graphSpread (support (α u)))
    (wide : ∀ u, graphCostWidth * F.load (fun u => (α u).peak) u < W u) (le : ∀ a ≤ h, W ≤ (A a).w) (nef : IsNef ν) (wt : ∀ a, IsWeight (ρ a))
    (inv : ∀ a ≤ h, (1 : Cocycle σ _ (V → Γ)).Keeps (ρ a)) (rooted : ∀ a u, α u ≠ 0 → ∀ i g z y, ρ a i g (update z u y) = ρ a i g z)
    (eq : ∀ a ≤ h, ∀ᶠ i in σ.𝒰, ∀ g z, spare (A a).w i g z * ρ a i g z = spare W i g z * ν i g z * μ.ω g z ^ (expo v i + a * expo w i))
    (same : ∀ a < h, (A (a + 1)).cocycle.Same ((A a).cocycle * μ.cocycle w)) (E : Finset V) :
    letI t a c := ((A a).op (A (a + 1)) (q c)).val; letI X a := (A a).source.sub ((A a).framings.ideal (ρ a))
    Acyclic t X ∧ Acyclic t fun a => X a ⊓ E.sup fun u => F.edge (A a).framings u (α u) := by
  have nonneg : 0 ≤ fun u => graphCostWidth * F.load (fun u => (α u).peak) u := fun u =>
    mul_nonneg (by simp) (add_nonneg (α u).peak_nonneg (sum_nonneg fun u _ => (α u).peak_nonneg))
  have hangs (a) (l : a ≤ h) : F.Hangs (A a).framings α (ρ a) := by
    refine ⟨rooted a _, (A a).w - W, ⟨fun u => sub_nonneg.2 (le a l u), inv a l, ?_⟩, fun u => by dsimp; linarith [wide u]⟩
    refine (μ.isNef_term nef v w a).congr ((isMetric_spare _).1.mul (wt a)) fun _ g => ?_
    filter_upwards [eq a l, spare_eq (nonneg.trans fun u => (wide u).le) (le a l)] with i x y z _
    exact mul_left_cancel₀ (spare_ne_zero W i g z) (by simpa only [y, mul_assoc, Line.term] using (x g z).symm)
  suffices k : ∀ B : Finset V, Acyclic (fun a c => ((A a).op (A (a + 1)) (q c)).val)
      ((fun a => (A a).source.sub ((A a).framings.ideal (ρ a))) ⊓ B.inf fun u a => F.edge (A a).framings u (α u)) from
    ⟨by simpa using k ∅, (Acyclic.finsetSup k (fun a l => (hangs a l).inf_sup sparse) E).congr (by simp) fun _ _ _ _ _ => rfl⟩
  intro B
  obtain ⟨τ, needs, lim⟩ := F.exists_tendsto K sparse (ψ := fun u => if u ∈ B then α u else 0) fun u => by dsimp; split <;> simp
  refine .of_tendsto (X := fun n a => (A a).source.sub ((A a).framings.ideal (ρ a * τ n))) (fun n => ?_) fun a l => ?_
  swap
  · refine (lim _ _ (hangs a l)).mono_right (congrArg 𝓝 ?_).ge
    refine le_antisymm (le_inf inf_le_left (le_iInf fun u => ?_)) (inf_le_inf_left _ ?_)
    · split_ifs with m
      · exact inf_le_of_right_le (inf_le (f := fun u a => F.edge (A a).framings u (α u)) m a)
      · rw [F.edge_zero]; exact inf_le_of_left_le ((A a).source.sub_le _)
    · rw [Finset.inf_apply]; exact Finset.le_inf fun u m => iInf_le_of_le u (by simp [m])
  let j (a : ℕ) := (A 0).cocycle * μ.cocycle w ^ a
  let β := μ.term (fun i g z => spare W i g z * ν i g z * τ n i g z) v w
  have wd : IsWide (Polarisation.pi fun _ : V => polarisation).ω fun i g z => spare W i g z * ν i g z * τ n i g z := by
    simpa only [mul_right_comm _ (τ n _ _ _)] using ((needs n).isWide wide).mul_right nef
  have e (a) (l : a ≤ h) : ∀ᶠ i in σ.𝒰, ∀ g z, spare (A a).w i g z * (ρ a i g z * τ n i g z) = β a i g z :=
    (eq a l).mono fun i e g z => by rw [← mul_assoc, e, mul_right_comm]; rfl
  have T (a) (l : a ≤ h) : (A a).framings.ideal (ρ a * τ n) = R.pi.T (j a) (β a) := R.pi.T_eq_of_same (by
    induction a with
    | zero => simp only [j, pow_zero, mul_one]; rfl
    | succ a ih => simpa only [j, pow_succ, ← mul_assoc] using! (same a l).trans ((ih (by omega)).mul (.refl _))) (e a l)
  have step (a) : (j (a + 1)).Same (j a * μ.cocycle w) := by simp only [j, pow_succ, mul_assoc]; rfl
  have succ (a) : β (a + 1) = β a * μ.weight w := by ext : 3; simp only [β, Line.term, Pi.mul_apply, Line.weight]; ring
  have keeps (a) : (j a).Keeps (β a) := by
    induction a with
    | zero => exact (((Cocycle.Keeps.pi fun _ => keeps_metric _).mul ((inv 0 h.zero_le).mul_right (needs n).keeps)).congr
        ((e 0 h.zero_le).mono fun _ => funext₂))
    | succ a ih => exact succ a ▸ (ih.mul (μ.keeps_weight w)).same (step a).symm
  refine acyclic_sub (L := R.pi) (fun a => (A a).source) (q := fun c => R.pi.times (q c))
    (fun c d => (net.power c).toIsTimes.commute_times (net.power d).toIsTimes) (fun _ => inf_le_left) (fun a l c s m => ?_) fun f m z => ?_
  · rw [T _ l.le] at m; rw [T _ l, succ]
    exact (net.power c).toIsSect.times_mem_T_of_le (fun γ => .of_forall fun i => by ext; simp [j, pow_succ, mul_assoc]) (μ.isWide_term wd v w a).1
      (fun R g => ((net.power c).le R g).mono fun i l z m => (mul_comm ..).trans_le (mul_le_mul_right (by simpa using! l z m) _)) m
  · simp only [T _ (card_le _)] at m ⊢
    exact net.koszul_of_eq w0 v0 _ wd step z (fun _ => .of_forall fun _ _ _ => rfl) keeps m

end SteinbergRankThree.Picard.Stars
