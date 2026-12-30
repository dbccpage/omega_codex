import Gln.GaussianModel.Ramanujan.Labels.Mixtures.Main

noncomputable section

namespace SteinbergForms.Labels

open GaussianFoundations Maass RamanujanBound.Labels MeasureTheory Finset Real
open scoped Pointwise

variable {L : Lin} [Tensor L] [Complete L] {κ J H : Type} [Fintype κ] [Fintype J] [MeasurableSpace H] {f : L.Sub Unit → ℝ} {τ : ℝ} {n : ℕ}

def step (τ : ℝ) (f : L.Sub Unit → ℝ) (k : ℕ) : L.Sub Unit := mixture f (τ * (k + 1 : ℕ))

theorem sum_step_le (h : IsMass f) (pos : 0 < τ) : τ * ∑ k ∈ range n, rk (step τ f k) ≤ f ⊤ := by
  grw [← h.peak_le (t := τ * (0 : ℕ)) (by positivity), ← sub_le_self (peak ..) (h.peak_nonneg (τ * n)), ← sum_range_sub' fun k => peak f (τ * k), mul_sum]
  refine sum_le_sum fun k _ => ?_
  grw [← h.le_peak (τ * k) (step τ f k)]; rw [peak, ← step]; push_cast; linarith

theorem le_sum_step (h : IsMass f) (last : ∀ X, f X ≤ τ * (n + 1 : ℕ) * rk X) : f ⊤ - τ ≤ τ * ∑ k ∈ range n, rk (step τ f k) := by
  refine le_trans ?_ ((sum_range_sub' (fun k => peak f (τ * (k + 1 : ℕ))) n).ge.trans ?_)
  · grw [← h.le_peak (τ * (0 + 1 : ℕ)) ⊤]; simpa [peak] using last _
  rw [mul_sum]; refine sum_le_sum fun k _ => ?_
  grw [← h.le_peak (τ * (k + 1 + 1 : ℕ)) (step τ f k)]; rw [peak, ← step]; push_cast; linarith

theorem sum_overlap_le [DecidableEq κ] {f : κ → L.Sub Unit → ℝ} (h : ∀ A, IsMass (f A)) (pos : 0 < τ) (s : Finset κ) :
    τ * ∑ k ∈ range n, rk (step τ (∑ A ∈ s, f A ·) k ⊓ step τ (∑ A ∈ sᶜ, f A ·) k) ≤ gibbs (∑ A, f A ·) - ∑ A, gibbs (f A) := by
  let r (t) := rk (mixture (∑ A ∈ s, f A ·) t ⊓ mixture (∑ A ∈ sᶜ, f A ·) t)
  have anti : Antitone r := fun _ _ l => rk_mono (inf_le_inf ((IsMass.sum s h).antitone l) ((IsMass.sum _ h).antitone l))
  have a : τ * ∑ k ∈ range n, r (τ * (k + 1 : ℕ)) ≤ ∫ t in Set.Ioi 0, (Set.Ioc 0 (τ * n)).indicator r t := by
    have := ((anti.comp_monotone (monotone_mul_left_of_nonneg pos.le)).antitoneOn _).sum_le_integral (x₀ := 0) (a := n)
    simp only [zero_add, Function.comp_apply] at this
    grw [this]; rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero, intervalIntegral.integral_of_le (by positivity),
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self]
  have i := integrates_comp_exp ((anti.intervalIntegrable (μ := volume) (a := 0) (b := τ * n)).1.integrable_indicator measurableSet_Ioc).integrableOn
  have j := integrates_gain h univ
  rw [← j.eq]; refine a.trans (i.eq.ge.trans (integral_mono i.integrable j.integrable fun x => ?_))
  have b (s) := (mul_nonneg (exp_pos x).le (sub_nonneg.2 (rk_sup_le_sum ..))).trans (overlap_le h s (exp x))
  dsimp only; grw [Set.indicator_le_self' (f := r) (fun _ _ => rk_nonneg _) _, (sum_add_sum_compl s _).ge.trans (add_le_add (sub_nonneg.1 (b s)) (sub_nonneg.1 (b sᶜ)))]
  have m := IsMass.sum univ h
  simp only [r, peak.eq_1 (∑ A ∈ s, f A ·), peak.eq_1 (∑ A ∈ sᶜ, f A ·)]
  generalize mixture (∑ A ∈ s, f A ·) (exp x) = X, mixture (∑ A ∈ sᶜ, f A ·) (exp x) = Y
  grw [← m.le_peak _ (X ⊔ Y)]; rw [← sum_add_sum_compl s]
  have e : rk (X ⊔ Y) = rk X + rk Y - rk (X ⊓ Y) := by have := excess_eq_rank_sub_rank_inf₂ X Y; rw [exc] at this; linarith
  rw [e]; linarith [(IsMass.sum s h).mono (le_sup_left (a := X) (b := Y)), (IsMass.sum sᶜ h).mono (le_sup_right (a := X) (b := Y))]

variable (μ ν : Measure H) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ψ φ : SimpleFunc H (J → L.Sub Unit))

theorem step_mono (l : μ ≤ ν) (le : ∀ ω r, ψ ω r ≤ φ ω r) (k) : step τ (massOf μ ψ) k ≤ step τ (massOf ν φ) k := by
  refine le_trans (by simp [step]) ((isMass_massOf μ ψ).image_le (isMass_massOf ν φ) (a := 1) (fun _ _ e => e) (fun X Y h => ?_) (τ * (k + 1 : ℕ)))
  have i (μ) [IsFiniteMeasure μ] (ψ : SimpleFunc H (J → L.Sub Unit)) := integrable_step μ ψ fun A => ∑ r, (rk (A r ⊓ Y) - rk (A r ⊓ X))
  simp only [massOf_sub, show ∀ X, (1 : L.Map Unit Unit).image X = X by simp]
  exact (integral_mono (i μ ψ) (i μ φ) fun ω => sum_le_sum fun r _ => piece_le h (inf_le_of_left_le (le_sup_of_le_left (le ω r)))).trans
    (integral_mono_measure l (.of_forall fun ω => sum_nonneg fun r _ => sub_nonneg.2 (by gcongr)) (i ν φ))

theorem le_sum_massOf (one : μ.real .univ ≤ 1) (last : Fintype.card J ≤ τ * (n + 1 : ℕ)) :
    massOf μ ψ ⊤ - τ ≤ τ * ∑ k ∈ range n, rk (step τ (massOf μ ψ) k) := by
  refine le_sum_step (isMass_massOf μ ψ) fun X => (integral_mono (integrable_step μ ψ fun A => ∑ r, rk (A r ⊓ X)) (integrable_const _)
    fun _ => sum_le_sum fun _ _ => rk_mono inf_le_right).trans ?_
  have := rk_nonneg X
  grw [integral_const, smul_eq_mul, one, ← last]; simp

theorem sum_excess_step_le₆ (pos : 0 < τ) (one : μ.real .univ ≤ 1) (last : Fintype.card J ≤ τ * (n + 1 : ℕ)) :
    τ * ∑ k ∈ range n, exc (step τ (massOf μ ψ) k) (step τ (massOf μ φ) k) ≤ ∫ ω, ∑ r, exc (ψ ω r) (φ ω r) ∂μ + τ := by
  have a (k) := (excess_mono₃ le_rfl (step_mono (τ := τ) μ μ (ψ ⊓ φ) φ le_rfl (fun _ _ => inf_le_right) k)).trans_eq
    (excess_of_ge₂ (step_mono μ μ (ψ ⊓ φ) ψ le_rfl (fun _ _ => inf_le_left) k))
  have e : ∫ ω, ∑ r, exc (ψ ω r) (φ ω r) ∂μ = massOf μ ψ ⊤ - massOf μ (ψ ⊓ φ) ⊤ := by
    rw [massOf, massOf, ← integral_sub (integrable_step μ ψ fun A => ∑ r, rk (A r ⊓ ⊤)) (integrable_step μ (ψ ⊓ φ) fun A => ∑ r, rk (A r ⊓ ⊤))]
    simp [excess_eq_rank_sub_rank_inf₂]
  grw [sum_le_sum fun k _ => a k]; rw [sum_sub_distrib, e]
  linarith [sum_step_le (n := n) (isMass_massOf μ ψ) pos, le_sum_massOf μ (ψ ⊓ φ) one last]

theorem massOf_preimage (P : SimpleFunc H κ) (s : Finset κ) : massOf (μ.restrict (P ⁻¹' s)) ψ = (∑ A ∈ s, massOf (μ.restrict (P ⁻¹' {A})) ψ ·) := by
  ext X; rw [← set_biUnion_preimage_singleton]
  exact integral_biUnion_finset s (fun A _ => P.measurableSet_fiber A) (fun _ _ _ _ ne => (Set.disjoint_singleton.2 ne).preimage _)
    fun _ _ => integrable_step _ ψ fun A => ∑ r, rk (A r ⊓ X)

variable {Γ G ι : Type} [Group Γ] [MulAction Γ H] [Group G] [Finite ι] (a : Γ → H → G)

structure Piece (γ : Γ) (g : G) (Z : Set H) : Prop where
  measurable : MeasurableSet Z
  keeps : MeasurePreserving (γ • ·) (μ.restrict Z) (μ.restrict (γ • Z))
  cocycle : ∀ ω ∈ Z, a γ ω = g

structure Spaces (S : Finset G) (D : Set (Set H)) (ε m : ℝ) (V : Set H → L.Sub ι) (u : G → L.Map ι ι) : Prop where
  pos : 0 < m
  mono : Monotone V
  le (Z) : rk (V Z) ≤ μ.real Z * m
  ge (Z) : (μ.real Z - ε) * m ≤ rk (V Z)
  apart : ∀ Z ∈ D, rk (V Z ⊓ V Zᶜ) ≤ ε * m
  one : u 1 = 1
  mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S → u (g * h) = u g * u h
  move {γ g Z} : g ∈ S → Piece μ a γ g Z → exc ((u g).image (V Z)) (V (γ • Z)) ≤ ε * m

theorem diag_inf {ι : Type} [Finite ι] (A B : ι → L.Sub Unit) : RamanujanBound.diag A ⊓ RamanujanBound.diag B = RamanujanBound.diag fun p => A p ⊓ B p := by ext; simp [forall_and]

theorem excess_diag {ι : Type} [Fintype ι] (A B : ι → L.Sub Unit) (f : ι → ι) :
    exc ((Lin.Map.ofMat (.pull f)).image (RamanujanBound.diag A)) (RamanujanBound.diag B) ≤ ∑ p, exc (A (f p)) (B p) := by
  have : (Lin.Map.ofMat (.pull f)).image (RamanujanBound.diag A) ≤ RamanujanBound.diag fun p => A (f p) :=
    Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 (RamanujanBound.mem_diag.2 fun p => by simpa using RamanujanBound.mem_diag.1 m (f p))
  exact (excess_mono₃ this le_rfl).trans (by simp only [excess_eq_rank_sub_rank_inf₂, sum_sub_distrib, diag_inf, RamanujanBound.rk_diag, le_refl])

section

variable {μ : Measure H} [IsProbabilityMeasure μ] {a : Γ → H → G} {Ω₀ Z : Set H} {ε M : ℝ} (m0 : MeasurableSet Ω₀) (small : μ.real Ω₀ᶜ ≤ ε) (M0 : 0 < M)

include m0 small M0

theorem integral_rare (Z) : ∫ ω in Z, Ω₀ᶜ.indicator (fun _ => M) ω ∂μ ≤ ε * M :=
  (setIntegral_le_integral ((integrable_const M).indicator m0.compl) (.of_forall (Set.indicator_nonneg fun _ _ => M0.le))).trans
    (by rw [integral_indicator_const _ m0.compl, smul_eq_mul]; gcongr)

theorem le_massOf (large : ∀ ω ∈ Ω₀, (1 - ε) * M ≤ ∑ r, rk (ψ ω r ⊓ ⊤)) (Z) : (μ.real Z - 2 * ε) * M ≤ massOf (μ.restrict Z) ψ ⊤ := by
  have i := (integrable_const (μ := μ.restrict Z) M).indicator m0.compl
  have τ0 := mul_nonneg (measureReal_nonneg.trans small) M0.le
  refine le_trans ?_ (integral_mono ((integrable_const ((1 - ε) * M)).sub i) (integrable_step _ ψ fun A => ∑ r, rk (A r ⊓ ⊤)) fun ω => ?_)
  · rw [integral_sub' (integrable_const _) i, setIntegral_const, smul_eq_mul]
    nlinarith [integral_rare m0 small M0 Z, measureReal_le_one (μ := μ) (s := Z)]
  by_cases i : ω ∈ Ω₀
  exacts [le_trans (by simp [i]) (large ω i), le_trans (by simp [i]; linarith) (sum_nonneg fun _ _ => rk_nonneg _)]

theorem Piece.integral_le [MeasurableConstSMul Γ H] {γ g} (p : Piece μ a γ g Z) {F : H → ℝ} (pos : 0 ≤ F) (le : ∀ ω, F ω ≤ M)
    (h : ∀ ω ∈ Z, ω ∈ Ω₀ → γ • ω ∈ Ω₀ → F ω ≤ 2 * ε * M) : ∫ ω in Z, F ω ∂μ ≤ 4 * (ε * M) := by
  let b := Ω₀ᶜ.indicator fun _ => M
  have i (Z) : Integrable b (μ.restrict Z) := (integrable_const M).indicator m0.compl
  have b0 (ω) : 0 ≤ b ω := Set.indicator_nonneg (fun _ _ => M0.le) _
  have j : Integrable (fun ω => b (γ • ω)) (μ.restrict Z) := p.keeps.integrable_comp_of_integrable (i _)
  have τ0 := mul_nonneg (measureReal_nonneg.trans small) M0.le
  refine (integral_mono_of_nonneg (.of_forall pos) ((integrable_const (2 * ε * M)).add ((i Z).add j)) (ae_restrict_of_forall_mem p.measurable fun ω z => ?_)).trans ?_
  · have := b0 ω; have := b0 (γ • ω); simp only [Pi.add_apply]
    by_cases i : ω ∈ Ω₀ ∧ γ • ω ∈ Ω₀
    · linarith [h ω z i.1 i.2]
    obtain i | i := not_and_or.1 i <;> linarith [le ω, show b _ = M from Set.indicator_of_mem i _]
  rw [integral_add' (integrable_const _) ((i _).add j), integral_add' (i _) j, p.keeps.integral_comp (measurableEmbedding_const_smul γ), setIntegral_const, smul_eq_mul]
  nlinarith [integral_rare m0 small M0 Z, integral_rare m0 small M0 (γ • Z), measureReal_le_one (μ := μ) (s := Z)]

end

theorem exists_spaces {μ : Measure H} {a : Γ → H → G} [IsRich L] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ H] (h : HasLogarithmicTests L a μ) {S : Finset G} (one : 1 ∈ S)
    (P : SimpleFunc H κ) {ε : ℝ} (pos : 0 < ε) : ∃ (ι : Type) (_ : Finite ι) (m : ℝ) (V : Set H → L.Sub ι) (u : _),
      Spaces μ a S (.range fun s : Finset κ => P ⁻¹' s) (5 * ε) m V u := by
  classical
  obtain ⟨Ω₀, Y, _, _, act, α, M, M0, m0, small, mul, le, large, move, gain⟩ := h.exists_wholeSheaves S P pos
  obtain ⟨N, bound⟩ := (α.range.eventually_all.2 fun α _ => Filter.eventually_all.2 fun y => Filter.eventually_ge_atTop (α y).N).exists
  rw [SimpleFunc.forall_mem_range] at bound
  let ψ (y) := α.map fun α (r : Fin N) => (α y).step r
  have mass (ω y X) : (α ω y).mass X = ∑ r, rk (ψ y ω r ⊓ X) := by rw [(α ω y).mass_eq (bound ω y), sum_range]; rfl
  simp only [mass] at le large gain
  have τ0 := mul_pos pos M0
  obtain ⟨n, last⟩ : ∃ n : ℕ, Fintype.card (Fin N) ≤ ε * M * (n + 1 : ℕ) :=
    (exists_nat_ge (N / (ε * M))).imp fun n l => by rw [← div_le_iff₀' τ0, Fintype.card_fin]; push_cast; linarith
  have total (Z) : (μ.restrict Z).real .univ ≤ 1 := by simp
  have sum {F : Y → ℕ → ℝ} : ε * M * ∑ p : Y × Fin n, F p.1 p.2 = ∑ y, ε * M * ∑ k ∈ range n, F y k := by simp only [Fintype.sum_prod_type, sum_range, mul_sum]
  have upper {F : Y → ℕ → ℝ} {c} (h : ∑ y, ε * M * ∑ k ∈ range n, F y k ≤ ∑ _ : Y, c * M) : ∑ p : Y × Fin n, F p.1 p.2 ≤ c * (Fintype.card Y / ε) :=
    le_of_mul_le_mul_left (sum.trans_le (h.trans_eq (by simp; field_simp))) τ0
  let σ (Z y) := step (ε * M) (massOf (μ.restrict Z) (ψ y))
  refine ⟨Y × Fin n, inferInstance, Fintype.card Y / ε, fun Z => RamanujanBound.diag fun p => σ Z p.1 p.2, fun g => .ofMat (.pull fun p => ((act g)⁻¹ p.1, p.2)),
    by positivity, fun Z Z' l v m => RamanujanBound.mem_diag.2 fun p => step_mono _ _ _ _ (Measure.restrict_mono_set μ l) (fun _ _ => le_rfl) _ (RamanujanBound.mem_diag.1 m p),
    fun Z => ?_, fun Z => ?_, ?_, ?_, fun g p h q r => by ext; simp [mul g p h q r], fun {γ g Z} m p => ?_⟩
  · rw [RamanujanBound.rk_diag]
    refine upper (F := fun y k => rk (σ Z y k)) (sum_le_sum fun y _ => (sum_step_le (isMass_massOf ..) τ0).trans ?_)
    exact (integral_mono (integrable_step _ (ψ y) fun A => ∑ r, rk (A r ⊓ ⊤)) (integrable_const M) (le · y)).trans (by simp)
  · refine le_of_mul_le_mul_left ?_ τ0
    rw [RamanujanBound.rk_diag, sum (F := fun y k => rk (σ Z y k))]
    refine le_trans (le_of_eq (by simp; field_simp)) (sum_le_sum (f := fun _ => (μ.real Z - 5 * ε) * M) fun y _ => le_trans ?_ (le_sum_massOf _ _ (total Z) last))
    linarith [le_massOf (ψ y) m0 small M0 (large · · y) Z]
  · rintro _ ⟨s, rfl⟩
    rw [diag_inf, RamanujanBound.rk_diag]
    refine upper (F := fun y k => rk (σ _ y k ⊓ σ _ y k)) (le_trans (sum_le_sum fun y _ => ?_) (gain.trans (by simp; nlinarith [(Fintype.card Y).cast_nonneg (α := ℝ)])))
    simp only [σ, ← Set.preimage_compl, ← coe_compl, massOf_preimage]
    exact (sum_overlap_le (fun A => isMass_massOf ..) τ0 s).trans_eq (by simp only [sum_massOf]; rfl)
  · ext; simp [show act 1 = 1 by simpa using mul 1 one 1 one (by simpa)]
  refine (excess_diag ..).trans (upper (F := fun y k => exc (σ Z ((act g)⁻¹ y) k) (σ (γ • Z) y k)) (sum_le_sum ((act g).surjective.forall.2 fun y _ => ?_)))
  have e : massOf (μ.restrict (γ • Z)) (ψ (act g y)) = massOf (μ.restrict Z) ((ψ (act g y)).comp (γ • ·) (measurable_const_smul γ)) :=
    funext fun _ => (p.keeps.integral_comp (measurableEmbedding_const_smul γ) _).symm
  simp only [σ, e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  refine (sum_excess_step_le₆ _ _ _ τ0 (total Z) last).trans ((add_le_add (p.integral_le m0 small M0 (fun _ => sum_nonneg fun _ _ => exc_nonneg ..)
    (fun ω => (sum_le_sum fun r _ => ?_).trans (le ω y)) fun ω z i j => ?_) le_rfl).trans_eq (by ring))
  · simp [excess_eq_rank_sub_rank_inf₂]
  obtain rfl := p.cocycle ω z
  simpa only [sum_range] using! move γ ω y i j m N (bound ..)

end SteinbergForms.Labels
