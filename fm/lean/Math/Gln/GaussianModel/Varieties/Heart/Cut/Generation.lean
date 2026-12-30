import Gln.GaussianModel.Varieties.Heart.Cut.UntranslatedCut
import Gln.GaussianModel.Varieties.Jets.TwoOutOfThree

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked MulOpposite
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α γ ι κ σ V : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype γ] [Fintype ι] [Fintype κ] {n : ℕ} [NeZero n]
  [AddCommGroup V] [Module R V] [Fintype σ] [LinearOrder σ] {a b : ℤ} {ε : ℝ}

section
omit [Algebra Qbar R]
variable (P : Axial σ R V) [∀ a, FinDim R (P.deg a)]

theorem defect_eq_ker : P.defect a = 2 * rdim R ↥(P.chains a ⊓ (kos P.axis).ker) - ∑ T : Finset σ, rdim R (P.deg (a + T.card)) := by
  have : FinDim R (P.chains a) := finDim_pi _
  rw [← rdim_pi_univ_eq_sum]
  change rdim R (P.chains a) - 2 * rdim R _ = _ - rdim R (P.chains a)
  linarith [realModuleDim_inf_ker_add_map (kos P.axis) (P.chains a)]

theorem defect_eq_excess : P.defect a = exc (P.chains a ⊓ (kos P.axis).ker) ((P.chains a).map (kos P.axis)) := by
  have : FinDim R (P.chains a) := finDim_pi _
  rw [excess_of_ge₃ (A := P.chains a ⊓ (kos P.axis).ker) (B := (P.chains a).map (kos P.axis))
    (map_le_iff_le_comap.2 fun _ m => ⟨kos_chains (fun j _ _ => P.axis_mem j) m, kos_kos P.comm _⟩)]
  change rdim R (P.chains a) - 2 * rdim R _ = _
  linarith [realModuleDim_inf_ker_add_map (kos P.axis) (P.chains a)]

theorem excess_deg_succ_le {A B} (h : ∀ j, Submodule.map (P.axis j) A ≤ B) : exc (P.deg (a + 1)) B ≤ P.defect (a + 1 - card σ) + card σ * exc (P.deg a) A := by
  have : FinDim R (P.chains (a + 1 - card σ)) := finDim_pi _
  rw [defect_eq_excess]
  refine (excess_triangle₅ (⨆ j, (P.deg a).map (P.axis j))).trans (add_le_add ((excess_mono₄ (fun v m => ?_) ?_).trans (excess_map_le₄ (g := .proj .univ)))
    ((exc_iSup_le₂ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => (excess_mono₄ le_rfl (h j)).trans excess_map_le₄).trans_eq (nsmul_eq_mul ..))))
  · refine ⟨Pi.single .univ v, ⟨fun T _ => by obtain rfl | n := eq_or_ne T .univ <;> simp [*], funext fun T => (kos_apply ..).trans ?_⟩, by simp⟩
    exact Finset.sum_eq_zero fun j _ => by simp [show T.erase j ≠ .univ from fun e => by simpa using congr(j ∈ $e)]
  rintro _ ⟨_, ⟨c, m, rfl⟩, rfl⟩
  rw [LinearMap.proj_apply, kos_apply]
  exact sum_mem fun j k => zsmul_mem (mem_iSup_of_mem j (mem_map_of_mem ((congrArg P.deg (by have := Finset.card_erase_add_one k; rw [Finset.card_univ] at this; omega)).le (m _ trivial)))) _

end

variable (n) in
def solved (m : Matrix α γ (Forms X R)) (I : γ → Ideal X.A) : Axial (Fin (S.width + 1)) R (α → Forms X R) where
  deg a := rows α (forms X R (a • (polar X n).deg)) ⊓ (Submodule.pi .univ (widen R <| I ·)).comap ((Probe.self X R).mat m)
  axis j := (Probe.self X R).times ((polar X n).val j)
  axis_mem j _ v h := ⟨fun i t => forms_mul (h.1 i t) (forms_tmul 1 ((polar X n).mem j)), show _ ∈ Submodule.pi .. from Probe.times_mat _ _ m v ▸ fun i t => widen_mul (h.2 i t) _⟩
  comm _ _ := LinearMap.ext fun _ => funext fun _ => mul_form_comm ..

variable {m : Matrix α γ (Forms X R)} {I : γ → Ideal X.A}

instance : Module.Finite R ((solved n m I).deg a) := by
  have : Submodule.pi .univ (widen R <| I ·) = (LinearMap.pi fun i => ((I i).restrictScalars Qbar).mkQ.baseChange R ∘ₗ .proj i).ker :=
    Submodule.ext fun v => by simpa [funext_iff] using! forall_congr' fun i => (SetLike.ext_iff.1 (lTensor_mkQ R ((I i).restrictScalars Qbar)) (v i)).symm
  rw [show (solved n m I).deg a = rows α (forms X R (a • (polar X n).deg)) ⊓ _ from congrArg (_ ⊓ comap ((Probe.self X R).mat m) ·) this, ← LinearMap.ker_comp]
  infer_instance

theorem mat_changeCoefficients (φ : R →ₐ[Qbar] R) (m : Matrix ι κ _) (v) :
    (Probe.self X R).mat (m.map (changeCoefficients φ _)) (each (changeCoefficients φ _) ι v) = each (changeCoefficients φ _) κ ((Probe.self X R).mat m v) := funext (by simp [Probe.mat_apply, changeCoefficients_mul])

theorem solved_changeCoefficients (φ : R →ₐ[Qbar] R) : (solved n (m.map (changeCoefficients φ _)) I).deg a = rise (each (changeCoefficients φ _) α) ((solved n m I).deg a) := by
  simp only [solved, rise_inf ((isInduced_changeCoefficients ..).each _), rise_comap ((isInduced_changeCoefficients ..).each _) ((isInduced_changeCoefficients ..).each _) (mat_changeCoefficients φ m), rise_pi, forms, rise_baseChange]

theorem defect_changeCoefficients (φ : R →ₐ[Qbar] R) : (solved n (m.map (changeCoefficients φ _)) I).defect a = (solved n m I).defect a := by
  have i := ((isInduced_changeCoefficients φ X.A).each α).each (Finset (Fin (S.width + 1)))
  change rdim R _ - 2 * rdim R _ = rdim R _ - 2 * rdim R _
  rw [show (solved n (m.map (changeCoefficients φ _)) I).chains a = rise (each (each (changeCoefficients φ _) α) _) ((solved n m I).chains a) by simp only [Axial.chains, solved_changeCoefficients, rise_pi],
    map_rise (l := each (each (changeCoefficients φ _) α) _) (f := kos (solved n m I).axis) fun _ => funext₂ (by simp [kos_apply, solved, changeCoefficients_mul, -zsmul_eq_mul]), rdim_rise_eq i, rdim_rise_eq i]

namespace Place
variable (z : Place X R n)

variable (α) in
def turned (f : Matrix ι κ (Toric R S.width)) := ((Probe.self X R).pi α 0).mat (blocks (f.map z.φ))

theorem turned_apply (f : Matrix ι κ _) (v q i) : z.turned α f v q i = ∑ p, v p i * z.φ (f p.1 q.1) p.2 q.2 := by rw [turned, Probe.mat_apply, Finset.sum_apply]; rfl

theorem turned_mul {μ : Type} [Fintype μ] (f : Matrix ι κ (Toric R S.width)) (g : Matrix κ μ (Toric R S.width)) (v) : z.turned α g (z.turned α f v) = z.turned α (f * g) v := by
  simp only [turned, Matrix.map_mul, blocks_mul, Probe.mat_mul]

variable (m I) in
abbrev solved := Heart.solved n (m.map (changeCoefficients (odd z.e) _)) I

theorem turned_mat (f : Matrix ι κ _) (m : Matrix α γ _) (v q) :
    (Probe.self X R).mat (m.map (changeCoefficients (odd z.e) _)) (z.turned α f v q) = z.turned γ f ((Probe.self X R).mat (m.map (changeCoefficients (odd z.e) _)) <| v ·) q := funext fun _ => by
  have this (p a b u) (v : Forms X R) : v * z.φ p a b * changeCoefficients (odd z.e) _ u = v * changeCoefficients (odd z.e) _ u * z.φ p a b :=
    have ⟨w, h⟩ := z.φ_even p a b; h ▸ (Kernel.commute_changeCoefficients w u).right_comm v
  simp only [Probe.mat_apply, turned_apply, Probe.self_act, Matrix.map_apply, Finset.sum_mul, this]; exact Finset.sum_comm

theorem turned_mem {f : Matrix ι κ _} (h : (Heart.toric R S.width).Maps a b f) {v} (k : v ∈ rows _ ((z.solved m I).deg a)) : z.turned α f v ∈ rows _ ((z.solved m I).deg b) := fun q t =>
  ⟨fun i _ => z.turned_apply f v q i ▸ sum_mem fun p _ => forms_mul ((k p t).1 i t) (z.φ_mem (h ..) ..),
    fun i _ => by rw [turned_mat, turned_apply]; exact sum_mem fun p _ => widen_mul ((k p t).2 i t) _⟩

variable [DecidableEq ι]

variable (ι m I) in
def axial (a : ℤ) : Axial (Fin (S.width + 1)) R (ι × z.μ → α → Forms X R) :=
  ⟨fun q => rows _ ((z.solved m I).deg (a + q)), fun j => z.turned α ((Heart.toric R _).pow ι j 1), fun j _ _ => z.turned_mem ((Heart.toric R _).maps_pow j (by simp [add_assoc])),
    fun i j => LinearMap.ext fun v => by rw [Module.End.mul_apply, Module.End.mul_apply, turned_mul, turned_mul, Jets.Scale.pow_comm]⟩

instance : FinDim R ((z.axial ι m I a).deg b) := finDim_pi _

theorem defect_axial : (z.axial ι m I a).defect b ≤ card (ι × z.μ) * (Heart.solved n m I).defect (a + b) := by
  have : FinDim R ((z.axial ι m I a).chains b) := finDim_pi _
  have : FinDim R ((z.solved m I).chains (a + b)) := finDim_pi _
  have le := (Leads.ker (ht := fun p : ι × z.μ => z.height p.2) (c := (LinearMap.proj · |>.compLeft _)) (c' := (LinearMap.proj · |>.compLeft _)) (A := (z.axial ι m I a).chains b)
    (B := fun _ => (z.solved m I).chains (a + b)) (f := kos (z.axial ι m I a).axis) (f₀ := kos (z.solved m I).axis) (fun _ h p _ T t => by simpa only [add_assoc] using! h T t p t)
      fun v p h => ?_).rdim_le_sum_of_leads fun _ h => funext₂ fun T p => congrFun (h p) T
  · grw [← defect_changeCoefficients (odd z.e), defect_eq_ker, defect_eq_ker, le]
    simp only [fun q => show rdim R ((z.axial ι m I a).deg q) = _ from rdim_pi_univ_eq_sum _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [mul_sub, mul_left_comm, Finset.sum_congr rfl fun T _ => congrArg (rdim R <| (z.solved m I).deg ·) (add_assoc a b (Finset.card T))]
  suffices ∀ j T i, (z.axial ι m I a).axis j (v T) p i = v T p i * 1 ⊗ₜ (polar X n).val j by ext; simp [kos_apply, this, Heart.solved]
  refine fun j T i => (z.turned_apply ..).trans (.trans (Finset.sum_congr rfl fun k _ => ?_) (Fintype.sum_ite_eq' p fun k => v T k i * 1 ⊗ₜ (polar X n).val j))
  by_cases lt : z.height k.2 < z.height p.2
  · simp [show v T k = 0 from congrFun (h k lt) T]
  by_cases x : k.1 = p.1 <;> by_cases y : k.2 = p.2 <;> simp [Jets.Scale.pow, Prod.ext_iff, x, z.axis, sub_eq_zero.1 (not_not.1 (mt (z.lt j _ _) lt))] <;> simp [y, Matrix.one_apply]

end Place

variable (X) in
theorem Bundle.exists_exact (K : Bundle R S.width) : ∃ (N : ℕ) (C : ℝ), ∀ {n} [NeZero n] (z : Place X R n) {α γ : Type} [Fintype α] [Fintype γ] (m : Matrix α γ _) (I a), ∀ ε ≥ 0,
    (∀ p ≤ N, ∀ q ≤ N, (solved n m I).defect (K.tw p + (a + q)) ≤ ε) → exc (rows _ ((z.solved m I).deg (K.tw 1 + a)) ⊓ (z.turned α (K.cx.d 0)).ker)
      ((rows _ ((z.solved m I).deg (K.tw 2 + a))).map (z.turned α (K.cx.d 1))) ≤ C * (card z.μ * ε) := by
  obtain ⟨c, split⟩ := K.split
  let N := (S.width + 1) * c + S.width + 3
  refine ⟨N, Jets.loss (Fin (S.width + 1)) c * ∑ p ∈ .Iic N, card (K.cx.V p), fun z α _ _ _ m I a ε pos small => ?_⟩
  let P (p) := z.axial (K.cx.V p) m I (K.tw p)
  have hom {p q e f} (h : (toric R _).Maps (K.tw p) (K.tw q + e) f) : (P p).Hom (P q) e (z.turned α f) :=
    ⟨z.turned_mem h.cast, fun j v => (z.turned_mul ..).trans (.trans (by rw [Jets.Scale.pow_comm]) (z.turned_mul ..).symm)⟩
  have pow (p j) (c : ℕ) (v) : ((P p).axis j ^ c) v = z.turned α ((toric R _).pow _ j c) v := by
    induction c with
    | zero => exact funext₂ fun a l => by simp [Jets.Scale.pow, z.turned_apply, Matrix.one_apply, Fintype.sum_prod_type, apply_ite z.φ, Matrix.ite_apply]
    | succ c ih => rw [pow_succ', Module.End.mul_apply, ih, Jets.Scale.pow_add]; exact z.turned_mul ..
  have zero (p v) : z.turned α (K.cx.d p) (z.turned α (K.cx.d (p + 1)) v) = 0 := by rw [z.turned_mul, K.cx.d_d]; ext; simp [z.turned_apply]
  have key := Axial.homology_le (c := c) (g := a) (ε := (∑ p ∈ .Iic N, card (K.cx.V p) : ℕ) * (card z.μ * ε)) P (fun p q => FinDim.ne_top (M := (z.axial ..).deg q))
    (z.turned α <| K.cx.d ·) (fun p => hom (K.cx.maps p).cast) zero
    (fun j => let ⟨h, maps, e⟩ := split (S.width + 2) j; ⟨(z.turned α <| h ·), fun p => hom (maps p), fun p l v => by
      rw [z.turned_mul, z.turned_mul, pow, ← e p (by simp at l; omega)]; ext; simp [z.turned_apply, mul_add, Finset.sum_add_distrib]⟩) fun p l q k => by
    rw [Fintype.card_fin] at l k
    grw [z.defect_axial, small (p + 1) (by omega) q (by omega), ← Finset.single_le_sum (a := p + 1) (by simp) (Finset.mem_Iic.2 (by omega))]; simp [mul_assoc]
  rw [excess_of_ge₃ (by rintro _ ⟨v, m, rfl⟩; exact ⟨z.turned_mem (K.cx.maps 1).cast m, zero 0 v⟩), eq_sub_of_add_eq (realModuleDim_inf_ker_add_map ..), sub_sub, sub_le_iff_le_add', mul_assoc]
  exact key

variable (n m I) in
theorem exists_generators (a : ℤ) : ∃ (k : ℕ) (u : Matrix (Fin k) α _), (∀ i, u i ∈ (solved n m I).deg a) ∧ ∀ ε ≥ 0, ∀ q : ℕ, (∀ p ∈ Set.Icc (a - S.width) (a + q), (solved n m I).defect p ≤ ε) →
    exc ((solved n m I).deg (a + q)) ((rows _ (forms X R ((q : ℤ) • (polar X n).deg))).map ((Probe.self X R).mat u)) ≤ (S.width + 2) ^ q * ε := by
  obtain ⟨k, u, span⟩ := fg_iff_exists_fin_generating_family.1 ((Module.Finite.iff_fg (N := (solved n m I).deg a)).1 inferInstance)
  refine ⟨k, .of u, fun i => span ▸ subset_span ⟨i, rfl⟩, fun ε pos q h => ?_⟩
  induction q with
  | zero =>
    rw [Nat.cast_zero, add_zero, ← span]
    refine (excess_eq_zero_of_le₂ (span_le.2 (Set.range_subset_iff.2 fun i => ?_))).trans_le (by positivity)
    exact ⟨Pi.single i 1, le_comap_single_pi _ (forms_tmul 1 (by simpa using X.one_mem)), (Probe.self_mat ..).trans (Matrix.single_one_vecMul ..)⟩
  | succ q ih =>
    rw [Nat.cast_succ, ← add_assoc]
    refine (excess_deg_succ_le _ (A := (rows _ (forms X R ((q : ℤ) • (polar X n).deg))).map ((Probe.self X R).mat (.of u))) ?_).trans ?_
    · rintro j _ ⟨_, ⟨v, k, rfl⟩, rfl⟩
      exact ⟨_, fun i t => forms_mul (k i t) (forms_tmul 1 ((polar X n).mem j)), (Probe.times_mat ..).symm⟩
    grw [ih fun p k => h p ⟨k.1, k.2.trans (by simp)⟩, h _ (by simp; omega), pow_succ]
    simp; nlinarith [one_le_pow₀ (n := q) (show (1 : ℝ) ≤ S.width + 2 by norm_cast; omega)]

end GaussianVarieties.Heart
