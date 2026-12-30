import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
section

open Filter Topology
open PadicHodge hiding io
open ClassFieldsTheory.LA WeilDeligneTheory.S
open scoped Classical

namespace PhiModuleTheory.P.WeightZeroCharacterUnramified
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Type} {𝒜 : Subalgebra (Qp p) (X → ℂ_[p])}

def Cl (𝒜 : Subalgebra (Qp p) (X → ℂ_[p])) : Prop :=
  ∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜

theorem iter_eq (u : ℂ_[p]) (n : ℕ) : (fun z => (1 + z) ^ p - 1)^[n] (u - 1) = u ^ p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]; simp

theorem near_aux {u : ℂ_[p]} (h : Nr u) (n k : ℕ) :
    ‖(fun z => (1 + z) ^ p - 1)^[k + n] (u - 1) / (p : ℂ_[p]) ^ (k + n) -
      (fun z => (1 + z) ^ p - 1)^[n] (u - 1) / (p : ℂ_[p]) ^ n‖ ≤ ‖u - 1‖ ^ 2 / ‖(p : ℂ_[p])‖ * ‖(p : ℂ_[p])‖ ^ n := by
  have p1 : ‖(p : ℂ_[p])‖ ≤ 1 := norm_p_lt.le
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [← sub_add_sub_cancel _ ((fun z => (1 + z) ^ p - 1)^[k + n] (u - 1) / (p : ℂ_[p]) ^ (k + n)),
      show k + 1 + n = k + n + 1 by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((isAttractingFixedPoint_one_add_pow_sub_one.step h (k + n)).trans ?_) ih)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one (norm_nonneg _) p1 (by omega)

theorem norm_log_sub_approx_le {u : ℂ_[p]} (h : Nr u) (n : ℕ) :
    ‖lg u - (u ^ p ^ n - 1) / (p : ℂ_[p]) ^ n‖ ≤ ‖u - 1‖ ^ 2 / ‖(p : ℂ_[p])‖ * ‖(p : ℂ_[p])‖ ^ n := by
  have t := ((isAttractingFixedPoint_one_add_pow_sub_one.tend h).comp (tendsto_add_atTop_nat n)).sub_const
    ((fun z => (1 + z) ^ p - 1)^[n] (u - 1) / (p : ℂ_[p]) ^ n)
  have := le_of_tendsto' t.norm fun k => near_aux h n k
  rwa [iter_eq] at this

theorem pow_sub_one_div_mem {f : X → ℂ_[p]} (h : f ∈ 𝒜) (n : ℕ) :
    (fun x => (f x ^ p ^ n - 1) / (p : ℂ_[p]) ^ n) ∈ 𝒜 := by
  have := 𝒜.smul_mem (sub_mem (pow_mem h (p ^ n)) (one_mem 𝒜)) (((p : Qp p) ^ n)⁻¹)
  convert this using 1
  funext x
  simp [Algebra.smul_def, div_eq_mul_inv, mul_comm]

theorem log_mem_of_isClosedUnderUniformLimits (hc : Cl 𝒜) {f : X → ℂ_[p]} (h : f ∈ 𝒜) (hn : ∀ x, Nr (f x)) :
    (fun x => lg (f x)) ∈ 𝒜 := by
  refine hc _ fun ε hε => ?_
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  refine ⟨_, pow_sub_one_div_mem h n, fun x => (norm_log_sub_approx_le (hn x) n).trans ?_⟩
  have a : ‖f x - 1‖ ≤ ‖(p : ℂ_[p])‖ := (hn x).le
  have p1 : ‖(p : ℂ_[p])‖ ≤ 1 := norm_p_lt.le
  have : ‖f x - 1‖ ^ 2 / ‖(p : ℂ_[p])‖ ≤ 1 := by
    rw [div_le_one p_pos, sq]
    exact (mul_le_mul a (a.trans p1) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  exact (mul_le_of_le_one_left (by positivity) this).trans hn'.le

theorem st_mem (hc : Cl 𝒜) {y : X → ℂ_[p]} (hy : y ∈ 𝒜) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ < ‖(p : ℂ_[p])‖)
    (hn : ∀ x, ‖y x‖ ≤ δ) (k : ℕ) :
    ∃ v ∈ 𝒜, ∀ x, ‖v x - 1‖ ≤ δ ∧ ‖y x - lg (v x)‖ ≤ δ * (δ / ‖(p : ℂ_[p])‖) ^ k := by
  have nr : ∀ {u : ℂ_[p]}, ‖u - 1‖ ≤ δ → Nr u := fun h => h.trans_lt d1
  induction k with
  | zero => exact ⟨1, one_mem 𝒜, fun x => by simpa [padicLog_one₄] using ⟨d0, hn x⟩⟩
  | succ k ih =>
    obtain ⟨v, h1, h2⟩ := ih
    have dq : δ / ‖(p : ℂ_[p])‖ ≤ 1 := (div_le_one p_pos).2 d1.le
    have h3 : ∀ x, ‖y x - lg (v x)‖ ≤ δ := fun x => (h2 x).2.trans (mul_le_of_le_one_right d0
      (pow_le_one₀ (by positivity) dq))
    have h4 : ∀ x, Nr (1 + (y x - lg (v x))) := fun x => by simpa [Nr] using (h3 x).trans_lt d1
    have hl : (fun x => lg (v x)) ∈ 𝒜 := log_mem_of_isClosedUnderUniformLimits hc h1 fun x => nr (h2 x).1
    refine ⟨fun x => v x * (1 + (y x - lg (v x))),
      mul_mem h1 (add_mem (one_mem 𝒜) (sub_mem hy hl)), fun x => ⟨?_, ?_⟩⟩
    · rw [show v x * (1 + (y x - lg (v x))) - 1 = (v x - 1) + v x * (y x - lg (v x)) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2 x).1
        (by rw [norm_mul, (nr (h2 x).1).norm, one_mul]; exact h3 x))
    · have := isAttractingFixedPoint_one_add_pow_sub_one.sub (h4 x)
      rw [padicLog_mul₃ (nr (h2 x).1) (h4 x), ← sub_sub, norm_sub_rev]
      rw [add_sub_cancel_left] at this
      refine (le_of_eq_of_le (by rw [lg, add_sub_cancel_left]) this).trans ?_
      rw [sq, pow_succ, ← mul_assoc, mul_div_assoc]
      exact mul_le_mul (h2 x).2 (div_le_div_of_nonneg_right (h3 x) p_pos.le) (by positivity) (by positivity)

theorem exp_mem (hc : Cl 𝒜) {y w : X → ℂ_[p]} (hy : y ∈ 𝒜) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ < ‖(p : ℂ_[p])‖)
    (hn : ∀ x, ‖y x‖ ≤ δ) (hw : ∀ x, Nr (w x)) (e : ∀ x, lg (w x) = y x) : w ∈ 𝒜 := by
  refine hc _ fun ε hε => ?_
  have dq : δ / ‖(p : ℂ_[p])‖ < 1 := (div_lt_one p_pos).2 d1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε dq
  obtain ⟨v, h1, h2⟩ := st_mem hc hy d0 d1 hn k
  refine ⟨v, h1, fun x => ?_⟩
  have nv : Nr (v x) := (h2 x).1.trans_lt d1
  rw [← norm_padicLog_sub_padicLog₂ (hw x) nv, e]
  refine (h2 x).2.trans ((mul_le_of_le_one_left (by positivity) ?_).trans hk.le)
  exact d1.le.trans norm_p_lt.le

def ee (y : ℂ_[p]) : ℂ_[p] := if h : ‖y‖ < ‖(p : ℂ_[p])‖ then (exists_padicLog_eq₂ h).choose else 1
theorem near_one_exp_and_log_exp {y : ℂ_[p]} (h : ‖y‖ < ‖(p : ℂ_[p])‖) : Nr (ee y) ∧ lg (ee y) = y := by
  rw [ee, dif_pos h]; exact (exists_padicLog_eq₂ h).choose_spec
theorem near_one_galois_conj {a : Qp p} (h : Nr (io a)) (g : Γ p) : Nr (io (g a)) := by
  simpa [galois_action_embedding_comm] using h.σ g
def lq (a : Qp p) : Qp p := if h : ∃ b, io b = lg (io a) then h.choose else 0
theorem io_lq_eq_lg_io {a : Qp p} (h : Nr (io a)) : io (lq a) = lg (io a) := by
  have : ∃ b, io b = lg (io a) := alg_of ((ev_fix a).mono fun g e => by rw [sigmaC_lg_eq_lg_sigmaC h, galois_action_embedding_comm, e])
  rw [lq, dif_pos this]; exact this.choose_spec
def qe (b : Qp p) : Qp p := if h : ∃ a, io a = ee (io b) then h.choose else 1
theorem io_qe_eq_ee_io {b : Qp p} (h : ‖io b‖ < ‖(p : ℂ_[p])‖) : io (qe b) = ee (io b) := by
  obtain ⟨n1, n2⟩ := near_one_exp_and_log_exp h
  have : ∃ a, io a = ee (io b) := alg_of ((ev_fix b).mono fun g e => by
    refine eq_of_padicLog_eq₂ (n1.σ g) n1 ?_
    rw [← sigmaC_lg_eq_lg_sigmaC n1, n2, galois_action_embedding_comm, e])
  rw [qe, dif_pos this]; exact this.choose_spec
def W (s a : Qp p) : Qp p := qe (s * lq a)
variable {s a a' : Qp p}
theorem W_spec (hs : ‖s‖ ≤ 1) (ha : Nr (io a)) : Nr (io (W s a)) ∧ lg (io (W s a)) = io s * lg (io a) := by
  have h : ‖io (s * lq a)‖ < ‖(p : ℂ_[p])‖ := by
    rw [map_mul, io_lq_eq_lg_io ha, norm_mul, norm_padicComplexEmbedding, norm_padicLog₃ ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt ha
  rw [W, io_qe_eq_ee_io h]
  obtain ⟨n1, n2⟩ := near_one_exp_and_log_exp h
  exact ⟨n1, by rw [n2, map_mul, io_lq_eq_lg_io ha]⟩
theorem W_eq (hs : ‖s‖ ≤ 1) (ha : Nr (io a)) {u : Qp p} (hu : Nr (io u))
    (e : lg (io u) = io s * lg (io a)) : W s a = u := by
  obtain ⟨n1, n2⟩ := W_spec hs ha
  exact io.injective (eq_of_padicLog_eq₂ n1 hu (n2.trans e.symm))
theorem W_zero (ha : Nr (io a)) : W 0 a = 1 :=
  W_eq (by simp) ha (by simpa using nr_one) (by simp [padicLog_one₄])
theorem W_one (ha : Nr (io a)) : W 1 a = a := W_eq (by simp) ha ha (by simp)
theorem W_of_one (hs : ‖s‖ ≤ 1) : W s 1 = 1 :=
  W_eq hs (by simpa using nr_one) (by simpa using nr_one) (by simp [padicLog_one₄])
theorem W_mul (hs : ‖s‖ ≤ 1) (ha : Nr (io a)) (ha' : Nr (io a')) : W s (a * a') = W s a * W s a' := by
  obtain ⟨n1, n2⟩ := W_spec hs ha
  obtain ⟨n3, n4⟩ := W_spec hs ha'
  have m : Nr (io (a * a')) := by rw [map_mul]; exact ha.mul ha'
  refine W_eq hs m (by rw [map_mul]; exact n1.mul n3) ?_
  rw [map_mul, map_mul, padicLog_mul₃ n1 n3, n2, n4, padicLog_mul₃ ha ha']; ring
theorem W_lip (hs : ‖s‖ ≤ 1) (ha : Nr (io a)) (ha' : Nr (io a')) : ‖W s a - W s a'‖ ≤ ‖a - a'‖ := by
  obtain ⟨n1, n2⟩ := W_spec hs ha
  obtain ⟨n3, n4⟩ := W_spec hs ha'
  have e1 := norm_padicLog_sub_padicLog₂ n1 n3
  have e2 := norm_padicLog_sub_padicLog₂ ha ha'
  rw [← map_sub, norm_padicComplexEmbedding] at e1 e2
  rw [← e1, ← e2, n2, n4, ← mul_sub, norm_mul, norm_padicComplexEmbedding]
  exact mul_le_of_le_one_left (norm_nonneg _) hs
theorem W_sub (hs : ‖s‖ ≤ 1) (ha : Nr (io a)) : ‖W s a - 1‖ ≤ ‖a - 1‖ := by
  simpa [W_of_one hs] using W_lip hs ha (a' := 1) (by simpa using nr_one)
theorem W_ne (hs : ‖s‖ ≤ 1) (ha : Nr (io a)) : W s a ≠ 0 := fun h => by
  have := (W_spec hs ha).1.ne
  simp [h] at this
theorem W_mem (hc : Cl 𝒜) {s : X → Qp p} (hs : (fun x => io (s x)) ∈ 𝒜) (h1 : ∀ x, ‖s x‖ ≤ 1)
    (ha : Nr (io a)) : (fun x => io (W (s x) a)) ∈ 𝒜 := by
  have hy : (fun x => io (s x * lq a)) ∈ 𝒜 := by
    have := 𝒜.smul_mem hs (lq a)
    convert this using 1
    funext x
    simp [Algebra.smul_def, mul_comm]
  refine exp_mem hc hy (norm_nonneg (lg (io a))) (by rw [norm_padicLog₃ ha]; exact ha) (fun x => ?_)
    (fun x => (W_spec (h1 x) ha).1) (fun x => ?_)
  · rw [map_mul, io_lq_eq_lg_io ha, norm_mul, norm_padicComplexEmbedding]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  · rw [(W_spec (h1 x) ha).2, map_mul, io_lq_eq_lg_io ha]

section
open PadicHodge.Z PadicHodge.G PadicHodge.W PadicHodge.TriangularMinors Polynomial Matrix
theorem conj_apply_fin_one {A : Type} [CommRing A] (X Z : GL (Fin 1) A) : (X * Z * X⁻¹).val 0 0 = Z.val 0 0 := by
  have e : (X * X⁻¹).val 0 0 = 1 := by rw [mul_inv_cancel]; simp
  simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero] at e ⊢
  linear_combination (Z.val 0 0) * e
theorem unr_one {H : Subgroup (Γ p)} {ρ : LRep p 1} (hc : Crys H ρ) (hT : ∀ γ, HasHT H ρ γ {0}) {g : Γ p}
    (hH : g ∈ H) (hg : Deg g 0 0) : (ρ g).val 0 0 = 1 := by
  obtain ⟨W, h6⟩ := IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σB g)) (σ' := fun g => algClosureTensorMap (σT _ g)) (coeffTensorMap _ (βT ℤ_[p]))
    (fun g => cmap_tmap_eq_tmap_cmap (βT_σ g)) hc.2
  have h1 : ∀ g ∈ H, acT σX ρ g (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val =
      (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val := fun g hg => by
    have := congrArg (·.map C) (h6 g hg)
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σX_C] at this
    exact this
  obtain ⟨χ, X, a, b⟩ := ord_core (n := 0) hc.1 hc.1.1 le_rfl (by simpa using hT)
    (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W) h1 (fun g hg _ => h1 g hg)
    (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      simp [NilpotentJordanBlock, Matrix.mul_apply])
  have e := (b g hH).2 0
  rw [a g hH hg] at e
  rw [← conj_apply_fin_one X, e]; simp
end
end
end PhiModuleTheory.P.WeightZeroCharacterUnramified
end
section

open Filter Topology
open PadicHodge hiding io
open ClassFieldsTheory.LA WeilDeligneTheory.S
open scoped Classical

namespace PhiModuleTheory.P
noncomputable section
namespace CharacterRestrictionQuotient
open WeightZeroCharacterUnramified
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def uq (a : Qp p) : (Qp p)ˣ := if h : a ≠ 0 then Units.mk0 a h else 1
theorem coe_toUnit_of_ne_zero₂ {a : Qp p} (h : a ≠ 0) : (uq a : Qp p) = a := by simp [uq, h]
def nu (χ η : Γ p → (Qp p)ˣ) (g : Γ p) : Qp p := (χ g : Qp p) * ((η g : Qp p))⁻¹

theorem norm_diagonal_sub_one_le {c : Fin n → Γ p → (Qp p)ˣ} {g : Γ p} {ε : ℝ} (e : 0 ≤ ε)
    (h : ∀ l, ‖(c l g : Qp p) - 1‖ ≤ ε) (i j : Fin n) : ‖((dgL c g).val - 1) i j‖ ≤ ε := by
  by_cases hij : i = j
  · subst hij
    simpa [dgL] using h i
  · simpa [dgL, Matrix.one_apply, hij] using e

theorem mul_sub_le {u v : Qp p} {ε : ℝ} (hv : Nr (io v)) (h : ‖u - 1‖ ≤ ε) (h' : ‖v - 1‖ ≤ ε) :
    ‖u * v - 1‖ ≤ ε := by
  rw [← norm_padicComplexEmbedding_sub_one, map_mul, show io u * io v - 1 = (io u - 1) * io v + (io v - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rwa [norm_padicComplexEmbedding_sub_one]))
  rw [norm_mul, hv.norm, mul_one, norm_padicComplexEmbedding_sub_one]
  exact h

theorem cont_lip {U : Set (Γ p)} {f φ : Γ p → Qp p} (hφ : ContinuousOn φ U)
    (h : ∀ a ∈ U, ∀ b ∈ U, ‖f a - f b‖ ≤ ‖φ a - φ b‖) : ContinuousOn f U := by
  intro b hb
  have t := Metric.tendsto_nhds.1 (hφ b hb)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [t ε hε, self_mem_nhdsWithin] with a h1 h2
  rw [dist_eq_norm] at h1 ⊢
  exact (h a h2 b hb).trans_lt h1

section
variable {U : Subgroup (Γ p)} {η χ : Fin n → Γ p → (Qp p)ˣ}

theorem fam (hU : IsOpen (U : Set (Γ p))) (cη : ∀ l, Ch U fun g => (η l g : Qp p))
    (cχ : ∀ l, Ch U fun g => (χ l g : Qp p)) (hc : Crys U (dgL η)) (M : Γ p → Multiset ℤ)
    (hd : DeR U (dgL η)) (hM : ∀ γ, HasHT U (dgL η) γ (M γ))
    (e : ∀ l, ∀ g ∈ U, Deg g 0 0 → χ l g = η l g)
    (n1 : ∀ l, ∀ g ∈ U, Nr (io (η l g : Qp p))) (n2 : ∀ l, ∀ g ∈ U, Nr (io (nu (χ l) (η l) g))) :
    FamStep (dgL η) (dgL χ) := by
  obtain ⟨A, _, _, S, -⟩ := (bas p).U ⊥ 1 inferInstance (by simp) (by simp)
  let s : S.X → Qp p := fun x => ((S.pt x S.s : OE (S.fld x)) : Qp p)
  have s1 : ∀ x, ‖s x‖ ≤ 1 := fun x => (S.pt x S.s).2.2
  have sm : (fun x => io (s x)) ∈ S.𝒜 := S.mem S.s
  have cν : ∀ l, Ch U (nu (χ l) (η l)) := fun l => (cχ l).mul' (cη l).inv
  let w : S.X → Fin n → Γ p → Qp p := fun x l g => W (s x) (nu (χ l) (η l) g)
  have w0 : ∀ x l, ∀ g ∈ U, w x l g ≠ 0 := fun x l g hg => W_ne (s1 x) (n2 l g hg)
  let c : S.X → Fin n → Γ p → (Qp p)ˣ := fun x l g =>
    if g ∈ U then η l g * uq (w x l g) else if s x = 1 then χ l g else η l g
  have cv : ∀ x l, ∀ g ∈ U, (c x l g : Qp p) = η l g * w x l g := fun x l g hg => by
    simp [c, hg, coe_toUnit_of_ne_zero₂ (w0 x l g hg)]
  have nw : ∀ x l, ∀ g ∈ U, Nr (io (w x l g)) := fun x l g hg => (W_spec (s1 x) (n2 l g hg)).1
  have rep : ∀ x, IsRepL U (dgL (c x)) := fun x => isLocalRep_diagonal_iff.2 ⟨hU, fun l => ⟨fun a ha b hb => Units.ext (by
    rw [Units.val_mul, cv x l _ (mul_mem ha hb), cv x l _ ha, cv x l _ hb]
    have e1 : w x l (a * b) = w x l a * w x l b := by
      simp only [w]
      rw [← W_mul (s1 x) (n2 l a ha) (n2 l b hb), ← (cν l).mul a ha b hb]
    have e2 : (η l (a * b) : Qp p) = η l a * η l b := (cη l).mul a ha b hb
    rw [e1, e2]
    ring), ContinuousOn.congr (f := fun g => (η l g : Qp p) * w x l g)
      ((cη l).cont.mul (cont_lip (cν l).cont fun a ha b hb => W_lip (s1 x) (n2 l a ha) (n2 l b hb)))
      fun g hg => cv x l g hg⟩⟩
  have cr : IsRepL U (dgL η) := hc.1
  have unr : ∀ x, (Crys U (dgL η) → Crys U (dgL (c x))) ∧ (DeR U (dgL η) → DeR U (dgL (c x)) ∧
      ∀ γ M, HasHT U (dgL η) γ M → HasHT U (dgL (c x)) γ M) := fun x =>
    crystalline_deRham_weights_diagonal_unramified_twist (local_admissibility_laws p) (rep x) cr fun l g hg d => Units.ext (by
      have : nu (χ l) (η l) g = 1 := by simp [nu, e l g hg d]
      rw [cv x l g hg]
      simp [w, this, W_of_one (s1 x)])
  have z0 : s S.x0 = 0 := by simp [s, S.s0]
  have z1 : s S.x1 = 1 := by simp [s, S.s1]
  refine ⟨U, S.X, S.𝒜, fun x => dgL (c x), M, S.x0, S.x1, S.dom, S.closed, fun g hg i j => ?_,
    fun x g hg i j => ?_, fun ε hε => ?_, fun x => ⟨(unr x).1 hc, ((unr x).2 hd).1, fun γ => ((unr x).2 hd).2 γ _ (hM γ)⟩,
    congrArg dgL (funext₂ fun l g => ?_), congrArg dgL (funext₂ fun l g => ?_)⟩
  · by_cases hij : i = j
    · subst hij
      have := S.𝒜.smul_mem (W_mem (𝒜 := S.𝒜) S.closed sm s1 (n2 i g hg)) (η i g : Qp p)
      convert this using 1
      funext x
      have := cv x i g hg
      simp [dgL, this, w, Algebra.smul_def]
      exact map_mul io _ _
    · convert S.𝒜.zero_mem using 1
      funext x
      simp [dgL, hij]
  · refine norm_diagonal_sub_one_le (norm_nonneg _) (fun l => ?_) i j
    rw [cv x l g hg]
    have pn : ‖(p : Qp p)‖ = ‖(p : ℂ_[p])‖ := by rw [← norm_padicComplexEmbedding]; simp
    have b1 : ‖(η l g : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ := by
      rw [pn, ← norm_padicComplexEmbedding_sub_one]; exact (n1 l g hg).le
    have b2 : ‖nu (χ l) (η l) g - 1‖ ≤ ‖(p : Qp p)‖ := by
      rw [pn, ← norm_padicComplexEmbedding_sub_one]; exact (n2 l g hg).le
    exact mul_sub_le (nw x l g hg) b1 ((W_sub (s1 x) (n2 l g hg)).trans b2)
  · obtain ⟨V, oV, hV⟩ := ex_open (eventually_all.2 fun l =>
      (tend_nr ((cη l).tend hU) hε).and (tend_nr ((cν l).tend hU) hε))
    refine ⟨V, oV, fun g a b x i j => norm_diagonal_sub_one_le hε.le (fun l => ?_) i j⟩
    rw [cv x l g b]
    exact mul_sub_le (nw x l g b) (hV g a l).1.le ((W_sub (s1 x) (n2 l g b)).trans (hV g a l).2.le)
  · by_cases hg : g ∈ U
    · refine Units.ext ?_
      rw [cv _ l g hg]
      simp [w, z0, W_zero (n2 l g hg)]
    · simp [c, hg, z0]
  · by_cases hg : g ∈ U
    · refine Units.ext ?_
      rw [cv _ l g hg]
      simp only [w, z1]
      rw [W_one (n2 l g hg)]
      have := (η l g).ne_zero
      simp only [nu]
      field_simp
    · simp [c, hg, z1]
end

theorem isCharacter_of_isRep {H : Subgroup (Γ p)} {φ : Γ p → (Qp p)ˣ} (hr : IsRepL H (c1 φ)) : Ch H fun g => (φ g : Qp p) := by
  obtain ⟨-, h⟩ := isLocalRep_diagonal_iff.1 hr
  obtain ⟨h1, h2⟩ := h 0
  exact ⟨by simpa using h1 1 H.one_mem 1 H.one_mem, fun a ha b hb => congrArg Units.val (h1 a ha b hb), h2⟩

theorem chr_res {H U : Subgroup (Γ p)} {φ : Γ p → (Qp p)ˣ} {b : Γ p → ℤ} (o : IsOpen (U : Set (Γ p))) (le : U ≤ H)
    (h : Crys H (c1 φ) ∧ ∀ γ, HasHT H (c1 φ) γ {b γ}) : Crys U (c1 φ) ∧ ∀ γ, HasHT U (c1 φ) γ {b γ} := by
  obtain ⟨a1, -, -, a2, -⟩ := local_properties_restrict_iso (local_admissibility_laws p) (ρ := c1 φ) (ρ' := c1 φ) (X := 1) o le fun g _ => by simp
  have := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ h.1)
  exact ⟨a1 h.1, fun γ => ((a2 this).2 γ _).1 (h.2 γ)⟩

theorem nu_chr {V : Subgroup (Γ p)} {φ ψ : Γ p → (Qp p)ˣ} {b : Γ p → ℤ}
    (h1 : Crys V (c1 φ) ∧ ∀ γ, HasHT V (c1 φ) γ {b γ}) (h2 : Crys V (c1 ψ) ∧ ∀ γ, HasHT V (c1 ψ) γ {b γ}) :
    Crys V (c1 fun g => ψ g * (φ g)⁻¹) ∧ ∀ γ, HasHT V (c1 fun g => ψ g * (φ g)⁻¹) γ {0} := by
  have hL := local_admissibility_laws p
  obtain ⟨d1, -, d3⟩ := hL.dual 1 V (c1 φ) (c1 fun g => (φ g)⁻¹) fun g _ => by
    ext x y
    obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
    simp [dgL]
  have t1 := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ h1.1)
  have t2 := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ h2.1)
  obtain ⟨e1, -, e3⟩ := hL.tens 1 1 V (c1 ψ) (c1 fun g => (φ g)⁻¹) (c1 fun g => ψ g * (φ g)⁻¹) fun g _ => by
    ext x y
    obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
    simp [dgL]
  refine ⟨e1 h2.1 (d1 h1.1), fun γ => ?_⟩
  simpa using (e3 t2 (d3 t1).1).2 γ _ _ (h2.2 γ) ((d3 t1).2 γ _ (h1.2 γ))
end CharacterRestrictionQuotient

open CharacterRestrictionQuotient WeightZeroCharacterUnramified in
theorem same (p : ℕ) [Fact p.Prime] : Same p := by
  intro n H H' η χ a hη hχ
  rcases n with _ | m
  · have : dgL η = dgL χ := funext fun g => Units.ext (Matrix.ext fun i => i.elim0)
    rw [this]
    exact .refl
  have hL := local_admissibility_laws p
  have o1 : IsOpen (H : Set (Γ p)) := (hη 0).1.1.1
  have o2 : IsOpen (H' : Set (Γ p)) := (hχ 0).1.1.1
  have oV : IsOpen ((H ⊓ H' : Subgroup (Γ p)) : Set (Γ p)) := o1.inter o2
  have cη : ∀ l, Ch (H ⊓ H') fun g => (η l g : Qp p) := fun l => (isCharacter_of_isRep (hη l).1.1).mono inf_le_left
  have cχ : ∀ l, Ch (H ⊓ H') fun g => (χ l g : Qp p) := fun l => (isCharacter_of_isRep (hχ l).1.1).mono inf_le_right
  have cν : ∀ l, Ch (H ⊓ H') (nu (χ l) (η l)) := fun l => (cχ l).mul' (cη l).inv
  obtain ⟨U₀, oU₀, hU₀⟩ := ex_open (eventually_all.2 fun l =>
    ((tend_nr ((cη l).tend oV) (p_pos (p := p))).mono fun _ h => (norm_padicComplexEmbedding_sub_one _).trans_lt h).and
    ((tend_nr ((cν l).tend oV) (p_pos (p := p))).mono fun _ h => (norm_padicComplexEmbedding_sub_one _).trans_lt h))
  have oU : IsOpen ((U₀ ⊓ (H ⊓ H') : Subgroup (Γ p)) : Set (Γ p)) := oU₀.inter oV
  have l0 : U₀ ⊓ (H ⊓ H') ≤ H ⊓ H' := inf_le_right
  have cE := fun l => chr_res (b := fun γ => a γ l) oU (l0.trans inf_le_left) (hη l)
  have cX := fun l => chr_res (b := fun γ => a γ l) oU (l0.trans inf_le_right) (hχ l)
  have dg := hL.diag _ _ η oU
  have hc := dg.1.2 fun l => (cE l).1
  refine .single (.inr (fam oU (fun l => (cη l).mono l0) (fun l => (cχ l).mono l0) hc
    (fun γ => Finset.univ.val.map (a γ)) (hL.cris_dR _ _ _ hc) (fun γ => dg.2.2 γ (a γ) fun l =>
      ⟨hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (cE l).1), (cE l).2 γ⟩) (fun l g hg d => ?_)
    (fun l g hg => (hU₀ g hg.1 l).1) (fun l g hg => (hU₀ g hg.1 l).2)))
  have e := nu_chr (cE l) (cX l)
  have := unr_one e.1 e.2 hg d
  exact Units.ext (by simpa [dgL, mul_inv_eq_one₀] using this)
end
end PhiModuleTheory.P
end
section

open PadicHodge PadicHodge.O Ideal Polynomial

namespace PhiModuleTheory.P
namespace FrobeniusOnEmbeddings
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hom_pow {k F : Type} [Field k] [Finite k] [Field F] [CharP k p] [CharP F p]
    (ι ι' : k →+* F) : ∃ i : ℕ, ∀ a, ι' a = ι a ^ p ^ i := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have lf : ∀ j : k →+* F, ∃ j' : k →ₐ[ZMod p] F, ∀ a, j' a = j a := fun j =>
    ⟨{ j with commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod (j.comp (algebraMap _ k)) (algebraMap _ F)) r },
      fun _ => rfl⟩
  obtain ⟨u, hu⟩ := lf ι
  obtain ⟨u', hu'⟩ := lf ι'
  have hinj : Function.Injective fun n : Fin (Module.finrank (ZMod p) k) =>
      u.comp (FiniteField.frobeniusAlgHom (ZMod p) k ^ n.1) := by
    intro a b h
    apply (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k).1
    ext x
    exact u.toRingHom.injective (DFunLike.congr_fun h x)
  have hs := hinj.bijective_of_nat_card_le (by
    simpa using card_algHom_le_finrank (ZMod p) k F)
  obtain ⟨n, hn⟩ := hs.2 u'
  refine ⟨n.1, fun a => ?_⟩
  rw [← hu, ← hu', ← hn]
  have key : ∀ m : ℕ, (FiniteField.frobeniusAlgHom (ZMod p) k ^ m) a = a ^ p ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgHom.mul_apply, ih, FiniteField.frobeniusAlgHom_apply, ZMod.card, ← pow_mul, ← pow_succ]
  simp only [AlgHom.comp_apply, key, map_pow]

theorem prev_pow {E : PadicCoeffField p} (ψ : SpecialFibreComponents E) (a : OE E) : (frobeniusInvComponent ψ) a ^ p = ψ a :=
  (frobeniusEquiv (Fl p) p).apply_symm_apply (ψ a)

theorem iter_pow {E : PadicCoeffField p} (i : ℕ) (ψ : SpecialFibreComponents E) (a : OE E) : (frobeniusInvComponent^[i] ψ) a ^ p ^ i = ψ a := by
  induction i generalizing ψ with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, ih, prev_pow]

theorem prev_inj {E : PadicCoeffField p} : Function.Injective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E) := fun ψ ψ' h =>
  AlgHom.ext fun a => by rw [← prev_pow ψ, ← prev_pow ψ', h]

theorem trans_pow {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ψ ψ' : SpecialFibreComponents E) :
    ∃ i : ℕ, ∀ a, ψ' a = ψ a ^ p ^ i := by
  obtain ⟨ϖ, hϖ⟩ := ex_u (E := E)
  have := u_max hϖ
  have := k_fin hϖ
  let _ := Ideal.Quotient.field (span {ϖ})
  have : CharP (OE E ⧸ span {ϖ}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    exact u_dvd_p hϖ)
  have hk : ∀ (φ : SpecialFibreComponents E) (a : OE E), a ∈ span {ϖ} → φ.toRingHom a = 0 := fun φ a ha =>
    J_small φ ((u_dvd hϖ a).1 (mem_span_singleton.1 ha))
  let j : SpecialFibreComponents E → (OE E ⧸ span {ϖ}) →+* Cfl p := fun φ =>
    (algebraMap (Fl p) (Cfl p)).comp (Ideal.Quotient.lift _ φ.toRingHom (hk φ))
  obtain ⟨i, hi⟩ := hom_pow (p := p) (j ψ) (j ψ')
  refine ⟨i, fun a => IsFractionRing.injective (Fl p) (Cfl p) ?_⟩
  simpa [j] using hi (Ideal.Quotient.mk _ a)

theorem one_cycle {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ψ ψ' : SpecialFibreComponents E) : ∃ k, frobeniusInvComponent^[k] ψ = ψ' := by
  obtain ⟨i, hi⟩ := trans_pow ψ ψ'
  have inj : Function.Injective fun x : Fl p => x ^ p ^ i := fun x y h =>
    iterateFrobenius_inj (Fl p) p i (by simpa [iterateFrobenius_def] using h)
  have h : frobeniusInvComponent^[i] ψ' = ψ := AlgHom.ext fun a => inj (by
    simpa [iter_pow] using (iter_pow i ψ' a).trans (hi a))
  have hb : Function.Bijective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E) := ⟨prev_inj, Finite.surjective_of_injective prev_inj⟩
  let e : Equiv.Perm (SpecialFibreComponents E) := Equiv.ofBijective frobeniusInvComponent hb
  have hn : 0 < orderOf e := orderOf_pos e
  obtain ⟨m, hm⟩ : ∃ m, orderOf e = m + 1 := ⟨orderOf e - 1, by omega⟩
  have hid : frobeniusInvComponent^[m + 1] = (id : SpecialFibreComponents E → SpecialFibreComponents E) := by
    have h1 : ⇑(e ^ (m + 1)) = (e : SpecialFibreComponents E → SpecialFibreComponents E)^[m + 1] := Equiv.Perm.iterate_eq_pow e (m + 1) |>.symm
    rw [← hm, pow_orderOf_eq_one] at h1
    rw [hm] at h1
    exact h1.symm
  refine ⟨m * i, ?_⟩
  rw [← h, ← Function.iterate_add_apply, ← Nat.succ_mul, Function.iterate_mul, hid]
  simp

theorem zeta_norm {ζ : Qp p} (h : ζ ^ p - ζ - 1 = 0) : ‖ζ‖ ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  have e : ζ ^ p = ζ + 1 := by linear_combination h
  have h1 : ‖ζ ^ p‖ ≤ max ‖ζ‖ ‖(1 : Qp p)‖ := by
    rw [e]; exact IsUltrametricDist.norm_add_le_max _ _
  rw [norm_pow, norm_one, max_eq_left hc.le] at h1
  have h2 : ‖ζ‖ ^ 1 < ‖ζ‖ ^ p := pow_lt_pow_right₀ hc (Fact.out : p.Prime).one_lt
  rw [pow_one] at h2
  linarith

theorem zeta_ex : ∃ ζ : Qp p, ζ ^ p - ζ - 1 = 0 := by
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hd : (X ^ p - X - C 1 : (Qp p)[X]).degree ≠ 0 := by
    have : (X ^ p - X - C 1 : (Qp p)[X]).natDegree = p := by
      rw [natDegree_sub_C]; exact FiniteField.X_pow_card_sub_X_natDegree_eq _ h1
    intro h
    have h2 : (X ^ p - X - C 1 : (Qp p)[X]).natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.2 h.le
    omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨ζ, by simpa [IsRoot] using hζ⟩

theorem no_fix {E : PadicCoeffField p} {ζ : Qp p} (hE : ζ ∈ E) (h : ζ ^ p - ζ - 1 = 0) (ψ : SpecialFibreComponents E) : frobeniusInvComponent ψ ≠ ψ := by
  intro hψ
  let z : OE E := ⟨ζ, hE, zeta_norm h⟩
  have hz : z ^ p - z - 1 = 0 := Subtype.ext (by simpa [z] using h)
  have h1 := congrArg ψ hz
  have h2 := prev_pow ψ z
  rw [hψ] at h2
  rw [map_sub, map_sub, map_pow, h2, map_one, map_zero, sub_self, zero_sub] at h1
  exact one_ne_zero (neg_eq_zero.1 h1)

theorem big_field (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) : ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧
    (∀ (σ : Sg E) (g : Γ p), (∀ a : E, g (σ a) = σ a) → g ∈ H) ∧ ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ := by
  obtain ⟨K, hK, hKH⟩ := (PadicHodge.trans p).fixed H hH
  obtain ⟨ζ, hζ⟩ := zeta_ex (p := p)
  let L : PadicCoeffField p := K ⊔ IntermediateField.adjoin ℚ_[p] {ζ}
  have hi : IsIntegral ℚ_[p] ζ := Algebra.IsIntegral.isIntegral ζ
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hi
  have hL : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_sup _ _
  let E : PadicCoeffField p := IntermediateField.normalClosure ℚ_[p] L (Qp p)
  have hLE : L ≤ E := IntermediateField.le_normalClosure L
  have hN : Normal ℚ_[p] E := inferInstance
  refine ⟨E, inferInstance, fun σ g hg => ?_, no_fix (hLE (le_sup_right (a := K)
    (IntermediateField.mem_adjoin_simple_self _ ζ))) hζ⟩
  rw [← hKH]
  rintro ⟨a, ha⟩
  have hr := IntermediateField.normal_iff_forall_fieldRange_eq.1 hN σ
  have haE : a ∈ E := hLE (le_sup_left (a := K) ha)
  rw [← hr] at haE
  obtain ⟨b, rfl⟩ := haE
  exact hg b
end
end FrobeniusOnEmbeddings

theorem cyc_thm (p : ℕ) [Fact p.Prime] : Cyc p :=
  ⟨fun _ _ => ⟨FrobeniusOnEmbeddings.prev_inj, FrobeniusOnEmbeddings.one_cycle⟩, FrobeniusOnEmbeddings.big_field⟩
end PhiModuleTheory.P
end
