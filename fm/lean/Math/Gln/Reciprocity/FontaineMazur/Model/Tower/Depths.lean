import Gln.Reciprocity.FontaineMazur.Model.Tower.Defs
import Gln.Reciprocity.FontaineMazur.Model.Tower.FiniteDepths
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Depth
import Gln.Reciprocity.FontaineMazur.Ground.Limit.DepthExists

noncomputable section

open NumberField IsDedekindDomain Filter Topology ProfileModel
open scoped Nat

namespace FontaineMazurTheory.Model.FieldTower

variable (T : FieldTower) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem mem_primeSupport_natCast {n : ℕ} (ne : n ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ primeSupport (n : 𝓞 K) ↔ 𝔭.residueChar ∣ n := by
  have : 𝔭.asIdeal.ramificationIdx ℤ ≠ 0 := (Ideal.ramificationIdx_pos _ _).ne'
  simp [-Nat.factorization_def, mem_primeSupport, 𝔭.ord_natCast, this, Nat.factorization_eq_zero_iff, 𝔭.residueChar_prime, ne]

theorem mem_primeSupport_factorial {k : ℕ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ primeSupport (k ! : 𝓞 K) ↔ 𝔭.residueChar ≤ k :=
  (mem_primeSupport_natCast k.factorial_ne_zero).trans 𝔭.residueChar_prime.dvd_factorial

def primeWeights (p : ℕ) : T.Weights := fun k 𝔓 => if p.Prime then 𝔓.ord (p : T.F k) * 2 ^ k else 0

theorem primeWeights_nonneg (p : ℕ) (k 𝔓) : 0 ≤ T.primeWeights p k 𝔓 := by
  rw [primeWeights, 𝔓.ord_natCast]
  positivity

theorem primeWeights_eq_zero {p k : ℕ} {𝔓} (ne : HeightOneSpectrum.residueChar 𝔓 ≠ p) :
    T.primeWeights p k 𝔓 = 0 := ite_eq_right_iff.2 fun hp => by
  simp [𝔓.ord_natCast_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq 𝔓.residueChar_prime hp).1 ne)]

theorem total_primeWeights (p : ℕ) :
    ∀ᶠ k in atTop, T.total (T.primeWeights p) k = if p.Prime then Real.log p else 0 := by
  filter_upwards [eventually_ge_atTop p] with k le
  by_cases hp : p.Prime
  · have sum := meanLogAbs_eq_sum_of_subset (u := (p : 𝓞 (T.F k))) fun 𝔓 mem =>
      mem_primeSupport_factorial.2 <|
        (Nat.le_of_dvd hp.pos ((mem_primeSupport_natCast hp.ne_zero).1 mem)).trans le
    simpa [total, primeWeights, hp, ← mul_assoc, ← Finset.sum_mul, HeightOneSpectrum.coe_nnord,
      meanLogAbs_natCast] using sum.symm
  · simp [total, primeWeights, hp]

section

variable (σ : K →+* AlgebraicClosure ℚ) (𝔭 : HeightOneSpectrum (𝓞 K))

open Classical in
def fieldWeights : T.Weights := fun k 𝔓 =>
  if h : ∃ τ, (T.emb k).comp τ = σ then if below h.choose 𝔓 = 𝔭 then ram h.choose 𝔓 * 2 ^ k else 0 else 0

theorem fieldWeights_nonneg (k 𝔓) : 0 ≤ T.fieldWeights σ 𝔭 k 𝔓 := by
  unfold fieldWeights
  split_ifs <;> positivity

open Classical in
variable {σ} in
theorem fieldWeights_eq {k τ} (h : (T.emb k).comp τ = σ) (𝔭 𝔓) :
    T.fieldWeights σ 𝔭 k 𝔓 = if below τ 𝔓 = 𝔭 then (ram τ 𝔓 * 2 ^ k : ℝ) else 0 := by
  have mem : ∃ τ, (T.emb k).comp τ = σ := ⟨τ, h⟩
  rw [fieldWeights, dif_pos mem,
    (RingHom.cancel_left (T.emb k).injective).1 (mem.choose_spec.trans h.symm)]

theorem total_fieldWeights : ∀ᶠ k in atTop, T.total (T.fieldWeights σ 𝔭) k = 𝔭.normalizedLogNorm := by
  filter_upwards [eventually_ge_atTop 𝔭.residueChar, T.eventually_mem σ] with k le ⟨τ, h⟩
  have subset : above τ 𝔭 ⊆ primeSupport (k ! : 𝓞 (T.F k)) := fun 𝔓 mem => by
    obtain rfl := (mem_above τ).1 mem
    let := τ.toAlgebra
    exact mem_primeSupport_factorial.2 ((𝔓.residueChar_under (K := K)).ge.trans le)
  rw [total, div_eq_iff (by positivity), ← sum_ram τ 𝔭, Finset.sum_mul, ← Finset.sum_subset subset]
  · exact Finset.sum_congr rfl fun 𝔓 mem => by
      rw [T.fieldWeights_eq h, if_pos ((mem_above τ).1 mem), mul_assoc]
  · exact fun 𝔓 _ off => by rw [T.fieldWeights_eq h, if_neg (mt (mem_above τ).2 off), mul_zero]

end

structure WeightLimit where
  Λ : DepthSpace
  Rep : T.Weights → Λ → Prop
  exists_rep : ∀ δ, ∃ a, Rep a δ
  rep_add : ∀ {a δ b η}, Rep a δ → Rep b η → Rep (a + b) (δ + η)
  rep_smul : ∀ {a δ} (c : ℝ), Rep a δ → Rep (c • a) (c • δ)
  rep_inf : ∀ {a δ b η}, Rep a δ → Rep b η → Rep (a ⊓ b) (δ ⊓ η)
  tendsto_size : ∀ {a δ}, Rep a δ → Tendsto (T.total a) (hyperfilter ℕ) (𝓝 (size δ))
  eq : ∀ {a δ b η}, Rep a δ → Rep b η → (∀ᶠ k in atTop, ∀ 𝔓, a k 𝔓 = b k 𝔓) → δ = η
  exists_lim : ∀ {a : T.Weights} {r}, (∀ k 𝔓, 0 ≤ a k 𝔓) → (∀ᶠ k in atTop, T.total a k = r) →
    ∃ δ, Rep a δ ∧ 0 ≤ δ ∧ size δ = r

theorem nonempty_weightLimit : Nonempty T.WeightLimit := by
  have nonempty (k) : (primeSupport ((max k 2)! : 𝓞 (T.F k))).Nonempty :=
    (exists_residueChar_eq (T.F k) 2).imp fun 𝔓 h =>
      mem_primeSupport_factorial.2 (h.trans_le (le_max_right ..))
  choose Λ f onto inf sum using fun k =>
    exists_finite_depthSpace (nonempty k) HeightOneSpectrum.normalizedLogNorm_pos
  let c : Scales ℕ := ⟨hyperfilter ℕ, (2 ^ ·), fun _ => by positivity, id, Nat.hyperfilter_le_atTop⟩
  obtain ⟨Λ', ⟨D⟩⟩ := c.exists_depthLimit Λ
  have same (a : T.Weights) : (fun k => size (f k (a k)) / c.factor k) =ᶠ[c.filter] T.total a := by
    filter_upwards [(eventually_ge_atTop 2).filter_mono Nat.hyperfilter_le_atTop] with k le
    rw [sum, max_eq_left le]; rfl
  refine ⟨{ Λ := Λ'
            Rep a := D.Lim fun k => f k (a k)
            exists_rep δ := ?_
            rep_add h h' := (h.add h').congr (.of_forall fun k => (map_add ..).symm)
            rep_smul r h := (h.smul r).congr (.of_forall fun k => (map_smul ..).symm)
            rep_inf h h' := (h.inf h').congr (.of_forall fun k => (inf ..).symm)
            tendsto_size h := h.tendsto_size.congr' (same _)
            eq h h' eq := (h.congr ((eq.filter_mono Nat.hyperfilter_le_atTop).mono
              fun k e => congrArg _ (funext e))).unique h'
            exists_lim {a r} nonneg eq := ?_ }⟩
  · obtain ⟨η, h⟩ := D.exists_family δ
    choose a ha using fun k => onto k (η k)
    exact ⟨a, h.congr (.of_forall fun k => (ha k).symm)⟩
  · have pos : ∀ᶠ k in c.filter, 0 ≤ f k (a k) := .of_forall fun k =>
      (map_zero (f k)).ge.trans (Monotone.of_map_inf (inf k) (nonneg k))
    have tendsto := ((same a).trans (eq.filter_mono Nat.hyperfilter_le_atTop)).tendsto
    have h := D.lim_of_tendsto_size pos tendsto
    exact ⟨_, h, h.nonneg pos, tendsto_nhds_unique h.tendsto_size tendsto⟩

namespace WeightLimit

variable {T} (W : T.WeightLimit)

theorem rep_zero : W.Rep 0 0 := by
  obtain ⟨a, h⟩ := W.exists_rep 0
  simpa using W.rep_smul 0 h

theorem rep_sum {ι : Type} (s : Finset ι) (r : ι → ℝ) {a : ι → T.Weights} {δ : ι → W.Λ}
    (h : ∀ i, W.Rep (a i) (δ i)) : W.Rep (fun k 𝔓 => ∑ i ∈ s, r i * a i k 𝔓) (∑ i ∈ s, r i • δ i) := by
  induction s using Finset.cons_induction with
  | empty => exact W.rep_zero
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact W.rep_add (W.rep_smul _ (h i)) ih

theorem exists_primeDepths : ∃ P : PrimeDepths W.Λ, ∀ p, W.Rep (T.primeWeights p) (P p) := by
  choose δ rep nonneg size using fun p => W.exists_lim (T.primeWeights_nonneg p) (T.total_primeWeights p)
  refine ⟨⟨δ, nonneg, fun hp => (size _).trans (if_pos hp),
    fun hp => W.eq (rep _) W.rep_zero (.of_forall fun k 𝔓 => if_neg hp),
    fun {p q} ne => W.eq (W.rep_inf (rep p) (rep q)) W.rep_zero (.of_forall fun k 𝔓 => ?_)⟩, rep⟩
  obtain h | h := ne.ne_or_ne 𝔓.residueChar <;>
    simp [T.primeWeights_eq_zero h.symm, primeWeights_nonneg]

theorem exists_fieldDepths {P : PrimeDepths W.Λ} (hP : ∀ p, W.Rep (T.primeWeights p) (P p))
    (σ : K →+* AlgebraicClosure ℚ) : ∃ V : FieldDepths P K, ∀ 𝔭, W.Rep (T.fieldWeights σ 𝔭) (V 𝔭) := by
  classical
  choose δ rep nonneg size using fun 𝔭 =>
    W.exists_lim (T.fieldWeights_nonneg σ 𝔭) (T.total_fieldWeights σ 𝔭)
  refine ⟨⟨δ, nonneg, size, fun {𝔭 𝔮} ne => W.eq (W.rep_inf (rep 𝔭) (rep 𝔮)) W.rep_zero ?_,
    fun {p} hp => W.eq (W.rep_sum _ _ rep) (hP p) ?_⟩, rep⟩ <;>
    filter_upwards [T.eventually_mem σ] with k ⟨τ, h⟩ 𝔓
  · obtain off | off := ne.ne_or_ne (below τ 𝔓) <;>
      simp [(T.fieldWeights_eq h _ _).trans (if_neg off.symm), fieldWeights_nonneg]
  · rw [Finset.sum_eq_single (below τ 𝔓), T.fieldWeights_eq h, if_pos rfl, primeWeights, if_pos hp,
      ← map_natCast τ, ord_map]
    · push_cast; ring
    · exact fun 𝔭 _ off => by rw [T.fieldWeights_eq h, if_neg off.symm, mul_zero]
    · simp +contextual [mem_primeSupport]

theorem eq_sum_above (f : K →+* L) {σ : L →+* AlgebraicClosure ℚ} {𝔭 δ} {η : _ → W.Λ}
    (hδ : W.Rep (T.fieldWeights (σ.comp f) 𝔭) δ) (hη : ∀ 𝔓, W.Rep (T.fieldWeights σ 𝔓) (η 𝔓)) :
    δ = ∑ 𝔓 ∈ above f 𝔭, (ram f 𝔓 : ℝ) • η 𝔓 := by
  classical
  refine W.eq hδ (W.rep_sum _ _ hη) ?_
  filter_upwards [T.eventually_mem σ] with k ⟨τ, h⟩ 𝔓
  have h' : (T.emb k).comp (τ.comp f) = σ.comp f := h ▸ rfl
  simp only [T.fieldWeights_eq h, T.fieldWeights_eq h', below_comp, ram_comp, mul_ite, mul_zero,
    Finset.sum_ite_eq, mem_above]
  split_ifs
  · push_cast; ring
  · rfl

end WeightLimit

theorem nonempty_depths : Nonempty T.Depths := by
  obtain ⟨W⟩ := T.nonempty_weightLimit
  obtain ⟨P, hP⟩ := W.exists_primeDepths
  choose V hV using fun (K : Type) [Field K] [NumberField K] => W.exists_fieldDepths (K := K) hP
  refine ⟨{ W with
    places := ⟨P, V _, fun {K L} _ _ _ _ algebra σ 𝔭 => ?_⟩
    rep_field := fun σ 𝔭 => ⟨_, hV _ σ 𝔭, fun k τ h => T.fieldWeights_eq h 𝔭⟩ }⟩
  obtain ⟨f, rfl⟩ : ∃ f : K →+* L, f.toAlgebra = algebra := ⟨_, toAlgebra_algebraMap⟩
  exact W.eq_sum_above f (hV _ _ 𝔭) (hV _ σ)

end FontaineMazurTheory.Model.FieldTower
