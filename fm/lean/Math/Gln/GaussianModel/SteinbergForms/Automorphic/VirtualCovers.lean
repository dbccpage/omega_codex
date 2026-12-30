import Gln.GaussianModel.SteinbergForms.Statement.Covers
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations

noncomputable section
namespace SteinbergForms.Analysis
open Filter Finset GaussianFoundations LanglandsGroupTheory LanglandsGroupTheory.Statement MvPolynomial
open GaussianFoundations.Ideles (Place)
open LanglandsGroupTheory.Forms (powerSum)

section
variable {d : ℕ} {A : Subalgebra ℂ (MvPolynomial (Fin d) ℂ)}

theorem esymm_mem (h : ∀ j : ℕ+, psum _ ℂ j ∈ A) (j) : esymm _ ℂ j ∈ A := by
  induction j using Nat.strong_induction_on with | _ j ih
  obtain rfl | p := j.eq_zero_or_pos; simp
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero (R := ℂ).2 p.ne') (esymm ..), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum]
  have sign := pow_mem (neg_mem A.one_mem)
  refine A.smul_mem (mul_mem (sign _) (sum_mem fun a m => ?_)) _
  rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at m
  exact mul_mem (mul_mem (sign _) (ih _ m.2)) (h ⟨a.2, by omega⟩)

theorem symmetric_mem (h : ∀ j, esymm _ ℂ j ∈ A) {P} (s : IsSymmetric P) : P ∈ A := by
  obtain ⟨Q, e⟩ := esymmAlgHom_surjective ℂ le_rfl ⟨P, s⟩
  rw [show P = _ from congrArg Subtype.val e.symm, esymmAlgHom_apply]
  exact Algebra.adjoin_le (Set.range_subset_iff.2 fun _ => h _) ((Algebra.adjoin_range_eq_range_aeval ..).ge ⟨Q, rfl⟩)

end

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {α β : Place F → Multiset ℂ} {g h : Place F → ℕ+ → ℂ}

def sums (α : Place F → Multiset ℂ) (v : Place F) (k : ℕ+) : ℂ := powerSum (α v) k

def IsUnitary (α : Place F → Multiset ℂ) : Prop := ∃ d, ∀ᶠ v in cofinite, (α v).card = d ∧ ∀ z ∈ α v, ‖z‖ = 1

theorem sums_tensor : sums (fun v => tensor (α v) (β v)) = sums α * sums β := by
  ext v k
  simp [sums, powerSum, tensor, SProd.sprod, Multiset.product, Multiset.map_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem IsUnitary.sums_dual (h : IsUnitary α) : star (sums α) =ᶠ[cofinite] sums fun v => (α v).map (·⁻¹) :=
  h.choose_spec.mono fun v e => funext fun k => (map_multiset_sum (starRingEnd ℂ) _).trans <| by
    simp only [sums, powerSum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z m => by simp [Complex.inv_eq_conj (e.2 z m), -inv_pow])

theorem IsUnitary.exists_hom (h : IsUnitary α) : ∃ (d : ℕ) (e : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Place F → ℕ+ → ℂ),
    (∀ j : ℕ+, (fun v k => sums α v (k * j)) =ᶠ[cofinite] e (psum _ _ j)) ∧
    (∀ m, (IsUnitary fun v => exterior m (α v)) ∧ e (esymm _ _ m) =ᶠ[cofinite] sums fun v => exterior m (α v)) ∧
    ∀ m, (IsUnitary fun v => symmetric m (α v)) ∧ e (hsymm _ _ m) =ᶠ[cofinite] sums fun v => symmetric m (α v) := by
  obtain ⟨d, h⟩ := h
  obtain ⟨x, e⟩ := (Filter.skolem (P := fun v (x : Fin d → ℂ) => α v = univ.val.map x ∧ ∀ i, ‖x i‖ = 1)).1 <| h.mono fun v => by
    generalize α v = a
    obtain ⟨l⟩ := a
    rintro ⟨rfl, e⟩
    exact ⟨l.get, ((Fin.univ_val_map l.get).trans (congrArg _ l.ofFn_get)).symm, fun i => e _ (l.get_mem i)⟩
  refine ⟨d, aeval fun i v k => x v i ^ (k : ℕ), fun j => e.mono fun v e => ?_, fun m => ⟨⟨d.choose m, h.mono fun v e => ?_⟩, e.mono fun v e => ?_⟩,
    fun m => ⟨⟨Fintype.card (Sym (Fin d) m), e.mono fun v e => ?_⟩, e.mono fun v e => ?_⟩⟩
  · ext; simp [sums, powerSum, e.1, psum, pow_mul, -Fin.univ_val_map]
  · exact ⟨by simp [exterior, e.1], Multiset.forall_mem_map_iff.2 fun s m =>
      s.prod_induction (‖·‖ = 1) (by simp +contextual) norm_one fun z k => e.2 z (Multiset.mem_of_le (Multiset.mem_powersetCard.1 m).1 k)⟩
  · ext; simp [sums, powerSum, e.1, esymm, exterior, Multiset.powersetCard_map, ← map_val_val_powersetCard, prod_pow, -Fin.univ_val_map]
  · simp only [e.1, Forms.symmetric_map]
    exact ⟨Multiset.card_map .., Multiset.forall_mem_map_iff.2 fun s _ =>
      Multiset.prod_induction (‖·‖ = 1) _ (by simp +contextual) norm_one (Multiset.forall_mem_map_iff.2 fun i _ => e.2 i)⟩
  · ext; simp [sums, powerSum, e.1, hsymm, Forms.symmetric_map, map_multiset_prod, Pi.multiset_prod_apply, Multiset.prod_map_pow, -Fin.univ_val_map]

variable (F Θ) in
def covers : Set (Place F → ℕ+ → ℂ) := {g | ∃ β, Represents Θ β ∧ g =ᶠ[cofinite] sums β}

variable (Θ) in
structure Virtual (α : Place F → Multiset ℂ) : Prop where
  one : Represents Θ fun _ : Place F => {1}
  unitary : IsUnitary α
  mem : sums α ∈ Algebra.adjoin ℂ (covers F Θ)

theorem Virtual.congr_mem (a : Virtual Θ α) (m : g ∈ Algebra.adjoin ℂ (covers F Θ)) (e : g =ᶠ[cofinite] h) : h ∈ Algebra.adjoin ℂ (covers F Θ) := by
  simpa using add_mem m (sub_mem (Algebra.subset_adjoin (a := h - g + 1) ⟨_, a.one, e.mono fun v e => by ext; simp [e, sums, powerSum]⟩) (one_mem _))

variable [Integers.Large L]

theorem isUnitary_of_represents (h : Represents Θ α) : IsUnitary α :=
  have ⟨_, _, Λ, h⟩ := h
  have ⟨_, s, e⟩ := Forms.represents_iff.1 h
  s.card.imp fun _ c => (e.and Λ.eventually_exists).mono fun _ ⟨e, u, frob⟩ => e u frob ▸ ⟨c u, fun _ => s.norm_eq⟩

theorem Virtual.of_represents (one : Represents Θ fun _ : Place F => {1}) (h : Represents Θ α) : Virtual Θ α :=
  ⟨one, isUnitary_of_represents h, Algebra.subset_adjoin ⟨α, h, .rfl⟩⟩

namespace Virtual
variable (a : Virtual Θ α)
include a

theorem add (b : Virtual Θ β) : Virtual Θ fun v => α v + β v :=
  have ⟨d, h⟩ := a.unitary; have ⟨e, k⟩ := b.unitary
  ⟨a.one, ⟨d + e, (h.and k).mono fun v e => by simpa [e.1.1, e.2.1, or_imp, forall_and] using ⟨e.1.2, e.2.2⟩⟩, by convert add_mem a.mem b.mem; ext; exact Forms.powerSum_add ..⟩

protected theorem tensor (b : Virtual Θ β) : Virtual Θ fun v => tensor (α v) (β v) :=
  have ⟨d, h⟩ := a.unitary; have ⟨e, k⟩ := b.unitary
  ⟨a.one, ⟨d * e, (h.and k).mono fun v e => ⟨by simp [tensor, e.1.1, e.2.1], Multiset.forall_mem_map_iff.2 fun z m => by
    rw [Multiset.mem_product] at m; simp [e.1.2 _ m.1, e.2.2 _ m.2]⟩⟩, sums_tensor (α := α) ▸ mul_mem a.mem b.mem⟩

theorem dual : Virtual Θ fun v => (α v).map (·⁻¹) := by
  refine ⟨a.one, a.unitary.imp fun d h => h.mono fun v e => ⟨by simp [e.1], Multiset.forall_mem_map_iff.2 (by simpa using e.2)⟩, a.congr_mem ?_ a.unitary.sums_dual⟩
  refine Algebra.adjoin_le (S := star (Algebra.adjoin ℂ (covers F Θ))) ?_ a.mem
  exact fun g ⟨β, r, e⟩ => Algebra.subset_adjoin ⟨_, r.dual, (e.fun_comp star).trans (isUnitary_of_represents r).sums_dual⟩

theorem adams (j : ℕ+) : (fun v k => sums α v (k * j)) ∈ Algebra.adjoin ℂ (covers F Θ) := by
  refine Algebra.adjoin_induction (p := fun g _ => (fun v k => g v (k * j)) ∈ Algebra.adjoin ℂ (covers F Θ)) ?_ (Subalgebra.algebraMap_mem _)
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) a.mem
  rintro g ⟨β, r, same⟩
  obtain ⟨d, e, sum, ext, -⟩ := (isUnitary_of_represents r).exists_hom
  exact a.congr_mem (symmetric_mem (A := (Algebra.adjoin ℂ (covers F Θ)).comap e) (fun m => Algebra.subset_adjoin ⟨_, r.exterior m, (ext m).2⟩) (psum_isSymmetric _ _ j))
    ((sum j).symm.trans (same.mono fun _ e => by simp only [e]))

theorem powers (m) : (Virtual Θ fun v => exterior m (α v)) ∧ Virtual Θ fun v => symmetric m (α v) :=
  have ⟨_, e, sum, alt, sym⟩ := a.unitary.exists_hom
  have k := esymm_mem (A := (Algebra.adjoin ℂ (covers F Θ)).comap e) fun j => a.congr_mem (a.adams j) (sum j)
  ⟨⟨a.one, (alt m).1, a.congr_mem (k m) (alt m).2⟩, a.one, (sym m).1, a.congr_mem (symmetric_mem k (hsymm_isSymmetric _ _ m)) (sym m).2⟩

theorem mem_span : sums α ∈ Submodule.span ℂ (covers F Θ) := by
  refine (Algebra.adjoin_eq_span_of_subset ℂ fun g m => Submodule.subset_span ?_).le a.mem
  exact Submonoid.closure_induction (fun _ => id) ⟨_, a.one, .of_forall fun _ => by ext; simp [sums, powerSum]⟩
    (fun _ _ _ _ ⟨_, r, e⟩ ⟨_, s, k⟩ => ⟨_, r.tensor s, (e.mul k).trans (.of_eq sums_tensor.symm)⟩) m

theorem isVirtual : SteinbergForms.Statement.IsVirtual Θ α := by
  obtain ⟨n, c, g, sum⟩ := Submodule.mem_span_set'.1 a.mem_span
  choose β r e using fun i => (g i).2
  refine ⟨n, fun i => (c i).re, β, r, ?_⟩
  filter_upwards [eventually_all.2 e, a.unitary.choose_spec, eventually_all.2 fun i => (isUnitary_of_represents (r i)).choose_spec] with v e u w z
  obtain rfl | ne := eq_or_ne z 0
  · simp [Multiset.count_eq_zero.2 (mt (u.2 0) (by simp)), fun i => Multiset.count_eq_zero.2 (mt ((w i).2 0) (by simp))]
  have poly (P : Polynomial ℂ) : ((α v).map fun z => z * P.eval z).sum = ∑ i, c i * ((β i v).map fun z => z * P.eval z).sum := by
    induction P using Polynomial.induction_on' with
    | add P Q h k => simp [mul_add, h, k, sum_add_distrib]
    | monomial k x =>
      have := congr(x * $sum v k.succPNat).symm
      simpa [e, sums, powerSum, mul_sum, mul_left_comm _ x, Multiset.sum_map_mul_left, pow_succ'] using this
  let T := (α v).toFinset ∪ univ.biUnion fun i => (β i v).toFinset
  obtain ⟨P, n, zero⟩ : ∃ P : Polynomial ℂ, P.eval z ≠ 0 ∧ ∀ y ∈ T, y ≠ z → P.eval y = 0 :=
    ⟨∏ y ∈ T.erase z, (.X - .C y), by simp +contextual [Polynomial.eval_prod, prod_eq_zero_iff, sub_eq_zero]⟩
  have count (s : Multiset ℂ) (m : ∀ y ∈ s, y ∈ T) : (s.map fun z => z * P.eval z).sum = s.count z * (z * P.eval z) :=
    (Multiset.sum_map_eq_nsmul_single z fun y n k => by simp [zero y (m y k) n]).trans (nsmul_eq_mul ..)
  have : (α v).count z = ∑ i, c i * (β i v).count z := mul_right_cancel₀ (mul_ne_zero ne n) <| by
    rw [← count _ (by simp +contextual [T]), poly, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, count _ fun y m => by simpa [T] using .inr ⟨i, m⟩]
  simpa using congr(($this).re)

end Virtual
end SteinbergForms.Analysis
