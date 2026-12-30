import Mathlib

noncomputable section
namespace GaussianFoundations.Lines.Example
open Module Polynomial TensorProduct Set
variable {K V α : Type} [Field K] [AddCommGroup V] [Module K V]

section
variable (e e' : Basis α K V) {S T : Set α} {x y : V}

def sp (S : Set α) : Submodule K V := .span K (e '' S)

theorem mem_basisSpan : x ∈ sp e S ↔ ∀ i ∉ S, e.repr x i = 0 := by rw [sp, e.mem_span_image, Finsupp.support_subset_iff]
theorem self_mem_basisSpan {i} (h : i ∈ S) : e i ∈ sp e S := Submodule.subset_span ⟨i, h, rfl⟩
@[gcongr] theorem basisSpan_mono (h : S ⊆ T) : sp e S ≤ sp e T := Submodule.span_mono (image_mono h)
@[simp] theorem basisSpan_univ : sp e univ = ⊤ := by simp [sp]
@[simp] theorem sp_empty_eq_bot : sp e ∅ = ⊥ := by simp [sp]
theorem basisSpan_union : sp e (S ∪ T) = sp e S ⊔ sp e T := by simp only [sp, image_union, Submodule.span_union]
theorem sp_inter_eq_inf : sp e (S ∩ T) = sp e S ⊓ sp e T := by ext; simp only [Submodule.mem_inf, mem_basisSpan]; grind

theorem finrank_basisSpan (S) : finrank K (sp e S) = S.ncard := by
  rw [sp, image_eq_range]; exact finrank_eq_nat_card_basis (.span (e.linearIndependent.comp _ Subtype.val_injective))

theorem mem_basisSpan_of_add (h : x + y ∈ sp e S) (a : x ∈ sp e T) (b : y ∈ sp e Tᶜ) : x ∈ sp e S := by
  simp only [mem_basisSpan, map_add, Finsupp.add_apply] at *; grind

theorem basisSpan_prod : sp (e.tensorProduct e') (S ×ˢ T) = .map₂ (mk K V V) (sp e S) (sp e' T) := by
  simp only [sp, Submodule.map₂_span_span, image2_image_left, image2_image_right]; simp [← image_prod, Basis.tensorProduct_apply']

theorem sum_mem_basisSpan_prod {P Q : Type} [Fintype P] [Fintype Q] {v : P → V} {w : Q → V} (hv : LinearIndependent K v) (hw : LinearIndependent K w)
    (z : P → Q → K) : ∑ p, ∑ q, z p q • v p ⊗ₜ w q ∈ sp (e.tensorProduct e') (S ×ˢ T) ↔
      (∀ q, ∑ p, z p q • v p ∈ sp e S) ∧ ∀ p, ∑ q, z p q • w q ∈ sp e' T := by
  have zero {P : Type} [Fintype P] {v : P → V} (h : LinearIndependent K v) (e : Basis α K V) (c : P → K) :
      (∀ p, c p = 0) ↔ ∀ i, e.repr (∑ p, c p • v p) i = 0 :=
    ⟨by simp +contextual, fun k => Fintype.linearIndependent_iff.1 h c (e.forall_coord_eq_zero_iff.1 k)⟩
  have a i : (∀ q, e.repr (∑ p, z p q • v p) i = 0) ↔ ∀ j, (e.tensorProduct e').repr (∑ p, ∑ q, z p q • v p ⊗ₜ w q) (i, j) = 0 := by
    rw [zero hw e', Finset.sum_comm]; simp [Finset.mul_sum, mul_comm, mul_left_comm]
  have b j : (∀ p, e'.repr (∑ q, z p q • w q) j = 0) ↔ ∀ i, (e.tensorProduct e').repr (∑ p, ∑ q, z p q • v p ⊗ₜ w q) (i, j) = 0 := by
    rw [zero hv e]; simp [Finset.mul_sum, mul_comm, mul_left_comm]
  simp only [mem_basisSpan, Prod.forall, mem_prod]
  exact ⟨fun h => ⟨fun q i n => (a i).2 (fun j => h i j (n ·.1)) q, fun p j n => (b j).2 (fun i => h i j (n ·.2)) p⟩,
    fun h i j n => (not_and_or.1 n).elim (fun n => (a i).1 (h.1 · i n) j) fun n => (b j).1 (h.2 · j n) i⟩

end

def powers (a : K) : Basis ℕ K K[X] := (basisMonomials K).map (taylorEquiv a).symm.toLinearEquiv

theorem powers_apply (a : K) (i) : powers a i = (X - C a) ^ i := by simp [powers, taylorEquiv, sub_eq_add_neg]
theorem powers_repr (a : K) (f i) : (powers a).repr f i = (taylor a f).coeff i := rfl

theorem sp_powers_Iio_eq_degreeLT (a : K) (n) : sp (powers a) (Iio n) = degreeLT K n := by
  ext f; rw [mem_degreeLT, ← degree_taylor f a, degree_lt_iff_coeff_zero]; simp [mem_basisSpan, powers_repr]

theorem mem_basisSpan_Ici {a : K} {n f} : f ∈ sp (powers a) (Ici n) ↔ (X - C a) ^ n ∣ f := by
  rw [← map_dvd_iff (taylorEquiv a)]; simp [mem_basisSpan, powers_repr, taylorEquiv, X_pow_dvd_iff]

theorem finrank_orders {a b : K} (h : a ≠ b) (t u v : ℕ) :
    finrank K ↥(degreeLT K t ⊓ sp (powers a) (Ici u) ⊓ sp (powers b) (Ici v)) = t - (u + v) := by
  obtain ⟨g, n, d, e⟩ : ∃ g : K[X], g ≠ 0 ∧ g.natDegree = u + v ∧ ∀ f, (X - C a) ^ u ∣ f ∧ (X - C b) ^ v ∣ f ↔ g ∣ f :=
    ⟨(X - C a) ^ u * (X - C b) ^ v, by simp [X_sub_C_ne_zero], by simp [natDegree_mul, X_sub_C_ne_zero], fun f =>
      ⟨fun k => (pairwise_coprime_X_sub_C Function.injective_id h).pow.mul_dvd k.1 k.2, fun k => ⟨dvd_of_mul_right_dvd k, dvd_of_mul_left_dvd k⟩⟩⟩
  have m f : g * f ∈ degreeLT K t ↔ f ∈ degreeLT K (t - (u + v)) := by
    obtain rfl | z := eq_or_ne f 0
    · simp
    · rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt z, ← natDegree_lt_iff_degree_lt (mul_ne_zero n z), natDegree_mul n z]; omega
  suffices degreeLT K t ⊓ sp (powers a) (Ici u) ⊓ sp (powers b) (Ici v) = (degreeLT K (t - (u + v))).map (.mulLeft K g) by
    rw [this, ← (Submodule.equivMapOfInjective (.mulLeft K g) (mul_right_injective₀ n) _).finrank_eq, ← sp_powers_Iio_eq_degreeLT 0, finrank_basisSpan]; simp
  ext f; simp only [Submodule.mem_inf, mem_basisSpan_Ici, and_assoc, e]
  exact ⟨fun ⟨l, q, e⟩ => ⟨q, (m q).1 (e ▸ l), e.symm⟩, fun ⟨q, l, e⟩ => ⟨e ▸ (m q).2 l, q, e.symm⟩⟩

abbrev powers₂ (a b : K) : Basis (ℕ × ℕ) K (K[X] ⊗[K] K[X]) := (powers a).tensorProduct (powers b)

variable {a b : K} {f g : K[X] ⊗[K] K[X]} {c : ℕ}

theorem mul_mem_basisSpan {R S T} (x : f ∈ sp (powers₂ a b) R) (y : g ∈ sp (powers₂ a b) S) (h : ∀ p ∈ R, ∀ q ∈ S, p + q ∈ T) :
    f * g ∈ sp (powers₂ a b) T := by
  refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_)) (Submodule.mul_mem_mul x y)
  rintro _ ⟨_, ⟨p, m, rfl⟩, _, ⟨q, n, rfl⟩, rfl⟩
  exact ⟨_, h p m q n, by simp [Basis.tensorProduct_apply', powers_apply, pow_add]⟩

def IsForm (a b : K) (f : K[X] ⊗[K] K[X]) (c : ℕ) : Prop := f ≠ 0 ∧ f ∈ sp (powers₂ a b) {p | p.1 + p.2 = c}

def multiples (f : K[X] ⊗[K] K[X]) : Submodule K (K[X] ⊗[K] K[X]) := (LinearMap.mulLeft K f).range

def linear (a b : K) : K[X] ⊗[K] K[X] := X ⊗ₜ 1 - a • 1 ⊗ₜ X - b • 1 ⊗ₜ 1

theorem isForm_linear (a b z : K) : IsForm (a * z + b) z (linear a b) 1 := by
  have : linear a b = powers₂ (a * z + b) z (1, 0) - a • powers₂ (a * z + b) z (0, 1) := by
    have (t : K) : C t = t • 1 := by simp [smul_eq_C_mul]
    simp only [linear, Basis.tensorProduct_apply, powers_apply, pow_one, pow_zero, this, sub_tmul, tmul_sub, tmul_smul, ← smul_tmul']
    module
  rw [this]; generalize h : powers₂ (a * z + b) z = e
  exact ⟨fun k => by simpa using congrArg (e.repr · (1, 0)) k, h ▸ sub_mem (self_mem_basisSpan _ rfl) (Submodule.smul_mem _ _ (self_mem_basisSpan _ rfl))⟩

local instance instIsDomainTensorProductPolynomial : IsDomain (K[X] ⊗[K] K[X]) := (polyEquivTensor K K[X]).symm.toMulEquiv.isDomain

theorem ncard_triangle (m : ℕ) : ({p : ℕ × ℕ | p.1 + p.2 < m}.ncard : ℝ) = m * (m + 1) / 2 := by
  have : {p : ℕ × ℕ | p.1 + p.2 < m} = (Finset.range m).biUnion Finset.HasAntidiagonal.antidiagonal := by ext; simp
  rw [this, ncard_coe_finset, Finset.card_biUnion fun _ _ _ _ _ => Finset.disjoint_left.2 (by simp_all)]
  clear this; induction m with
  | zero => simp
  | succ m h => rw [Finset.sum_range_succ, Nat.cast_add, h]; simp; ring

namespace IsForm

theorem pow (h : IsForm a b f 1) (c) : IsForm a b (f ^ c) c := by
  refine ⟨pow_ne_zero _ h.1, ?_⟩
  induction c with
  | zero => simpa [powers_apply, Algebra.TensorProduct.one_def] using self_mem_basisSpan (powers₂ a b) (S := {p | p.1 + p.2 = 0}) (i := (0, 0)) rfl
  | succ c k => rw [pow_succ]; exact mul_mem_basisSpan k h.2 (by simp only [mem_ofPred, Prod.fst_add, Prod.snd_add]; omega)

variable (h : IsForm a b f c) (t : ℕ)
include h

theorem multiples_le : multiples f ≤ sp (powers₂ a b) {p | c ≤ p.1 + p.2} := by
  rintro _ ⟨g, rfl⟩; exact mul_mem_basisSpan (S := univ) h.2 (by simp) (by simp only [mem_ofPred, Prod.fst_add, Prod.snd_add]; omega)

theorem mul_low (m : g ∈ sp (powers₂ a b) {p | p.1 + p.2 < t - c}) : f * g ∈ sp (powers₂ a b) {p | p.1 + p.2 < t} :=
  mul_mem_basisSpan h.2 m (by simp only [mem_ofPred, Prod.fst_add, Prod.snd_add]; omega)

theorem split (g) : ∃ u ∈ sp (powers₂ a b) {p | p.1 + p.2 < t - c}, ∃ v, f * v ∈ sp (powers₂ a b) {p | p.1 + p.2 < t}ᶜ ∧ u + v = g := by
  obtain ⟨u, m, v, n, e⟩ := Submodule.mem_sup.1 ((basisSpan_union (powers₂ a b) (S := {p | p.1 + p.2 < t - c}) (T := {p | p.1 + p.2 < t - c}ᶜ)).le
    (by simp : g ∈ _))
  exact ⟨u, m, v, mul_mem_basisSpan h.2 n (by simp only [mem_ofPred, mem_compl_iff, Prod.fst_add, Prod.snd_add]; omega), e⟩

theorem homogeneous (S) : multiples f ⊓ sp (powers₂ a b) S ≤ multiples f ⊓ sp (powers₂ a b) {p | p.1 + p.2 < t} ⊓ sp (powers₂ a b) S ⊔
    multiples f ⊓ sp (powers₂ a b) {p | p.1 + p.2 < t}ᶜ ⊓ sp (powers₂ a b) S := by
  rintro _ ⟨⟨g, rfl⟩, s⟩
  obtain ⟨u, m, v, n, rfl⟩ := h.split t g
  rw [map_add] at s ⊢
  have k := mem_basisSpan_of_add _ s (h.mul_low t m) n
  exact Submodule.add_mem_sup ⟨⟨⟨u, rfl⟩, h.mul_low t m⟩, k⟩ ⟨⟨⟨v, rfl⟩, n⟩, (Submodule.add_mem_iff_right _ k).1 s⟩

theorem finrank_eq : (finrank K ↥(multiples f ⊓ sp (powers₂ a b) {p | p.1 + p.2 < t}) : ℝ) = (t - c : ℕ) * ((t - c : ℕ) + 1) / 2 := by
  suffices multiples f ⊓ sp (powers₂ a b) {p | p.1 + p.2 < t} = (sp (powers₂ a b) {p | p.1 + p.2 < t - c}).map (.mulLeft K f) by
    rw [this, ← (Submodule.equivMapOfInjective (.mulLeft K f) (mul_right_injective₀ h.1) _).finrank_eq, finrank_basisSpan, ncard_triangle]
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.2 fun u m => ⟨⟨u, rfl⟩, h.mul_low t m⟩)
  rintro _ ⟨⟨g, rfl⟩, s⟩
  obtain ⟨u, m, v, n, rfl⟩ := h.split t g
  rw [map_add] at s ⊢
  have := (sp_inter_eq_inf _).ge ⟨(Submodule.add_mem_iff_right _ (h.mul_low t m)).1 s, n⟩
  rw [inter_compl_self, sp_empty_eq_bot, Submodule.mem_bot] at this
  exact ⟨u, m, by rw [this, add_zero]⟩

end IsForm
end GaussianFoundations.Lines.Example
