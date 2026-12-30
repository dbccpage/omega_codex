import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.GeneratedField

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {L E k R : Type} [CField L] [OpField E] [OpField k] [NRing R]

namespace SubAux

section
open Matrix
variable {P : NSubring R} {a b c : R}

def IsRat (P : NSubring R) (a : R) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U V : Matrix ι ι R) (i j : ι), U * V = 1 ∧ V * U = 1 ∧ (∀ i j, U i j ∈ P) ∧ V i j = a

theorem IsRat.trans {ι : Type} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι R) (h : M * N = 1) (h' : N * M = 1) (r : ∀ i j, IsRat P (M i j)) (i j) :
    IsRat P (N i j) := by
  classical
  obtain ⟨κ, _, _, U, V, B, C, u, u', m, mB, mC, rfl⟩ : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (U V : Matrix κ κ R) (B : Matrix ι κ R)
      (C : Matrix κ ι R), U * V = 1 ∧ V * U = 1 ∧ (∀ i j, U i j ∈ P) ∧ (∀ i j, B i j ∈ P) ∧ (∀ i j, C i j ∈ P) ∧ B * V * C = M := by
    choose κ _ _ U V p q u u' m e using fun p : ι × ι => r p.1 p.2
    refine ⟨Sigma κ, inferInstance, inferInstance, blockDiagonal' U, blockDiagonal' V,
      .of fun i x => if x.2 = p x.1 then if x.1.1 = i then 1 else 0 else 0, .of fun x j => if x.2 = q x.1 then if x.1.2 = j then 1 else 0 else 0,
      ?_, ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, ?_⟩
    iterate 2 simp only [← blockDiagonal'_mul, u, u']; exact blockDiagonal'_one
    iterate 3 simp only [blockDiagonal'_apply, of_apply]; split_ifs <;> simp [m]
    ext i j
    have d x y : blockDiagonal' V ⟨x, p x⟩ ⟨y, q y⟩ = if x = y then M y.1 y.2 else 0 := by
      split_ifs with n
      exacts [by subst n; simp [e], blockDiagonal'_apply_ne _ _ _ n]
    simp only [mul_apply, Fintype.sum_sigma, of_apply, mul_ite (_ = q _), ite_mul (_ = p _), mul_zero, zero_mul, Fintype.sum_ite_eq', d,
      mul_ite (@Eq (ι × ι) _ _)]
    simp [Fintype.sum_prod_type]
  have n : N * B * V * C = 1 := by simpa only [Matrix.mul_assoc] using h'
  have n' : V * C * N * B * V * C = V * C := by simp only [Matrix.mul_assoc] at n ⊢; simp [n]
  refine ⟨κ ⊕ ι, inferInstance, inferInstance, fromBlocks U C (-B) 0, fromBlocks (V - V * C * N * B * V) (-(V * C * N)) (N * B * V) N, .inr i, .inr j,
    ?_, ?_, by simp [m, mB, mC], rfl⟩
  · simp [fromBlocks_multiply, Matrix.mul_sub, ← Matrix.mul_assoc, u, h]
  · simp [fromBlocks_multiply, Matrix.sub_mul, Matrix.mul_assoc _ V U, u', n, n']

theorem IsRat.of_mem (h : a ∈ P) : IsRat P a :=
  ⟨Fin 2, inferInstance, inferInstance, !![1, -a; 0, 1], !![1, a; 0, 1], 0, 1, by simp [one_fin_two], by simp [one_fin_two], by simp [h], rfl⟩

theorem IsRat.mul_sub (h : IsRat P a) (l : IsRat P b) (m : IsRat P c) : IsRat P (a * b - c) :=
  .trans !![1, a, c; 0, 1, b; 0, 0, 1] !![1, -a, a * b - c; 0, 1, -b; 0, 0, 1] (by simp [one_fin_three]) (by simp [one_fin_three]; abel)
    (by simp [Fin.forall_fin_succ, h, l, m, of_mem]) 0 2

theorem IsRat.inv (h : IsRat P a) (e : a * b = 1) (e' : b * a = 1) : IsRat P b :=
  .trans (diagonal fun _ : Unit => a) (diagonal fun _ => b) (by simp [e]) (by simp [e']) (by simpa) () ()

def rat (P : NSubring R) : NSubring R where
  carrier := {a | IsRat P a}
  zero_mem' := .of_mem (zero_mem _)
  one_mem' := .of_mem (one_mem _)
  mul_mem' h l := by simpa using IsRat.mul_sub h l (.of_mem (zero_mem _))
  neg_mem' h := by simpa using IsRat.mul_sub h (.of_mem (zero_mem _)) h
  add_mem' h l := by simpa using IsRat.mul_sub h (.of_mem (one_mem _)) (.mul_sub l (.of_mem (zero_mem _)) l)
  smul_mem' g _ := fun ⟨ι, _, _, U, V, i, j, u, u', m, e⟩ =>
    let φ := (MulSemiringAction.toRingHom 𝔖 R g).mapMatrix (m := ι)
    ⟨ι, _, _, φ U, φ V, i, j, map_mul_eq_one φ u, map_mul_eq_one φ u', fun i j => P.smul_mem' g (m i j), congrArg (g • ·) e⟩

theorem IsRat.exists_block (h : IsRat P a) (c : k →ᵣ R) (l : ∀ x, c x ∈ P) :
    ∃ (e f t : k) (d d' : R), e * e = e ∧ f * f = f ∧ t ≠ 0 ∧ t ⫫ a ∧ d ∈ P ∧ d * d' = 1 ∧ c e * d' * c f = c t * a := by
  obtain ⟨ι, _, _, U, V, i, j, u, -, m, rfl⟩ := h
  have : Nonempty ι := ⟨i⟩
  obtain ⟨e, p, s, n, a⟩ : ∃ e : ι → ι → k, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∑ i, e i i = 1 ∧ e i j ≠ 0 ∧
      ∀ i j k l, e i j ⫫ (U k l, V k l) := by
    obtain ⟨e, p, s, r⟩ := exists_matrix_units k ι
    obtain ⟨g, a⟩ := exists_apart_copy e fun i j => (U i j, V i j)
    exact ⟨g • e, by simp [← smul_mul', p], by simp [← Finset.smul_sum, s], norm_ne_zero_iff.1 (by simp [-norm_eq_zero, r]),
      fun i j k l => ((((a.apply i).apply j).symm.apply k).apply l).symm⟩
  have cu (i j k l) := (c.apart (apart_prod.1 (a i j k l)).1).comm.symm
  have cv (i j k l) := (c.apart (apart_prod.1 (a i j k l)).2).comm.symm
  refine ⟨e i i, e j j, e i j, ∑ i, ∑ j, c (e i j) * U i j, ∑ i, ∑ j, c (e i j) * V i j, by simp [p], by simp [p], n, (apart_prod.1 (a ..)).2,
    sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (l _) (m ..), ?_, ?_⟩
  · calc _ = ∑ i, ∑ j, ∑ l, c (e i l) * (U i j * V j l) := by
          simp only [Finset.sum_mul]; simp only [Finset.mul_sum, (cu ..).mul_mul_mul_comm, ← map_mul c, p]; simp [apply_ite c]
      _ = ∑ i, ∑ l, c (e i l) * (U * V) i l := by simp only [mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = 1 := by simpa [u, one_apply] using congrArg c s
  · simp only [Finset.sum_mul, Finset.mul_sum, ← mul_assoc, (cv ..).right_comm]
    simp only [← map_mul c, p, ite_mul]
    simp [apply_ite c]

theorem IsRat.exists_sum (h : IsRat P a) (c : k →ᵣ R) (l : ∀ x, c x ∈ P) :
    ∃ (n : ℕ) (x y : Fin n → k) (d d' : R), d ∈ P ∧ d * d' = 1 ∧ a = ∑ i, c (x i) * d' * c (y i) := by
  obtain ⟨e, f, t, d, d', -, -, z, p, m, u, q⟩ := h.exists_block c l
  obtain ⟨n, le⟩ := exists_nat_ge (1 / ‖t‖)
  obtain ⟨y, ⟨x, s⟩, p⟩ := p.exists_fresh (exists_comm.1 (exists_compression ((div_le_iff₀ (norm_pos_iff.2 z)).1 le)))
    fun g e y ⟨x, s⟩ => ⟨g • x, by simpa [Finset.smul_sum, e] using congrArg (g • ·) s⟩
  refine ⟨n, (x · * e), (f * y ·), d, d', m, u, ?_⟩
  calc a = c (∑ i, x i * t * y i) * a := by simp [s]
    _ = ∑ i, c (x i) * (c t * a) * c (y i) := by simp [Finset.sum_mul, mul_assoc, (c.apart (p.apply _)).comm.eq]
    _ = _ := by simp [← q, mul_assoc]

end

theorem rank_block {e f d d' : E} (i : e * e = e) (j : f * f = f) (u : d * d' = 1) : ‖e * d' * f‖ + 1 = ‖e‖ + ‖f‖ + ‖(1 - f) * d * (1 - e)‖ := by
  have le {e f d d' : E} (j : f * f = f) (u : d * d' = 1) : ‖f‖ + ‖(1 - f) * d * (1 - e)‖ ≤ ‖1 - e‖ + ‖e * d' * f‖ := by
    obtain ⟨y, q⟩ := OpField.regular (e * d' * f)
    have h := rank_frobenius ((1 - f) * d) (1 - e) (d' * (f - f * y * (e * d' * f)))
    rw [mul_assoc _ (1 - e), show (1 - e) * (d' * (f - f * y * (e * d' * f))) = d' * (f - f * y * (e * d' * f)) by
      linear_combination (norm := noncomm_ring) q, rank_unit_mul (.of_mul_eq_one_right _ u), mul_assoc _ d (d' * _), ← mul_assoc d, u,
      show (1 - f) * (1 * (f - f * y * (e * d' * f))) = 0 by linear_combination (norm := noncomm_ring) j * (y * (e * d' * f) - 1), norm_zero] at h
    linarith [norm_sub_norm_le f (f * y * (e * d' * f)), rank_mul_le_right (f * y) (e * d' * f)]
  have h := le (e := 1 - f) (IsIdempotentElem.one_sub i) (mul_eq_one_symm u)
  simp only [sub_sub_cancel] at h
  linarith [le (e := e) j u, rank_one_sub i]

@[instance_reducible] def pairs : NRing (L × E) where
  smul_one := smul_one
  smul_mul := smul_mul'
  lies := Nominal.lies
  commute h := Prod.ext (apart_prod.1 (prod_apart.1 h).1).1.commute (apart_prod.1 (prod_apart.1 h).2).2.commute

attribute [local instance] pairs

def IsGraph (P : NSubring (L × E)) : Prop := ∀ a ∈ P, ‖a.2‖ = ‖a.1‖

namespace IsGraph
variable {P : NSubring (L × E)} (h : IsGraph P)
include h

theorem exists_lift (j : k →ₒ L) (m : ∀ a, ∃ b, (j a, b) ∈ P) : ∃ φ : k →ᵣ E, ∀ a, (j a, φ a) ∈ P := by
  choose φ m using m
  have e {a} {p : L × E} (l : p ∈ P) (e : j a = p.1) : φ a = p.2 := by simpa [e, sub_eq_zero] using h _ (sub_mem (m a) l)
  exact ⟨⟨.mk' ⟨⟨φ, e (one_mem _) (map_one j)⟩, fun a b => e (mul_mem (m a) (m b)) (map_mul ..)⟩ fun a b => e (add_mem (m a) (m b)) (map_add ..),
    fun g a => e (P.smul_mem' g (m a)) (map_smul ..)⟩, m⟩

theorem rat (m : ∀ a ∈ consts L, ∃ b, (a, b) ∈ P) : IsGraph (rat P) := fun a r => by
  obtain ⟨φ, m⟩ := h.exists_lift (Const.incl L) fun c => m c c.mem
  let c : Const L →ᵣ L × E := ⟨(Const.incl L).toRingHom.prod φ.toRingHom, by simp⟩
  replace m : ∀ a, c a ∈ P := m
  obtain ⟨e, f, t, d, d', i, j, z, p, l, u, q⟩ := IsRat.exists_block r c m
  have r {K : Type} [OpField K] (π : L × E →ᵣ K) : ‖t‖ * ‖π a‖ + 1 = ‖e‖ + ‖f‖ + ‖π ((1 - c f) * d * (1 - c e))‖ := by
    have := rank_block (IsIdempotentElem.map i (π.comp c)) (IsIdempotentElem.map j (π.comp c)) (map_mul_eq_one π u)
    rw [show π.comp c e * π d' * π.comp c f = π.comp c t * π a by simpa using congrArg π q, ((π.comp c).apart (π.apart p.symm).symm).rank_mul] at this
    simp only [(π.comp c).rank_map] at this
    simpa using this
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 z) <| add_right_cancel <| (r ⟨.snd L E, fun _ _ => rfl⟩).trans <|
    (congrArg _ (h _ (mul_mem (mul_mem (sub_mem (one_mem _) (m f)) l) (sub_mem (one_mem _) (m e))))).trans (r ⟨.fst L E, fun _ _ => rfl⟩).symm

theorem exists_closed : ∃ Q : NSubring (L × E), IsGraph Q ∧ P ≤ Q ∧ IsClosed {a | ∃ b, (a, b) ∈ Q} := by
  let Q : NSubring (L × E) := ⟨P.toSubring.topologicalClosure, fun g _ m => map_mem_closure (continuous_const_smul g) m fun _ => P.smul_mem' g⟩
  have q : IsGraph Q := closure_minimal h (isClosed_eq continuous_snd.norm continuous_fst.norm)
  have : CompleteSpace Q := isClosed_closure.completeSpace_coe
  have i : Isometry fun a : Q => a.1.1 := .of_dist_eq fun a b => by
    have := q _ (sub_mem a.2 b.2)
    rw [Subtype.dist_eq, Prod.dist_eq]
    simp_all [dist_eq_norm]
  exact ⟨Q, q, subset_closure, by convert i.isClosedEmbedding.isClosed_range; ext; simp⟩

end IsGraph
end SubAux

namespace ConstSubfield
open SubAux

theorem coe_adjoin_eq_fractions (R : CSubring L) : (adjoin (R : Set L) : Set L) =
    closure {a | ∃ (n : ℕ) (b c : Fin n → L) (d : L), (∀ i, b i ∈ R ∧ c i ∈ R) ∧ d ∈ R ∧ IsUnit d ∧ a = ∑ i, b i * Ring.inverse d * c i} := by
  let Q : CSubring L := ⟨(rat ⟨R.toSubring, R.smul_mem'⟩).toSubring, fun _ m => .of_mem (R.const_mem m), NSubring.smul_mem' _⟩
  have i (a) (m : a ∈ Q) : Ring.inverse a ∈ Q := by
    by_cases u : IsUnit a
    exacts [IsRat.inv m (Ring.mul_inverse_cancel _ u) (Ring.inverse_mul_cancel _ u), by simp [Ring.inverse_non_unit _ u]]
  refine Subset.antisymm (Subset.trans ((adjoin_le (K := close Q i)).2 fun _ m => subset_closure (.of_mem m)) (closure_mono fun a m => ?_))
    (closure_minimal ?_ (isClosed _))
  · obtain ⟨n, x, y, d, d', m, u, e⟩ := IsRat.exists_sum m (Const.incl L).toNHom R.coe_const_mem
    exact ⟨n, (x ·), (y ·), d, by simp, m, .of_mul_eq_one _ u, by rwa [show Ring.inverse d = d' from Ring.inverse_unit (.mkOfMulEqOne _ _ u)]⟩
  · rintro _ ⟨n, b, c, d, h, m, -, rfl⟩
    exact sum_mem fun i _ => mul_mem (mul_mem (subset_adjoin (h i).1) (inverse_mem _ (subset_adjoin m))) (subset_adjoin (h i).2)

attribute [local instance] pairs in
theorem exists_extend {x : R →ᵣ L} (l : ↑(consts L) ⊆ range x) (t : adjoin (range x) = ⊤) (y : R →ᵣ E) (r : ∀ a, ‖y a‖ = ‖x a‖) :
    ∃ φ : L →ₒ E, ∀ a, φ (x a) = y a := by
  let p : R →ᵣ L × E := ⟨x.toRingHom.prod y.toRingHom, by simp⟩
  have h : IsGraph (rat p.range) := .rat (forall_mem_range.2 r) fun a m => let ⟨b, e⟩ := l m; ⟨y b, b, e ▸ rfl⟩
  have m (a) : p a ∈ rat p.range := .of_mem ⟨a, rfl⟩
  let S : CSubring L := ⟨(rat p.range).toSubring.map (.fst L E), fun _ h => let ⟨b, e⟩ := l h; ⟨_, m b, e⟩,
    fun g _ ⟨a, m, e⟩ => ⟨g • a, NSubring.smul_mem' _ g m, e ▸ rfl⟩⟩
  have i : ∀ a ∈ S, Ring.inverse a ∈ S := by
    rintro _ ⟨a, m, rfl⟩
    by_cases u : IsUnit a.1
    swap; · simp [Ring.inverse_non_unit _ u]
    have w : IsUnit a.2 := by rwa [isUnit_iff_rank, h a m, ← isUnit_iff_rank]
    exact ⟨(Ring.inverse a.1, Ring.inverse a.2), IsRat.inv m (Prod.ext (Ring.mul_inverse_cancel _ u) (Ring.mul_inverse_cancel _ w))
      (Prod.ext (Ring.inverse_mul_cancel _ u) (Ring.inverse_mul_cancel _ w)), rfl⟩
  obtain ⟨Q, q, le, c⟩ := h.exists_closed
  obtain ⟨φ, e⟩ := q.exists_lift (.id L) fun a => closure_minimal (s := (S : Set L)) (t := {a | ∃ b, (a, b) ∈ Q})
    (fun _ ⟨a, m, e⟩ => ⟨a.2, e ▸ le m⟩) c
    ((adjoin_le (K := close S i)).2 (range_subset_iff.2 fun a => subset_closure (show x a ∈ S from ⟨_, m a, rfl⟩)) (t.ge mem_top))
  exact ⟨φ.toOpHom, fun a => by simpa [show p a = (x a, y a) from rfl, sub_eq_zero] using q _ (sub_mem (e (x a)) (le (m a)))⟩

end ConstSubfield
end QuaternionForms
