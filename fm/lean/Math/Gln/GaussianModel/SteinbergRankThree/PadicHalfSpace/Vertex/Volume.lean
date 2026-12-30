import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.NoetherNormalisation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.TensorProduct.Submodule

noncomputable section
namespace SteinbergRankThree.Half.Vertex
open Submodule Module
open Set (range)
open Algebra (adjoin)
open scoped Pointwise

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {U V W : Submodule K A} {x u : Fin 2 → A}

scoped instance instFiniteSubtypeMemSubmoduleHMul_gaussianModel [Module.Finite K U] [Module.Finite K V] : Module.Finite K ↥(U * V) := .of_fg (.mul .of_finite .of_finite)
scoped instance instFiniteSubtypeMemSubmoduleHPowNat [Module.Finite K U] (n : ℕ) : Module.Finite K ↥(U ^ n) := .of_fg (.pow .of_finite n)
scoped instance instFiniteSubtypeMemSubmoduleOfNat : Module.Finite K (1 : Submodule K A) := .of_fg (one_eq_span (R := K) (A := A) ▸ fg_span_singleton _)
scoped instance : Module.Finite K (lin K u) := by rw [lin_two]; infer_instance

theorem finrank_mul_le (U V : Submodule K A) [Module.Finite K U] [Module.Finite K V] : finrank K ↥(U * V) ≤ finrank K U * finrank K V :=
  (LinearMap.finrank_le_finrank_of_surjective (mulMap'_surjective U V)).trans_eq finrank_tensorProduct

theorem finrank_lin_pow (u : Fin 2 → A) (n : ℕ) : 2 * finrank K ↥(lin K u ^ n) ≤ (n + 2) ^ 2 := by
  have o (a : A) : finrank K (K ∙ a) ≤ 1 := (finrank_span_le_card {a}).trans (by simp)
  have z (V : Submodule K A) : finrank K ↥(V ^ 0) ≤ 1 := by rw [pow_zero, one_eq_span]; exact o _
  have k (a : A) (V : Submodule K A) [Module.Finite K V] (n : ℕ) :
      finrank K ↥((K ∙ a ⊔ V) ^ (n + 1)) ≤ finrank K ↥((K ∙ a ⊔ V) ^ n) + finrank K ↥(V ^ (n + 1)) :=
    (finrank_mono (sup_pow_le _ V n)).trans <| (finrank_add_le_finrank_add_finrank ..).trans <|
      Nat.add_le_add_right ((finrank_mul_le ..).trans (mul_le_of_le_one_left' (o a))) _
  have l (n : ℕ) : finrank K ↥((K ∙ u 0 ⊔ K ∙ u 1) ^ n) ≤ n + 1 := by
    induction n with
    | zero => exact z _
    | succ n i => exact (k ..).trans (add_le_add i (by rw [span_pow, Set.singleton_pow]; exact o _))
  rw [lin_two, one_eq_span]
  induction n with
  | zero => exact (Nat.mul_le_mul_left 2 (z _)).trans (by simp)
  | succ n i => linarith [k 1 (K ∙ u 0 ⊔ K ∙ u 1) n, l (n + 1)]

theorem exists_le_of_fg {F : ℕ → Submodule K A} (m : Monotone F) (f : V.FG) (h : ∀ a ∈ V, ∃ n, a ∈ F n) : ∃ n, V ≤ F n := by
  obtain ⟨s, rfl⟩ := f
  choose! n k using h
  exact ⟨s.sup n, span_le.2 fun a l => m (Finset.le_sup l) (k a (subset_span l))⟩

theorem exists_mem_pow (o : 1 ≤ W) {s : Set A} (l : s ⊆ W) {a} (h : a ∈ adjoin K s) : ∃ n : ℕ, a ∈ W ^ n := by
  induction h using Algebra.adjoin_induction with
  | mem a h => exact ⟨1, by simpa using l h⟩
  | algebraMap c => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨m, a⟩, n, b⟩ := And.intro a b
    exact ⟨m + n, add_mem (pow_le_pow_right' o (by omega) a) (pow_le_pow_right' o (by omega) b)⟩
  | mul _ _ _ _ a b =>
    obtain ⟨⟨m, a⟩, n, b⟩ := And.intro a b
    exact ⟨m + n, pow_add W m n ▸ mul_mem_mul a b⟩

variable (K) in
structure Chart (x : Fin 2 → A) : Prop where
  indep : AlgebraicIndependent K x
  frac (a : A) : ∃ q ∈ adjoin K (range x), IsUnit q ∧ q * a ∈ adjoin K (range x)

def vanish (Z : Finset (A →ₐ[K] K)) : Ideal A := ⨅ z ∈ Z, RingHom.ker z

theorem mem_vanish {Z : Finset (A →ₐ[K] K)} {a} : a ∈ vanish Z ↔ ∀ z ∈ Z, z a = 0 := by simp [vanish]

theorem Reduces.grid (h : Reduces (lin K u) W) (w : ∀ a, ∃ n : ℕ, a ∈ W ^ n) {G : Finset K} {g} (c : G.card = g + 1)
    {Z : Finset (A →ₐ[K] K)} (m : ∀ z ∈ Z, ∀ i, z (u i) ∈ G) : ∃ C : ℕ, ∀ (n : ℕ) (a), ∃ b ∈ W ^ ((g + 1) * n + C), a - b ∈ vanish Z ^ n := by
  have o := (one_le_lin u).trans h.1
  let F : Polynomial K := ∏ b ∈ G, (.X - .C b)
  have d : F.natDegree = g + 1 := by simpa [F]
  have r : Reduces (lin K fun i => F.aeval (u i)) (W ^ (g + 1)) := h.power fun i => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (Polynomial.monic_prod_X_sub_C ..).coeff_natDegree, d, one_smul, add_sub_cancel_right]
    exact sum_mem fun j l => smul_mem _ _ (pow_le_pow_right' o (Finset.mem_range_succ_iff.1 l) (pow_mem_pow _ (h.1 (mem_lin u i)) j))
  obtain ⟨C, k⟩ := r.pow
  set V := span K (range fun i => F.aeval (u i))
  have v : V ≤ (vanish Z).restrictScalars K := span_le.2 <| Set.range_subset_iff.2 fun i => mem_vanish.2 fun z l => by
    simpa [F, Finset.prod_eq_zero_iff, sub_eq_zero] using m z l i
  refine ⟨(g + 1) * C, fun n a => ?_⟩
  have l (j) : (1 ⊔ V) ^ (n + j) ≤ (W ^ (g + 1)) ^ n ⊔ (vanish Z ^ n).restrictScalars K := by
    induction j with
    | zero => exact le_sup_of_le_left (pow_le_pow_left' r.1 n)
    | succ j i =>
      refine (sup_pow_le ..).trans (sup_le (by rwa [one_mul]) (le_sup_of_le_right ((pow_le_pow_left' v _).trans ?_)))
      rw [← restrictScalars_pow (Nat.succ_ne_zero _)]; exact Ideal.pow_le_pow_right (I := vanish Z) (Nat.le_add_right n (j + 1))
  obtain ⟨j, e⟩ := w a
  have e := mul_le_mul' (l j) le_rfl (k (n + j) (pow_le_pow_right' (one_le_pow_of_one_le' o _) (by omega) (pow_le_pow_left' (le_self_pow o g.succ_ne_zero) j e)))
  rw [Submodule.sup_mul, ← pow_mul, ← pow_mul, ← pow_add] at e
  obtain ⟨b, p, c, q, rfl⟩ := mem_sup.1 e
  exact ⟨b, p, by rw [add_sub_cancel_left]; exact Submodule.mul_induction_on q (fun _ m _ _ => Ideal.mul_mem_right _ _ m) fun _ _ => add_mem⟩

theorem Chart.exists_fibre [IsAlgClosed K] (h : Chart K x) {p : ℕ} (z : (p : K) = 0) {I : Ideal A} [Algebra.FiniteType K A] {s : Fin 2 → A} {b : Fin 2 → K}
    (m : ∀ i, s i ^ p + x i - algebraMap K A (b i) ∈ I) :
    ∃ (Z : Finset (A →ₐ[K] K)) (t : Finset A), t.card ≤ Z.card ∧ I ≤ vanish Z ∧ ∀ a, ∃ b ∈ span K (t : Set A), a - b ∈ I := by
  classical
  have : Algebra.FormallyUnramified K (A ⧸ I) := by
    let D := (KaehlerDifferential.D K (A ⧸ I)).compAlgebraMap A
    have k := Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (s := range x) <| Set.forall_mem_range.2 fun i => by
      have : D (s i ^ p + x i - algebraMap K A (b i)) = 0 := (congrArg (KaehlerDifferential.D K _) (Ideal.Quotient.eq_zero_iff_mem.2 (m i))).trans (map_zero _)
      simpa [← Nat.cast_smul_eq_nsmul K, z] using this
    refine ⟨(Submodule.subsingleton_iff (A ⧸ I)).1 (subsingleton_of_top_eq_bot ?_)⟩
    rw [← KaehlerDifferential.span_range_derivation, span_eq_bot]
    refine Set.forall_mem_range.2 (Ideal.Quotient.mk_surjective.forall.2 fun a => (?_ : D a = 0))
    obtain ⟨q, l, u, r⟩ := h.frac a
    simpa [k l, u.smul_eq_zero] using k r
  have := Algebra.FormallyEtale.of_formallyUnramified_of_field K (A ⧸ I)
  have := Algebra.FormallyUnramified.finite_of_free K (A ⧸ I)
  have : IsArtinianRing (A ⧸ I) := isArtinian_of_tower K inferInstance
  obtain ⟨ι, _, π, s, k⟩ : ∃ (ι : Type) (_ : Fintype ι) (π : A →ₐ[K] ι → K), Function.Surjective π ∧ ∀ a, π a = 0 ↔ a ∈ I :=
    let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K (A ⧸ I)
    ⟨_, .ofFinite _, e.toAlgHom.comp (Ideal.Quotient.mkₐ K I), e.surjective.comp Ideal.Quotient.mk_surjective, by simp [Ideal.Quotient.eq_zero_iff_mem]⟩
  choose t e using fun i => s (Pi.single i 1)
  refine ⟨.map ⟨fun i => (Pi.evalAlgHom K _ i).comp π, fun i j c => ?_⟩ .univ, .image t .univ, by simpa using Finset.card_image_le (s := .univ) (f := t),
    fun a l => mem_vanish.2 (Finset.forall_mem_map.2 fun i _ => congrFun ((k a).2 l) i),
    fun a => ⟨∑ i, π a i • t i, sum_mem fun i _ => smul_mem _ _ (subset_span (by simp)), (k _).1 ?_⟩⟩
  · simpa [e, Pi.single_apply] using congr($c (t j))
  · ext; simp [e, Pi.single_apply]

variable [IsDomain A]

theorem Chart.trdeg (h : Chart K x) : Algebra.trdeg K A = 2 := by
  have : Algebra.IsAlgebraic (adjoin K (range x)) A := ⟨fun a => by
    obtain ⟨q, l, u, r⟩ := h.frac a
    exact .of_mul u.mem_nonZeroDivisors (isAlgebraic_algebraMap (⟨q, l⟩ : adjoin K _)) (isAlgebraic_algebraMap (⟨_, r⟩ : adjoin K _))⟩
  simpa using (h.indep.isTranscendenceBasis_iff_isAlgebraic.2 this).cardinalMk_eq_trdeg.symm

theorem Reduces.finrank_le (h : Reduces (lin K u) W) (c : Chart K x) [Module.Finite K W] (w : ∀ a, ∃ n : ℕ, a ∈ W ^ n) {b : Fin 2 → K} {t : Finset A}
    (k : ∀ a, ∃ c ∈ span K (t : Set A), a - c ∈ Ideal.span (range fun i => u i - algebraMap K A (b i))) :
    ∃ C : ℕ, ∀ n : ℕ, 2 * finrank K ↥(W ^ n) ≤ t.card * (n + C) ^ 2 := by
  obtain ⟨d, e⟩ := h.pow
  replace e (n) := (pow_le_pow_right' ((one_le_lin u).trans h.1) (Nat.le_add_left n d)).trans (e n)
  let B := adjoin K (range u)
  have l (n : ℕ) : lin K u ^ n ≤ B.toSubmodule := by
    refine n.rec (one_le.2 B.one_mem) fun n i => mul_le.2 fun _ p _ q => B.mul_mem (i p) ?_
    exact lin_le (W := B.toSubmodule) (one_le.2 B.one_mem) (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) q
  have : Module.Finite B A := by
    obtain ⟨s, f⟩ : (W ^ d).FG := .of_finite
    refine ⟨s, eq_top_iff'.2 fun a => (w a).elim fun n m => Submodule.mul_induction_on (e n m) (fun a p _ q => ?_) fun _ _ => add_mem⟩
    exact smul_mem _ (⟨a, l n p⟩ : B) (span_le_restrictScalars K B _ (f ▸ q))
  have i := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K u (by simp [c.trdeg])).1
  let π : B →ₐ[K] K := (MvPolynomial.aeval b).comp i.aevalEquiv.symm.toAlgHom
  obtain ⟨r, o, s⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker π) (N := span B (t : Set A)) this.1 le_rfl fun a _ => by
    obtain ⟨c, p, q⟩ := k a
    obtain ⟨y, q⟩ := Ideal.mem_span_range_iff_exists_fun.1 q
    rw [← add_sub_cancel c a, ← q]
    refine add_mem_sup (span_le_restrictScalars K B _ p) (sum_mem fun j _ => ?_)
    convert smul_mem_smul (I := RingHom.ker π) (r := i.aevalEquiv (.X j - .C (b j))) (by simp [π]) (mem_top (x := y j))
    simp [Subalgebra.smul_def, mul_comm]
  have n : (r : A) ≠ 0 := by rw [Ne, ZeroMemClass.coe_eq_zero]; rintro rfl; simp at o
  have m : Monotone fun n : ℕ => lin K u ^ n * span K (t : Set A) := fun _ _ l => mul_le_mul' (pow_le_pow_right' (one_le_lin u) l) le_rfl
  obtain ⟨C, f⟩ := exists_le_of_fg m (.map (LinearMap.mulLeft K r.1) (N := W ^ d) .of_finite) <| by
    rintro _ ⟨a, -, rfl⟩
    obtain ⟨y, -, q⟩ := mem_span_finset.1 (s ⟨a, trivial, rfl⟩)
    choose j p using fun a => exists_mem_pow (one_le_lin u) (Set.range_subset_iff.2 (mem_lin u)) (y a).2
    exact ⟨t.sup j, Set.mem_of_eq_of_mem q.symm (sum_mem fun a k => m (Finset.le_sup k) (mul_mem_mul (p a) (subset_span k)))⟩
  refine ⟨C + 2, fun j => ?_⟩
  have g : (W ^ j).map (LinearMap.mulLeft K r.1) ≤ lin K u ^ (j + C) * span K (t : Set A) := by
    refine map_le_iff_le_comap.2 ((e j).trans (mul_le.2 fun _ p _ q => ?_))
    rw [mem_comap, LinearMap.mulLeft_apply, mul_left_comm, pow_add, mul_assoc]; exact mul_mem_mul p (f ⟨_, q, rfl⟩)
  have g := (finrank_mono g).trans ((finrank_mul_le ..).trans (Nat.mul_le_mul_left _ (finrank_span_finset_le_card t)))
  rw [← (equivMapOfInjective (LinearMap.mulLeft K r.1) (mul_right_injective₀ n) _).finrank_eq] at g
  linarith [Nat.mul_le_mul_left t.card (finrank_lin_pow (K := K) u (j + C))]

theorem Chart.exists_volume [IsAlgClosed K] (h : Chart K x) {p : ℕ} (z : (p : K) = 0) (t : 2 ≤ p) [Module.Finite K W] (o : 1 ≤ W) (m : ∀ i, x i ∈ W)
    (w : adjoin K (W : Set A) = ⊤) : ∃ e > 0, (∃ C : ℕ, ∀ n : ℕ, 2 * finrank K ↥((W ^ p) ^ n) ≤ e * (n + C) ^ 2) ∧
      ∀ g : ℕ, ∃ Z : Finset (A →ₐ[K] K), e * g ^ 2 ≤ Z.card ∧ ∃ C : ℕ, ∀ (n : ℕ) (a), ∃ b ∈ (W ^ p) ^ (g * n + C), a - b ∈ vanish Z ^ n := by
  classical
  have : Algebra.FiniteType K A := by
    obtain ⟨s, rfl⟩ : W.FG := .of_finite
    exact ⟨s, by rwa [Algebra.adjoin_span] at w⟩
  replace w (a) : ∃ n : ℕ, a ∈ (W ^ p) ^ n := (exists_mem_pow o .rfl (w ▸ Algebra.mem_top)).imp fun n h => pow_le_pow_left' (le_self_pow o (by omega)) n h
  obtain ⟨s, r⟩ := exists_reduces (fun r u k => by simpa [h.trdeg] using k.cardinalMk_le_trdeg) .of_finite o
  replace r : Reduces (lin K fun i => s i ^ p + x i) (W ^ p) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' t
    exact r.power fun i => le_self_pow o q.succ_ne_zero (by simpa using m i)
  choose Z t c v k using fun b : Fin 2 → K => h.exists_fibre z (I := .span (range fun i => s i ^ p + x i - algebraMap K A (b i))) fun i => subset_span ⟨i, rfl⟩
  replace v (b) (z) (l : z ∈ Z b) (i) : z (s i ^ p + x i) = b i := by simpa [sub_eq_zero] using mem_vanish.1 (v b (subset_span ⟨i, rfl⟩)) z l
  obtain ⟨b, l⟩ : ∃ b, ∀ c, (t b).card ≤ (t c).card := ⟨_, fun c => Function.argmin_le (fun b => (t b).card) c⟩
  obtain ⟨C, f⟩ := r.finrank_le h w (k b)
  refine ⟨_, Nat.pos_of_ne_zero fun e => ?_, ⟨C, f⟩, fun g => ?_⟩
  · have : (W ^ p) ^ 0 = ⊥ := finrank_eq_zero.1 (by have := f 0; rw [e] at this; omega)
    simp [one_eq_span] at this
  obtain _ | g := g
  · exact ⟨∅, by simp, 0, fun n a => ⟨0, zero_mem _, by simp [vanish, Ideal.top_pow]⟩⟩
  obtain ⟨G, e⟩ := Infinite.exists_subset_card_eq K (g + 1)
  refine ⟨(Fintype.piFinset fun _ => G).biUnion Z, ?_, r.grid w e fun z l i => ?_⟩
  · rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun z p q => n (funext fun i => (v a z p i).symm.trans (v b z q i))]
    exact le_trans (by simp [e, mul_comm]) (Finset.sum_le_sum fun a _ => (l a).trans (c a))
  · obtain ⟨a, p, q⟩ := Finset.mem_biUnion.1 l
    exact v a z q i ▸ Fintype.mem_piFinset.1 p i

end SteinbergRankThree.Half.Vertex
