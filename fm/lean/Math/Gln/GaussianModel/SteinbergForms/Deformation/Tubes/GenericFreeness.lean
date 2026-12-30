import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.LengthBounds
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.MonomialCount
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.DiscreteValuationRing.Basic

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule MvPolynomial
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise

section

variable {P M : Type*} [CommRing P] [AddCommGroup M] [Module P M] {p f : P} {N : Submodule P M}

theorem mem_smul_top {x : M} : x ∈ p • (⊤ : Submodule P M) ↔ ∃ y, p • y = x := by simp [mem_smul_pointwise_iff_exists]

theorem le_sup_pow_smul {X : Submodule P M} (h : X ≤ N ⊔ p • X) (n : ℕ) : X ≤ N ⊔ p ^ n • X := by
  induction n with
  | zero => simp
  | succ n k =>
    refine k.trans (sup_le le_sup_left ((smul_mono_right _ h).trans ?_))
    rw [smul_sup', pow_succ, mul_smul]; exact sup_le_sup_right (smul_le_self_of_tower ..) _

theorem exists_generic (h : Prime p) (s : Finset M) : ∃ (d : ℕ) (e : Fin d → M), (∀ (c : Fin d → P) (y), ∑ i, c i • e i = p • y → ∀ i, p ∣ c i) ∧
    ∃ f, ¬p ∣ f ∧ ∀ x ∈ s, f • x ∈ span P (.range e) ⊔ p • ⊤ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 0, by simp, 1, h.not_dvd_one, by simp⟩
  | cons x s _ k =>
    obtain ⟨d, e, i, f, n, k⟩ := k
    simp only [Finset.forall_mem_cons]
    by_cases! H : ∀ g : P, g • x ∈ span P (.range e) ⊔ p • ⊤ → p ∣ g
    · refine ⟨d + 1, Fin.cons x e, fun c y E => ?_, f, n, mem_sup_left (smul_mem _ _ (subset_span ⟨0, rfl⟩)),
        fun y m => SetLike.le_def.1 (sup_le_sup_right (span_mono (by simp)) _) (k y m)⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at E
      obtain ⟨g, G⟩ := H (c 0) (eq_sub_of_add_eq E ▸ sub_mem (mem_sup_right (mem_smul_top.2 ⟨y, rfl⟩)) (mem_sup_left ((mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩)))
      exact Fin.cases ⟨g, G⟩ (i _ (y - g • x) (by simp [smul_sub, ← E, G, mul_smul]))
    · obtain ⟨g, a, b⟩ := H
      exact ⟨d, e, i, f * g, h.not_dvd_mul n b, mul_smul f g x ▸ smul_mem _ _ a, fun y m => by rw [mul_comm, mul_smul]; exact smul_mem _ _ (k y m)⟩

theorem exists_kills {s : Finset M} (g : ⊤ ≤ span P s ⊔ N) (h : ∀ x ∈ s, f • x ∈ N ⊔ p • ⊤) : ∃ F, p ∣ F - f ^ s.card ∧ ∀ x, F • x ∈ N := by
  classical
  have e : span P (s.image N.mkQ : Set (M ⧸ N)) = ⊤ := by rw [Finset.coe_image, ← map_span, map_mkQ_eq_top, sup_comm]; exact top_unique g
  have : Module.Finite P (M ⧸ N) := ⟨_, e⟩
  obtain ⟨q, m, d, c, z⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero P (algebraMap P (Module.End P (M ⧸ N)) f) (Ideal.span {p}) <| by
    rw [ideal_span_singleton_smul, LinearMap.range_eq_map]; nth_rw 1 [← e]
    rw [map_span_le, Finset.coe_image, Set.forall_mem_image]
    intro x m
    obtain ⟨a, m, _, ⟨y, -, rfl⟩, e⟩ := mem_sup.1 (h x m)
    exact mem_smul_top.2 ⟨N.mkQ y, by simpa [(Submodule.Quotient.mk_eq_zero _).2 m] using congrArg N.mkQ e⟩
  have l : q.natDegree ≤ s.card := by
    grw [d, ← e, spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _), Set.ncard_coe_finset, Finset.card_image_le]
  refine ⟨f ^ (s.card - q.natDegree) * q.eval f, ?_, fun x => mul_smul _ (q.eval f) x ▸ smul_mem _ _ ((Submodule.Quotient.mk_eq_zero _).1 ?_)⟩
  · rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, one_mul, mul_add, pow_sub_mul_pow _ l, add_sub_cancel_right]
    exact .mul_left (Finset.dvd_sum fun i m => (Ideal.mem_span_singleton.1 (Ideal.pow_le_self (by grind) (c i))).mul_right _) _
  · rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at z; exact congr($z (N.mkQ x))

end

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι : Type} [Fintype ι] {w : ι → ℝ} {t : ℝ} {D : ℕ} {f : MvPolynomial ι 𝕜.int} {π : 𝕜.int}

instance isDiscreteValuationRing : IsDiscreteValuationRing 𝕜.int :=
  ⟨fun e => ell_ne_zero ((mem_bot _).1 (e ▸ (IsLocalRing.mem_maximalIdeal _).2 (not_isUnit_ell (𝕜 := 𝕜))))⟩

variable (𝕜) in
def cutIdeal (w : ι → ℝ) (D : ℕ) (t : ℝ) : Ideal (MvPolynomial ι 𝕜.int) := .span (insert (C ((ℓ : 𝕜.int) ^ D)) ((monomial · 1) '' {a | t ≤ a.weight w}))

theorem monomial_mem_cutIdeal {a : ι →₀ ℕ} {c : 𝕜.int} (h : a.weight w < t → (ℓ : 𝕜.int) ^ D ∣ c) : monomial a c ∈ cutIdeal 𝕜 w D t := by
  obtain l | l := lt_or_ge (a.weight w) t
  · obtain ⟨c, rfl⟩ := h l
    exact C_mul_monomial (R := 𝕜.int) ▸ Ideal.mul_mem_right _ _ (subset_span (.inl rfl))
  · simpa [C_mul_monomial] using Ideal.mul_mem_left (cutIdeal 𝕜 w D t) (C c) (subset_span (.inr ⟨a, l, rfl⟩))

open Classical in
def lowNondivisibleMonomials (w : ι → ℝ) (t : ℝ) (a : ι →₀ ℕ) : Finset (ι →₀ ℕ) := {b ∈ low w t | ¬a ≤ b}

variable (hw : ∀ i, 0 < w i)

include hw

theorem card_boundaryLayer_eq_sub (a) : ((lowNondivisibleMonomials w t a).card : ℝ) = (low w t).card - (low w (t - a.weight w)).card := by
  classical
  have : {b ∈ low w t | a ≤ b} = (low w (t - a.weight w)).map (addLeftEmbedding a) := by
    ext b; simp only [Finset.mem_filter, mem_low hw, le_iff_exists_add, Finset.mem_map, addLeftEmbedding_apply]; grind
  rw [← Finset.card_filter_add_card_filter_not (s := low w t) (a ≤ ·), this]; simp [lowNondivisibleMonomials]

theorem mem_cutIdeal : f ∈ cutIdeal 𝕜 w D t ↔ ∀ a : ι →₀ ℕ, a.weight w < t → (ℓ : 𝕜.int) ^ D ∣ f.coeff a := by
  classical
  refine ⟨fun h => ?_, fun h => f.as_sum ▸ sum_mem fun a _ => monomial_mem_cutIdeal (h a)⟩
  induction h using span_induction with
  | mem x h => obtain rfl | ⟨b, l, rfl⟩ := h <;> intro a k <;> simp only [coeff_C, coeff_monomial] <;> split_ifs <;> first | simp; done | grind
  | zero => simp
  | add _ _ _ _ h k => exact fun a l => by simpa using dvd_add (h a l) (k a l)
  | smul g x _ h =>
    intro a l; rw [smul_eq_mul, coeff_mul]
    exact Finset.dvd_sum fun p m => (h _ (by rw [← show p.1 + p.2 = a by simpa using m, map_add] at l; linarith [weight_nonneg hw p.1])).mul_left _

theorem cutIdeal_length : FiniteMod ⊤ ((cutIdeal 𝕜 w D t).restrictScalars 𝕜.int) ∧ ordLen ⊤ ((cutIdeal 𝕜 w D t).restrictScalars 𝕜.int) = (low w t).card * D := by
  classical
  let c : MvPolynomial ι 𝕜.int →ₗ[𝕜.int] low w t → 𝕜.int := .pi fun a => lcoeff _ a.1
  have e : (cutIdeal 𝕜 w D t).restrictScalars 𝕜.int = (pi .univ fun _ => Ideal.span {(ℓ : 𝕜.int) ^ D}).comap c := by
    ext; simp [mem_cutIdeal hw, c, mem_low hw, Ideal.mem_span_singleton]
  have s : Submodule.map c ⊤ = pi .univ fun _ => ⊤ := by
    rw [pi_top]; exact top_unique fun x _ => ⟨∑ a, monomial a.1 (x a), trivial, by ext1 a; simp [c, coeff_monomial, -Finset.univ_eq_attach]⟩
  exact e ▸ ⟨((thin_map_iff c).1 (s ▸ Thin.pi fun _ => thin_ell_pow 𝕜 D)).fin, by rw [← ordLen_map, s, ordLen_pi fun _ => (thin_ell_pow 𝕜 D).fin]; simp [ordLen_ell_pow]⟩

omit hw in
theorem exists_forall_eq_top_of_cutIdeal_le (i : Irreducible π) (n : ¬C π ∣ f) : ∃ a, ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∀ (t D) (N : Submodule 𝕜.int (MvPolynomial ι 𝕜.int)),
    (∀ b ∈ lowNondivisibleMonomials w t a, monomial b 1 ∈ N) → (∀ g ∈ cutIdeal 𝕜 w D t, g ∈ N) → (∀ g, f * g ∈ N ⊔ π • ⊤) → N = ⊤ := by
  classical
  let := IsWellOrder.linearOrder (WellOrderingRel (α := ι))
  have u {c} : π ∣ c ↔ ¬IsUnit c := by rw [← Ideal.mem_span_singleton, ← i.maximalIdeal_eq]; rfl
  simp only [C_dvd_iff_dvd_coeff, u, not_forall, not_not] at n
  obtain ⟨a, k, min⟩ := Set.exists_min_image {a | IsUnit (f.coeff a)} toLex (f.support.finite_toSet.subset fun a h => mem_support_iff.2 h.ne_zero) n
  refine ⟨a, fun w hw t D N r c m => ?_⟩
  have : ∀ b ∈ low w t, monomial b 1 ∈ N ⊔ π • ⊤ := by
    by_contra! h
    obtain ⟨b, ⟨l, n⟩, max⟩ := Set.exists_max_image {b | b ∈ low w t ∧ monomial b 1 ∉ N ⊔ π • ⊤} toLex ((low w t).finite_toSet.subset fun _ => And.left) h
    obtain ⟨b, rfl⟩ := le_iff_exists_add.1 (by_contra fun h : ¬a ≤ b => n (mem_sup_left (r b (by simp [lowNondivisibleMonomials, l, h]))))
    have s := m (monomial b 1)
    rw [f.as_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ (mem_support_iff.2 k.ne_zero), Submodule.add_mem_iff_left _ (sum_mem fun d h => ?_)] at s
    · exact n ((smul_mem_iff_of_isUnit _ k).1 (by simpa [smul_monomial] using s))
    rw [monomial_mul_monomial, ← smul_eq_mul, ← smul_monomial]
    by_cases v : IsUnit (f.coeff d)
    · refine smul_mem _ _ (by_contra fun n => Finset.ne_of_mem_erase h (toLex.injective (le_antisymm ?_ (min d v))))
      simpa using max (d + b) ⟨by_contra fun h => n (mem_sup_left (c _ (monomial_mem_cutIdeal fun l => (h ((mem_low hw).2 l)).elim))), n⟩
    · obtain ⟨c, e⟩ := u.2 v
      exact mem_sup_right (mem_smul_top.2 ⟨_, by rw [e, mul_smul]⟩)
  have : ⊤ ≤ N ⊔ π • ⊤ := (basisMonomials ι 𝕜.int).span_eq.ge.trans <| span_le.2 <| Set.range_subset_iff.2 fun b =>
    (em _).elim (this b) fun h => mem_sup_left (c _ (monomial_mem_cutIdeal fun l => (h ((mem_low hw).2 l)).elim))
  obtain ⟨n, v, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (pow_ne_zero D ell_ne_zero) i
  refine top_unique ((le_sup_pow_smul this n).trans (sup_le le_rfl ?_))
  rintro _ ⟨g, -, rfl⟩
  exact c _ ((mem_cutIdeal hw).2 fun _ _ => by simp [← e, mul_assoc])

set_option maxHeartbeats 300000 in
omit hw in
theorem exists_rank (M : Type*) [AddCommGroup M] [Module (MvPolynomial ι 𝕜.int) M] [Module 𝕜.int M] [IsScalarTower 𝕜.int (MvPolynomial ι 𝕜.int) M]
    [Module.IsTorsionFree 𝕜.int M] (s : Finset M) (g : ⊤ ≤ span (MvPolynomial ι 𝕜.int) (s : Set M) ⊔ (ℓ : MvPolynomial ι 𝕜.int) • ⊤) :
    ∃ (d : ℕ) (a : ι →₀ ℕ), ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∀ t, ∃ b : Finset M, b.card ≤ (low w t).card * d + (lowNondivisibleMonomials w t a).card * s.card ∧ ∀ D : ℕ,
      span 𝕜.int b ⊔ (cutIdeal 𝕜 w D t • ⊤ : Submodule (MvPolynomial ι 𝕜.int) M).restrictScalars 𝕜.int = ⊤ ∧
      d * ((low w t).card - (lowNondivisibleMonomials w t a).card) * D ≤ ordLen ⊤ ((cutIdeal 𝕜 w D t • ⊤ : Submodule (MvPolynomial ι 𝕜.int) M).restrictScalars 𝕜.int) := by
  classical
  let P := MvPolynomial ι 𝕜.int
  have sm (c : 𝕜.int) (x : M) : (C c : P) • x = c • x := algebraMap_smul P c x
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible 𝕜.int
  have pr : Prime (C π : P) := (prime_C_iff _).2 i.prime
  obtain ⟨d, e, ind, f, n, k⟩ := exists_generic pr s
  let L := Fintype.linearCombination P e
  have inj (n : ℕ) (c y) (h : L c = (C π : P) ^ n • y) (j) : C π ^ n ∣ c j := by
    induction n generalizing c with
    | zero => simp
    | succ n k =>
      rw [pow_succ', mul_smul] at h
      choose c' E using ind c _ h
      obtain rfl : c = (C π : P) • c' := funext E
      rw [map_smul, sm, sm] at h
      exact pow_succ' (C π : P) n ▸ mul_dvd_mul_left _ (k c' (smul_right_injective _ i.ne_zero h))
  obtain ⟨a, r⟩ := exists_forall_eq_top_of_cutIdeal_le i (mt (pr.dvd_of_dvd_pow (n := s.card)) n)
  refine ⟨d, a, fun w hw t => ?_⟩
  let b := (low w t ×ˢ Finset.univ).image (fun p => (monomial p.1 1 : P) • e p.2) ∪ (lowNondivisibleMonomials w t a ×ˢ s).image fun p => (monomial p.1 1 : P) • p.2
  refine ⟨b, by grw [Finset.card_union_le, Finset.card_image_le, Finset.card_image_le]; simp, fun D => ?_⟩
  set I := cutIdeal 𝕜 w D t
  obtain ⟨n, v⟩ := IsDiscreteValuationRing.associated_pow_irreducible (pow_ne_zero D ell_ne_zero) i
  have mI : C ((ℓ : 𝕜.int) ^ D) ∈ I := subset_span (.inl rfl)
  replace v : Associated (C ((ℓ : 𝕜.int) ^ D) : P) (C π ^ n) := by rw [← map_pow]; exact v.map (C : 𝕜.int →+* P)
  have mem_I {c : P} (m : c ∈ I) (x : M) : c • x ∈ (I • ⊤ : Submodule P M).restrictScalars 𝕜.int := (restrictScalars_mem ..).2 (smul_mem_smul m mem_top)
  have nI : C π ^ n ∈ I := I.mem_of_dvd v.dvd mI
  have le : (C π : P) ^ n • ⊤ ≤ (I • ⊤ : Submodule P M) := by rintro _ ⟨x, m, rfl⟩; exact smul_mem_smul nI m
  replace g : ⊤ ≤ span P (s : Set M) ⊔ (C π : P) ^ n • ⊤ := by
    obtain ⟨c, e⟩ := v.symm.dvd
    rw [map_pow, map_natCast] at e
    refine (le_sup_pow_smul g D).trans (sup_le_sup_left ?_ _)
    rw [e, mul_smul]; exact smul_mono_right _ le_top
  obtain ⟨F, ⟨G, FG⟩, kill⟩ := exists_kills (p := (C π : P)) (f := f) (N := span P (.range e) ⊔ (C π : P) ^ n • ⊤) (g.trans (sup_le_sup_left le_sup_right _))
    fun x m => SetLike.le_def.1 (sup_le_sup_right le_sup_left _) (k x m)
  let R := span 𝕜.int (.range fun b : lowNondivisibleMonomials w t a => (monomial b.1 1 : P))
  have top : R ⊔ (Submodule.map (LinearMap.mulLeft 𝕜.int F) ⊤ ⊔ I.restrictScalars 𝕜.int) = ⊤ :=
    r w hw t D _ (fun b m => mem_sup_left (subset_span ⟨⟨b, m⟩, rfl⟩)) (fun _ m => mem_sup_right (mem_sup_right m)) fun g =>
      mem_sup.2 ⟨F * g, mem_sup_right (mem_sup_left ⟨g, trivial, rfl⟩), _, mem_smul_top.2 ⟨-G * g, rfl⟩, by rw [smul_eq_C_mul]; linear_combination g * FG⟩
  have gen : span 𝕜.int b ⊔ (I • ⊤ : Submodule P M).restrictScalars 𝕜.int = ⊤ := by
    set N := span 𝕜.int b ⊔ (I • ⊤ : Submodule P M).restrictScalars 𝕜.int
    have IN {c : P} (m : c ∈ I) (x : M) : c • x ∈ N := mem_sup_right (mem_I m x)
    have A {x} (m : x ∈ span P (.range e)) : x ∈ N := by
      obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 m
      refine sum_mem fun j _ => ?_
      rw [(c j).as_sum, Finset.sum_smul]; refine sum_mem fun a _ => ?_
      by_cases l : a.weight w < t
      · rw [← mul_one ((c j).coeff a), ← C_mul_monomial, mul_smul, sm]
        exact mem_sup_left (smul_mem _ _ (subset_span (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(a, j), by simpa [mem_low hw], rfl⟩))))
      · exact IN (monomial_mem_cutIdeal fun h => (l h).elim) _
    refine top_unique fun x _ => ?_
    obtain ⟨x, m, y, k, rfl⟩ := mem_sup.1 (g (x := x) trivial)
    obtain ⟨c, -, rfl⟩ := mem_span_finset.1 m
    refine add_mem (sum_mem fun x m => ?_) (mem_sup_right (le k))
    suffices ⊤ ≤ N.comap ((LinearMap.toSpanSingleton P M x).restrictScalars 𝕜.int) from @this (c x) mem_top
    refine top.ge.trans (sup_le (span_le.2 ?_) (sup_le ?_ ?_))
    · rintro _ ⟨a, rfl⟩; exact mem_sup_left (subset_span (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, x), by simpa, rfl⟩)))
    · rintro _ ⟨c, -, rfl⟩
      obtain ⟨y, p, z, q, e⟩ := mem_sup.1 (kill (c • x))
      change (F * c) • x ∈ N; rw [mul_smul, ← e]; exact add_mem (A p) (mem_sup_right (le q))
    · exact fun c m => IN m x
  refine ⟨gen, ?_⟩
  obtain ⟨fin, len⟩ := cutIdeal_length (𝕜 := 𝕜) (D := D) (t := t) hw
  have A := (thin_finset (D := D) (s := b) (Z := (I • ⊤ : Submodule P M).restrictScalars 𝕜.int) fun x _ => by
    rw [← sm]; exact mem_I mI x).mono' gen.ge le_rfl
  have B := ((thin_span (D := D) (Z := I.restrictScalars 𝕜.int) fun b : lowNondivisibleMonomials w t a => smul_eq_C_mul (monomial b.1 1 : P) _ ▸ I.mul_mem_right _ mI).mono' top.ge le_sup_right).ker
    fin le_top le_top fun x m => I.mul_mem_left F m
  have := (((thin_of_fin A.fin).comap (L.restrictScalars 𝕜.int)).trans ((Thin.pi fun _ : Fin d => B).mono (fun c m j _ => ⟨trivial, ?_⟩) le_rfl)).le
  · rw [comap_top, ← pi_top .univ, ordLen_pi fun _ => fin, len] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_coe] at this; linarith
  have (x) (m : x ∈ (I • ⊤ : Submodule P M)) : ∃ c y, (∀ j, c j ∈ I) ∧ F • x - L c = (C π : P) ^ n • y := by
    refine smul_induction_on m (fun r m x _ => ?_) fun _ _ ⟨c, y, a, b⟩ ⟨c', y', a', b'⟩ =>
      ⟨c + c', y + y', fun j => add_mem (a j) (a' j), by simp only [smul_add, map_add, ← b, ← b']; abel⟩
    obtain ⟨_, p, _, ⟨y, -, rfl⟩, E⟩ := mem_sup.1 (kill x)
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 p
    exact ⟨r • c, r • y, fun j => I.mul_mem_right _ m, by rw [smul_comm F, ← E, map_smul, smul_comm _ r y]; simp [L, Fintype.linearCombination_apply]⟩
  obtain ⟨c', y, p, E⟩ := this (L c) m
  simpa using add_mem (I.mem_of_dvd (inj n (F • c - c') y (by simpa using E) j) nI) (p j)

end SteinbergForms.Deform.Tube
