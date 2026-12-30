import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Degree

noncomputable section

namespace SteinbergForms.Deform.Tube

open Submodule MvPolynomial Filter
open scoped Pointwise

theorem exists_relations {P M S : Type} [CommRing P] [IsNoetherianRing P] [AddCommGroup M] [Module P M] [Fintype S] {p : P} (r : IsSMulRegular M p)
    (L : (S → P) →ₗ[P] M) (h : ⊤ ≤ L.range ⊔ p • ⊤) : ∃ (Rel : Type) (_ : Fintype Rel), ∀ D : ℕ, ∃ ψ : Rel → S → P, span P (.range ψ) = (p ^ D • ⊤ : Submodule P M).comap L := by
  classical
  obtain ⟨s, e⟩ := IsNoetherian.noetherian ((p • ⊤ : Submodule P M).comap L)
  refine ⟨s ⊕ S, inferInstance, fun D => ?_⟩
  have (k : s) : ∃ c, L (k - p • c) ∈ (p ^ D • ⊤ : Submodule P M) := by
    obtain ⟨y, E⟩ := mem_smul_top.1 (e.le (subset_span k.2))
    obtain ⟨_, ⟨c, rfl⟩, z, m, rfl⟩ := mem_sup.1 (le_sup_pow_smul h D (mem_top (x := y)))
    exact ⟨c, by simpa [← E] using smul_mem _ p m⟩
  choose c m using this
  let ψ : s ⊕ S → S → P := Sum.elim (fun k => k - p • c k) (p ^ D • Pi.basisFun P S ·)
  have l : span P (.range ψ) ≤ (p ^ D • ⊤ : Submodule P M).comap L := span_le.2 (Set.range_subset_iff.2 (Sum.rec m fun _ => mem_smul_top.2 ⟨_, (map_smul ..).symm⟩))
  have one : (p • ⊤ : Submodule P M).comap L ≤ span P (.range ψ) ⊔ p • ⊤ :=
    e.ge.trans (span_le.2 fun k m => mem_sup.2 ⟨_, subset_span ⟨.inl ⟨k, m⟩, rfl⟩, _, mem_smul_top.2 ⟨_, rfl⟩, sub_add_cancel ..⟩)
  refine ⟨ψ, l.antisymm fun x m => ?_⟩
  have (n) (k : n ≤ D) : ∃ y, x - p ^ n • y ∈ span P (.range ψ) := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n H =>
      obtain ⟨y, H⟩ := H (by omega)
      obtain ⟨z, E⟩ := mem_smul_top.1 (sub_mem m (l H))
      rw [← map_sub, sub_sub_cancel, map_smul, ← pow_mul_pow_sub p k, pow_succ, mul_smul, mul_smul] at E
      obtain ⟨a, m, _, ⟨b, -, rfl⟩, rfl⟩ := mem_sup.1 (one (mem_smul_top.2 ⟨_, r.pow n E⟩))
      exact ⟨b, by convert add_mem H (smul_mem _ (p ^ n) m) using 1; rw [DistribSMul.toLinearMap_apply]; module⟩
  obtain ⟨y, H⟩ := this D le_rfl
  exact (Submodule.sub_mem_iff_left (span P (.range ψ)) (y := p ^ D • y) ((span_le (p := (span P (.range ψ)).comap (DistribSMul.toLinearMap _ _ (p ^ D)))).2
    (Set.range_subset_iff.2 fun j => subset_span ⟨.inr j, rfl⟩) ((Pi.basisFun P S).mem_span y))).1 H

variable [SteinbergRankThree.Datum] {ι α 𝒜 E Row Rel : Type} [Fintype ι] [Fintype α] [Fintype Row] [CommRing 𝒜] [CommRing E] [Algebra 𝒜 E] {T : ι → E} {w : ι → ℝ}

open SteinbergRankThree.Datum (ℓ)

def jetIdeal (T : ι → E) (w : ι → ℝ) (D : ℕ) (t : ℝ) : Ideal E := .span (insert ((ℓ : E) ^ D) (mon T '' {a | t ≤ a.weight w}))

structure Rows (I : α → Ideal E) (f : Row → α → E) (rel : Rel → Row → Row → 𝒜) : Prop where
  onto (g : α → E) : ∃ x : Row → 𝒜, ∀ a, ∑ r, x r • f r a - g a ∈ I a
  ker (x : Row → 𝒜) : (∀ a, ∑ r, x r • f r a ∈ I a) ↔ x ∈ span 𝒜 (.range rel.uncurry)

theorem Rows.exists_lift {I : α → Ideal E} {f} {rel : Rel → Row → Row → 𝒜} (h : Rows I f rel) {W : Type} [AddCommGroup W] [Module 𝒜 W] (y : Row → W)
    (z : ∀ j c, ∑ r, rel j c r • y r = 0) : ∃ Λ : (α → E) →ₗ[𝒜] W, (∀ r, Λ (f r) = y r) ∧ ∀ g : α → E, (∀ a, g a ∈ I a) → Λ g = 0 := by
  classical
  let Z := Submodule.pi .univ fun a => (I a).restrictScalars 𝒜
  let F := Z.mkQ ∘ₗ Fintype.linearCombination 𝒜 f
  have s : Function.Surjective F := Z.mkQ_surjective.forall.2 fun g => (h.onto g).imp fun x m => (Submodule.Quotient.eq _).2 (by simpa [Z, Fintype.linearCombination_apply])
  have l : F.ker ≤ (Fintype.linearCombination 𝒜 y).ker := fun x m => span_le.2 (Set.range_subset_iff.2 fun p => z p.1 p.2) <|
    (h.ker x).1 (by simpa [Z, Fintype.linearCombination_apply] using (Submodule.Quotient.mk_eq_zero _).1 m)
  refine ⟨F.ker.liftQ _ l ∘ₗ (F.quotKerEquivOfSurjective s).symm.1 ∘ₗ Z.mkQ, fun r => ?_, fun g m => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, show Z.mkQ (f r) = F (Pi.single r 1) by simp [F]]; simp
  · simp [(Submodule.Quotient.mk_eq_zero Z).2 fun a _ => m a]

theorem exists_rows [IsNoetherianRing 𝒜] (hw : ∀ i, 0 < w i) (r : IsLeftRegular (ℓ : E)) (b : Finset E)
    (h : ∀ N : AddSubmonoid E, (∀ p : MvPolynomial ι 𝒜, ∀ e ∈ b, aeval T p * e ∈ N) → (∀ g : E, ℓ * g ∈ N) → ∀ g, g ∈ N) {s : ℕ} (l : b.card < s) :
    ∃ (Rel : Type) (_ : Fintype Rel), ∀ (D : ℕ) (t : α → ℝ), ∃ (f : (Σ a, Fin s × low w (t a)) → α → E) (rel : Rel → _ → _ → 𝒜), Rows (fun a => jetIdeal T w D (t a)) f rel := by
  classical
  let P := MvPolynomial ι 𝒜
  let : Algebra P E := (aeval T).toAlgebra
  have sm (p : P) (x : E) : p • x = aeval T p * x := rfl
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := b) (β := Fin s) (by simpa using l.le)
  let L := Fintype.linearCombination P (Function.extend j (↑) (0 : Fin s → E))
  have top : ⊤ ≤ L.range ⊔ (ℓ : P) • ⊤ := fun g _ => h (L.range ⊔ (ℓ : P) • ⊤).toAddSubmonoid
    (fun p e m => mem_sup_left ⟨Pi.single (j ⟨e, m⟩) p, by simp [L, sm, j.injective.extend_apply]⟩)
    (fun g => mem_sup_right (mem_smul_top.2 ⟨g, by simp [sm]⟩)) g
  obtain ⟨Rel, _, H⟩ := exists_relations (p := (ℓ : P)) (fun x y e => r (by simpa [sm] using e)) L top
  refine ⟨Rel, ‹_›, fun D t => ?_⟩
  obtain ⟨ψ, H⟩ := H D
  have : IsScalarTower 𝒜 P E := .of_algHom (aeval T)
  let R := Σ a, Fin s × low w (t a)
  let Z := Submodule.pi .univ fun a => (jetIdeal T w D (t a)).restrictScalars 𝒜
  let G := Z.mkQ ∘ₗ (L.restrictScalars 𝒜).compLeft α
  have zero {c} : G c = 0 ↔ ∀ a, L (c a) ∈ jetIdeal T w D (t a) := (Submodule.Quotient.mk_eq_zero _).trans Set.mem_univ_pi
  let tr : (α → Fin s → P) →ₗ[𝒜] R → 𝒜 := .pi fun r => lcoeff 𝒜 r.2.2.1 ∘ₗ .proj r.2.1 ∘ₗ .proj r.1
  let v (r : R) : α → Fin s → P := Pi.single r.1 (Pi.single r.2.1 (monomial r.2.2.1 1))
  have deep {x t} (m : x ∈ ((ℓ : P) ^ D • ⊤ : Submodule P E)) : x ∈ jetIdeal T w D t := by
    obtain ⟨y, rfl⟩ := mem_smul_top.1 m
    exact Ideal.mul_mem_right _ _ (subset_span (.inl (by simp)))
  have high {d : ι →₀ ℕ} {t} (l : t ≤ d.weight w) (p : P) {e} (m : e ∈ low w t) : (monomial d 1 * p).coeff e = 0 := by
    rw [coeff_monomial_mul', ite_eq_right_iff]; intro k; exfalso
    obtain ⟨e, rfl⟩ := exists_add_of_le k
    rw [mem_low hw, map_add] at m; linarith [weight_nonneg hw e]
  have ker {c} (z : tr c = 0) : G c = 0 := zero.2 fun a => by
    rw [Fintype.linearCombination_apply]; refine sum_mem fun j _ => ?_
    rw [(c a j).as_sum, Finset.sum_smul]
    refine sum_mem fun d m => ?_
    rw [sm, aeval_monomial]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (subset_span (.inr ⟨d, (not_lt (a := d.weight w) (b := t a)).1 fun l => mem_support_iff.1 m ?_, by simp [mon]⟩)))
    exact congrFun z ⟨a, j, d, (mem_low hw).2 l⟩
  have inv (x : R → 𝒜) : tr (∑ r, x r • v r) = x := by
    have (r : R) : tr (v r) = Pi.single r 1 := by
      ext ⟨a, j, d⟩; obtain ⟨b, k, e⟩ := r
      obtain rfl | n := eq_or_ne a b
      · by_cases n : j = k <;> simp [tr, v, Pi.single_apply, n, coeff_monomial, eq_comm (a := d), R]
      · simp [tr, v, n, R]
    simp only [map_sum, map_smul, this, ← Pi.single_smul, smul_eq_mul, mul_one]; exact Finset.univ_sum_single x
  have ev (x : R → 𝒜) (a) : ∑ r, x r • L (v r a) = L ((∑ r, x r • v r) a) := by simp
  refine ⟨fun r a => L (v r a), fun j r => tr (Pi.single r.1 ((monomial r.2.2.1 1 : P) • ψ j)), fun g => ?_, fun x => ?_⟩
  · have (a : α) : ∃ c, L c - g a ∈ jetIdeal T w D (t a) := by
      obtain ⟨_, ⟨c, rfl⟩, z, m, e⟩ := mem_sup.1 (le_sup_pow_smul top D (mem_top (x := g a)))
      exact ⟨c, by simpa [← e] using deep m⟩
    choose c m using this
    refine ⟨tr c, fun a => ?_⟩
    have := add_mem (zero.1 (ker (c := ∑ r, tr c r • v r - c) (by rw [map_sub, inv, sub_self])) a) (m a)
    rwa [Pi.sub_apply, map_sub, sub_add_sub_cancel, ← ev] at this
  set N := span 𝒜 (.range (Function.uncurry fun j (r : R) => tr (Pi.single r.1 ((monomial r.2.2.1 1 : P) • ψ j))))
  refine (forall_congr' fun a => by rw [ev]).trans (b := ∀ a, L ((∑ r, x r • v r) a) ∈ jetIdeal T w D (t a)) ?_
  conv_rhs => rw [← inv x]
  generalize ∑ r, x r • v r = c
  refine ⟨fun m => ?_, fun m => zero.1 ?_⟩
  · rw [← Finset.univ_sum_single c, map_sum]; refine sum_mem fun a _ => ?_
    have (x) (m : x ∈ jetIdeal T w D (t a)) : ∀ y, ∃ c, tr (Pi.single a c) = 0 ∧ y * x - L c ∈ ((ℓ : P) ^ D • ⊤ : Submodule P E) := by
      induction m using span_induction with
      | mem x m =>
        intro y
        obtain rfl | ⟨d, l, rfl⟩ := m
        · exact ⟨0, by simp, mem_smul_top.2 ⟨y, by simp [sm, mul_comm]⟩⟩
        obtain ⟨_, ⟨c, rfl⟩, z, m, rfl⟩ := mem_sup.1 (le_sup_pow_smul top D (mem_top (x := y)))
        refine ⟨(monomial d 1 : P) • c, funext fun ⟨b, j, e⟩ => ?_, by convert smul_mem _ (monomial d 1 : P) m using 1; simp [sm, aeval_monomial, mon]; ring⟩
        obtain rfl | n := eq_or_ne b a
        exacts [by simpa [tr] using high l (c j) e.2, by simp [tr, n]]
      | zero => exact fun _ => ⟨0, by simp⟩
      | add _ _ _ _ h k => exact fun y => let ⟨c, h⟩ := h y; let ⟨d, k⟩ := k y; ⟨c + d, by simp [Pi.single_add, h.1, k.1], by simpa [mul_add, add_sub_add_comm] using add_mem h.2 k.2⟩
      | smul z _ _ h => exact fun y => by simpa [mul_assoc] using h (y * z)
    obtain ⟨d, z, m⟩ := this _ (m a) 1
    obtain ⟨p, e⟩ := (mem_span_range_iff_exists_fun _).1 (H.ge (x := c a - d) (by simpa using m))
    rw [← sub_add_cancel (c a) d, Pi.single_add, map_add, z, add_zero, ← e]
    refine (N.comap (tr ∘ₗ .single 𝒜 _ a)).sum_mem fun j _ => ?_
    rw [(p j).as_sum, Finset.sum_smul]; refine sum_mem fun d _ => ?_
    rw [← mul_one ((p j).coeff d), ← smul_eq_mul, ← smul_monomial, smul_assoc]; refine smul_mem _ _ ?_
    obtain k | k := lt_or_ge (d.weight w) (t a)
    · exact Submodule.mem_comap.2 (Submodule.subset_span ⟨(j, ⟨a, (Fin.mk _ l, ⟨d, (mem_low hw).2 k⟩)⟩), rfl⟩)
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun ⟨b, i, x⟩ => ?_) N.zero_mem)
    obtain rfl | n := eq_or_ne b a
    exacts [by simpa [tr] using high k (ψ j i) x.2, by simp [tr, n]]
  · obtain ⟨d, z : _ = _, e⟩ := (span_le (p := G.ker.map tr)).2 (Set.range_subset_iff.2 fun p => ⟨_, zero.2 fun a => deep (H.le (by
      rw [Pi.single_apply]; split; exacts [smul_mem _ _ (subset_span ⟨_, rfl⟩), zero_mem _])), rfl⟩) m
    simpa [z] using ker (c := c - d) (by simp [e])

end SteinbergForms.Deform.Tube
