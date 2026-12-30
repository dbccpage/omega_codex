import Gln.Results.AllFields.SatoTateIndependence.FrobeniusClasses

set_option autoImplicit false

noncomputable section

open Function Matrix
open GeneralLinearForms.Unique (Cpt IsUnitaryRepCharacter IsCharacterOn₂ Generic IsOpenNormal componentMapKernel isUnitaryCharacter_trace t_small)
open scoped Classical

namespace SectionsAndComplements.Close.Gr.Two.Tied

structure Lin {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (e : G → ℂ) : Prop where
  off : ∀ g ∉ H, e g = 0
  one : e 1 = 1
  mul : ∀ a ∈ H, ∀ b, e (a * b) = e a * e b
  inv : ∀ a, e a⁻¹ = star (e a)
  cont : Continuous e

variable {G T : Type} [Group G] [TopologicalSpace G] [Fintype T] {H : Subgroup G} {e e' : G → ℂ} {y : T → G}

theorem lin_of [IsTopologicalGroup G] (o : IsOpen (H : Set G)) (h : IsCharacterOn₂ H e) (one : e 1 = 1) : Lin H ((H : Set G).indicator e) := by
  refine ⟨fun g m => Set.indicator_of_notMem m _, (Set.indicator_of_mem H.one_mem _).trans one, fun a m b => ?_, fun a => ?_, ?_⟩
  · by_cases n : b ∈ H
    · rw [Set.indicator_of_mem (mul_mem m n), Set.indicator_of_mem m, Set.indicator_of_mem n, GeneralLinearForms.Unique.TwinP.mul h one m n]
    · rw [Set.indicator_of_notMem n, Set.indicator_of_notMem ((H.mul_mem_cancel_left m).not.2 n), mul_zero]
  · by_cases n : a ∈ H
    · rw [Set.indicator_of_mem (inv_mem n), Set.indicator_of_mem n]
      exact IsUnitaryRepCharacter.inv h ⟨a, n⟩
    · rw [Set.indicator_of_notMem n, Set.indicator_of_notMem (inv_mem_iff.not.2 n), star_zero]
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases k : x ∈ H
    · exact ((continuousOn_iff_continuous_domRestrict (f := (H : Set G).indicator e)).2 ((IsUnitaryRepCharacter.continuous h).congr fun z => (Set.indicator_of_mem z.2 e).symm)).continuousAt (o.mem_nhds k)
    · exact (continuousOn_const.congr fun z m => Set.indicator_of_notMem m e).continuousAt ((H.isClosed_of_isOpen o).isOpen_compl.mem_nhds k)

theorem Lin.times (h : Lin H e) (h' : Lin H e') : Lin H fun g => e g * e' g :=
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  ⟨fun g m => by rw [h.off g m, zero_mul], by rw [h.one, h'.one, mul_one], fun a m b => by rw [h.mul a m, h'.mul a m, mul_mul_mul_comm],
    fun a => by rw [h.inv, h'.inv, star_mul'], h.cont.mul h'.cont⟩

theorem Lin.comp {Z : Type} [Group Z] [TopologicalSpace Z] (h : Lin H e) (φ : Z →* G) (c : Continuous φ) {N : Subgroup Z} (m : ∀ z, z ∈ N ↔ φ z ∈ H) : Lin N fun z => e (φ z) :=
  ⟨fun g n => h.off _ ((m g).not.1 n), by rw [map_one, h.one], fun a n b => by rw [map_mul, h.mul _ ((m a).1 n)], fun a => by rw [map_inv, h.inv], h.cont.comp c⟩

theorem Lin.ne (h : Lin H e) {a} (m : a ∈ H) : e a ≠ 0 := left_ne_zero_of_mul_eq_one ((h.mul a m a⁻¹).symm.trans (by rw [mul_inv_cancel, h.one]))

theorem Lin.conj (h : Lin H e) {a} (m : a ∈ H) (b) : e (a⁻¹ * b * a) = e b := by
  by_cases n : b ∈ H
  · rw [h.mul _ (mul_mem (inv_mem m) n), mul_comm, ← h.mul a m, mul_inv_cancel_left]
  · rw [h.off b n, h.off _ fun q => n ((H.mul_mem_cancel_left (inv_mem m)).1 ((H.mul_mem_cancel_right m).1 q))]

theorem Lin.induce [IsTopologicalGroup G] (h : Lin H e) (hy : ∀ g, ∃! t, (y t)⁻¹ * g ∈ H) : IsUnitaryRepCharacter fun g => ∑ t, e ((y t)⁻¹ * g * y t) := by
  let π : G →* Matrix T T ℂ := ⟨⟨fun g => .of fun a b => e ((y a)⁻¹ * g * y b), Matrix.ext fun a b => by
    by_cases q : a = b
    · rw [q, of_apply, one_apply_eq, mul_one, inv_mul_cancel, h.one]
    · rw [of_apply, one_apply_ne q, mul_one]
      exact h.off _ fun m => q ((hy (y b)).unique m (by rw [inv_mul_cancel]; exact one_mem _))⟩, fun g g' => Matrix.ext fun a b => by
    obtain ⟨c, m, u⟩ := hy (g⁻¹ * y a)
    have i (t) : (y a)⁻¹ * g * y t ∈ H ↔ (y t)⁻¹ * (g⁻¹ * y a) ∈ H := by rw [← inv_mem_iff, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
    simp only [mul_apply, of_apply]
    rw [Finset.sum_eq_single c (fun t _ n => by rw [h.off _ fun q => n (u t ((i t).1 q)), zero_mul]) (by simp), ← h.mul _ ((i c).2 m)]
    exact congrArg e (by group)⟩
  exact isUnitaryCharacter_trace π (continuous_matrix fun a b => h.cont.comp ((continuous_const.mul continuous_id).mul continuous_const)) fun g => Matrix.ext fun a b =>
    (h.inv ((y b)⁻¹ * g * y a)).symm.trans (congrArg e (by group))

theorem Lin.eq_of_induce (h : Lin H e) (h' : Lin H e') (hy : ∀ g, ∃! t, (y t)⁻¹ * g ∈ H) (N : Subgroup G) [n : N.Normal] (le : N ≤ H)
    (s : ∀ g, ∑ t, e ((y t)⁻¹ * g * y t) = ∑ t, e' ((y t)⁻¹ * g * y t))
    (ne : ∀ t, y t ∉ H → (¬∀ z ∈ N, e ((y t)⁻¹ * z * y t) = e z) ∧ ¬∀ z ∈ N, e' ((y t)⁻¹ * z * y t) = e z) {g} (m : g ∈ H) : e g = e' g := by
  have mul {f} (q : Lin H f) (t) (a : N) (b) : f ((y t)⁻¹ * (a * b) * y t) = f ((y t)⁻¹ * a * y t) * f ((y t)⁻¹ * b * y t) :=
    (congrArg f (by group)).trans (q.mul _ (le (n.conj_mem' _ a.2 _)) _)
  let θ {f} (q : Lin H f) (t) : N →* ℂ := ⟨⟨fun a => f ((y t)⁻¹ * a * y t), (congrArg f (by simp)).trans q.one⟩, fun a b => mul q t a b⟩
  have val {f} (q : Lin H f) (a : N) : Finsupp.linearCombination ℂ (fun f : N →* ℂ => (f : N → ℂ)) (∑ t, .single (θ q t) (f ((y t)⁻¹ * g * y t))) a = ∑ t, f ((y t)⁻¹ * (a * g) * y t) := by
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [Finsupp.linearCombination_single, mul q, mul_comm]; rfl
  obtain ⟨c, hc, u⟩ := hy 1
  rw [mul_one, inv_mem_iff] at hc
  have out {t} (q : t ≠ c) : y t ∉ H := fun r => q (u t (mul_mem (inv_mem r) (one_mem _)))
  have key := DFunLike.congr_fun (linearIndependent_monoidHom N ℂ (funext fun a => (val h a).trans ((s _).trans (val h' a).symm))) (θ h c)
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_single c (fun t _ q => Finsupp.single_eq_of_ne' fun r => (ne t (out q)).1 fun z k => (DFunLike.congr_fun r ⟨z, k⟩).trans (h.conj hc z)) (by simp),
    Finset.sum_eq_single c (fun t _ q => Finsupp.single_eq_of_ne' fun r => (ne t (out q)).2 fun z k => (DFunLike.congr_fun r ⟨z, k⟩).trans (h.conj hc z)) (by simp),
    Finsupp.single_eq_same, h.conj hc, h'.conj hc, Finsupp.single_apply] at key
  split_ifs at key
  exacts [key, (h.ne m key).elim]

theorem Lin.separate {Γ : Cpt} (gen : Generic Γ) (γ : G →* Γ) (cγ : Continuous γ) {U : Subgroup Γ} (o : IsOpen (U : Set Γ)) (onto : ∀ u ∈ U, ∃ z, γ z = u)
    (h : Lin (U.comap γ) e) (h' : Lin (U.comap γ) e') (hy : ∀ g, ∃! t, (y t)⁻¹ * g ∈ U.comap γ)
    (s : ∀ ψ, Lin U ψ → ∀ g, ∑ t, e ((y t)⁻¹ * g * y t) * ψ (γ ((y t)⁻¹ * g * y t)) = ∑ t, e' ((y t)⁻¹ * g * y t) * ψ (γ ((y t)⁻¹ * g * y t))) {g} (m : γ g ∈ U) : e g = e' g := by
  have := gen.td
  have small {ψ : Γ → ℂ} (q : IsCharacterOn₂ U ψ) : ∃ A, IsOpenNormal A ∧ ∀ a ∈ A, a ∈ U ∧ ψ a = ψ 1 := by
    obtain ⟨d, ρ, q⟩ := q
    obtain ⟨op, ex⟩ := t_small Γ Γ (.id Γ) surjective_id
    obtain ⟨d, π, le⟩ := ex U d ρ o
    refine ⟨componentMapKernel π, ⟨inferInstance, (Set.image_id (componentMapKernel π : Set Γ)) ▸ op d π⟩, fun a k => ?_⟩
    obtain ⟨a, k', rfl⟩ := le k
    exact ⟨a.2, (congrFun q a).symm.trans ((((GeneralLinearForms.Unique.mem_ker_iff_trace_eq_dim ρ a).1 k').trans (GeneralLinearForms.Unique.tr_one ρ).symm).trans (congrFun q 1))⟩
  have inf {A B : Subgroup Γ} (a : IsOpenNormal A) (b : IsOpenNormal B) : IsOpenNormal (A ⊓ B) := ⟨@Subgroup.normal_inf_normal _ _ _ _ a.1 b.1, a.2.inter b.2⟩
  let P (f : G → ℂ) (t) (A : Subgroup Γ) : Prop := ∀ z, γ z ∈ A → f ((y t)⁻¹ * z * y t) = e z
  have pick (f) : ∃ B, IsOpenNormal B ∧ ∀ t A, IsOpenNormal A → P f t A → P f t B := by
    have all (t) : ∃ B, IsOpenNormal B ∧ ∀ A, IsOpenNormal A → P f t A → P f t B := by
      by_cases x : ∃ A, IsOpenNormal A ∧ P f t A
      · exact x.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
      · exact ⟨⊤, ⟨inferInstance, isOpen_univ⟩, fun A a b => (x ⟨A, a, b⟩).elim⟩
    choose B nB p using all
    exact ⟨⨅ t, B t, ⟨Subgroup.normal_iInf_normal fun t => (nB t).1, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun t => (nB t).2⟩,
      fun t A a b z k => p t A a b z (Subgroup.mem_iInf.1 k t)⟩
  obtain ⟨V, nV, le⟩ := small (GeneralLinearForms.Unique.isCh_const_one.isCharacterOn_of_isUnitaryCharacter U)
  obtain ⟨B, b, p⟩ := pick e
  obtain ⟨B', b', p'⟩ := pick e'
  have w := inf nV (inf b b')
  obtain ⟨ψ, q, one, v, vm, neg, pos⟩ := gen.char _ U w fun a k => (le a k.1).1
  obtain ⟨A, a, triv⟩ := small q
  obtain ⟨z, rfl⟩ := onto v (le v vm.1).1
  have l := lin_of o q one
  have l' := l.comp γ cγ (N := U.comap γ) fun _ => Iff.rfl
  have cj (t x) : γ ((y t)⁻¹ * x * y t) = (γ (y t))⁻¹ * γ x * γ (y t) := by rw [map_mul, map_mul, map_inv]
  have no {f t} {C : Subgroup Γ} (out : γ (y t) ∉ U) (zc : γ z ∈ C) (p : ∀ A, IsOpenNormal A → P f t A → P f t C) : ¬∀ x ∈ (V ⊓ (B ⊓ B')).comap γ,
      f ((y t)⁻¹ * x * y t) * (U : Set Γ).indicator ψ (γ ((y t)⁻¹ * x * y t)) = e x * (U : Set Γ).indicator ψ (γ x) := fun r => by
    have r' := r z vm
    rw [p _ (inf w a) (fun x k => ?_) z zc, cj, Set.indicator_of_mem (le _ (nV.1.conj_mem' _ vm.1 _)).1, Set.indicator_of_mem (le _ vm.1).1, neg, pos _ out] at r'
    · exact h.ne (a := z) (le _ vm.1).1 (by linear_combination r' / 2)
    · have r'' := r x k.1
      have k' := triv _ (a.1.conj_mem' _ k.2 (γ (y t)))
      rwa [cj, Set.indicator_of_mem k'.1, Set.indicator_of_mem (triv _ k.2).1, k'.2, (triv _ k.2).2, one, mul_one, mul_one] at r''
  have := w.1
  exact mul_right_cancel₀ (l.ne m) ((h.times l').eq_of_induce (h'.times l') hy ((V ⊓ (B ⊓ B')).comap γ) (fun a k => (le _ k.1).1) (s _ l)
    (fun t out => ⟨no out vm.2.1 (p t), no out vm.2.2 (p' t)⟩) m)

end SectionsAndComplements.Close.Gr.Two.Tied
