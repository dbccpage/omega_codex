import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
section

open MvPowerSeries NormFunctor.FiB NormFunctor.GradedEnumeration

set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.FiD
variable {σ R : Type} [Fintype σ] [CommRing R]

def monCnt (σ : Type) (k : ℕ) : ℕ := Nat.card {m : σ →₀ ℕ // m.degree < k}

theorem fin_mon (k : ℕ) : Finite {m : σ →₀ ℕ // m.degree < k} := by
  have h : {m : σ →₀ ℕ | m.degree < k}.Finite :=
    (Finsupp.finite_of_degree_le (σ := σ) k).subset fun m hm => le_of_lt (show m.degree < k from hm)
  exact h.to_subtype

theorem exists_monomial_enumeration (σ : Type) [Fintype σ] (k : ℕ) : ∃ e : ℕ → σ →₀ ℕ, IsMonomialEnumeration e (monCnt σ k) k := by
  have := fin_mon (σ := σ) k
  let e₀ : {m : σ →₀ ℕ // m.degree < k} ≃ Fin (monCnt σ k) := Finite.equivFin _
  let d : Fin (monCnt σ k) → ℕ := fun i => (e₀.symm i).1.degree
  let s := Tuple.sort d
  have hm : Monotone (d ∘ s) := Tuple.monotone_sort d
  let E : Fin (monCnt σ k) → σ →₀ ℕ := fun i => (e₀.symm (s i)).1
  have hE : ∀ n (h : n < monCnt σ k), (if h : n < monCnt σ k then E ⟨n, h⟩ else 0) = E ⟨n, h⟩ :=
    fun n h => dif_pos h
  refine ⟨fun n => if h : n < monCnt σ k then E ⟨n, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [hE i hi, hE j hj] at h
    have := s.injective (e₀.symm.injective (Subtype.ext h))
    exact congrArg Fin.val this
  · intro i hi
    rw [hE i hi]
    exact (e₀.symm (s ⟨i, hi⟩)).2
  · intro m hm'
    let i := s.symm (e₀ ⟨m, hm'⟩)
    refine ⟨i.1, i.2, ?_⟩
    rw [hE _ i.2]
    show (e₀.symm (s (s.symm (e₀ ⟨m, hm'⟩)))).1 = m
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · intro i hi j hj hij
    rw [hE i hi, hE j hj]
    exact hm (show (⟨i, hi⟩ : Fin (monCnt σ k)) ≤ ⟨j, hj⟩ from hij)

theorem exists_u {e : ℕ → σ →₀ ℕ} {r k : ℕ} (he : IsMonomialEnumeration e r k) (a : R) :
    ∃ u : (MvPowerSeries σ R ⧸ truncationIdeal a σ k) ≃+ (Fin r → R ⧸ Ideal.span {a}),
      ∀ (o : R) x, u (Ideal.Quotient.mk _ (C o) * x) = o • u x := by
  classical
  let T : MvPowerSeries σ R → (Fin r → R ⧸ Ideal.span {a}) := fun f i => Ideal.Quotient.mk _ (coeff (e i) f)
  have hadd : ∀ f g, T (f + g) = T f + T g := fun f g => by
    ext i
    simp [T]
  have hsub : ∀ f g, T (f - g) = T f - T g := fun f g => by
    ext i
    simp [T]
  have hker : ∀ f, T f = 0 ↔ f ∈ truncationIdeal a σ k := fun f => by
    rw [mem_truncationIdeal]
    constructor
    · intro h m hm
      obtain ⟨i, h1, rfl⟩ := he.sur m hm
      have := congrFun h ⟨i, h1⟩
      exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
    · intro h
      ext i
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h _ (he.deg i i.2)))
  have hsur : Function.Surjective T := fun t => by
    choose c hc using fun i => Ideal.Quotient.mk_surjective (t i)
    let f : MvPowerSeries σ R := fun m => if h : ∃ i : Fin r, e i = m then c h.choose else 0
    refine ⟨f, funext fun i => ?_⟩
    have h1 : ∃ j : Fin r, e j = e i := ⟨i, rfl⟩
    have h2 : h1.choose = i := Fin.ext (he.inj _ h1.choose.2 _ i.2 h1.choose_spec)
    show Ideal.Quotient.mk _ (f (e i)) = _
    simp only [f]
    rw [dif_pos h1, h2, hc]
  have hs := Ideal.Quotient.mk_surjective (I := truncationIdeal a σ k)
  let S := Function.surjInv hs
  have hS : ∀ f, T (S (Ideal.Quotient.mk _ f)) = T f := fun f => by
    have h1 : S (Ideal.Quotient.mk _ f) - f ∈ truncationIdeal a σ k := by
      rw [← Ideal.Quotient.eq]
      exact Function.surjInv_eq hs _
    exact sub_eq_zero.1 (by rw [← hsub]; exact (hker _).2 h1)
  let U : (MvPowerSeries σ R ⧸ truncationIdeal a σ k) →+ (Fin r → R ⧸ Ideal.span {a}) :=
    AddMonoidHom.mk' (fun x => T (S x)) fun x y => by
      obtain ⟨f, rfl⟩ := hs x
      obtain ⟨g, rfl⟩ := hs y
      rw [← map_add, hS, hS, hS, hadd]
  have hU : ∀ f, U (Ideal.Quotient.mk _ f) = T f := hS
  refine ⟨AddEquiv.ofBijective U ⟨(injective_iff_map_eq_zero U).2 fun x hx => ?_, fun t => ?_⟩, fun o x => ?_⟩
  · obtain ⟨f, rfl⟩ := hs x
    rw [hU] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker f).1 hx)
  · obtain ⟨f, rfl⟩ := hsur t
    exact ⟨_, hU f⟩
  · obtain ⟨f, rfl⟩ := hs x
    show U _ = o • U _
    rw [← map_mul, hU, hU]
    ext i
    simp only [T, coeff_C_mul, Pi.smul_apply, map_mul]
    rw [Algebra.smul_def]
    rfl

theorem loc_quot [IsLocalRing R] {a : R} (ha : ¬ IsUnit a) {k : ℕ} (hk : 0 < k) :
    IsLocalRing (MvPowerSeries σ R ⧸ truncationIdeal a σ k) := by
  classical
  have : Nontrivial (MvPowerSeries σ R ⧸ truncationIdeal a σ k) := Ideal.Quotient.nontrivial_iff.2 fun h => by
    have h1 : (1 : MvPowerSeries σ R) ∈ truncationIdeal a σ k := h ▸ Submodule.mem_top
    have h2 := mem_truncationIdeal.1 h1 0 (by simpa using hk)
    rw [coeff_zero_one] at h2
    exact ha (isUnit_of_dvd_one h2)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

end NormFunctor.FiD
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NormFunctor.FiB NormFunctor.GradedEnumeration NormFunctor.FiD

noncomputable section
namespace NormFunctor.FiniteLevelQuotient
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem val_aux {ϖ : OE E} (h2 : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) (n : ℕ) :
    ∀ o : OE E, ‖(ϖ : Ql l)‖ ^ n < ‖(o : Ql l)‖ → ∃ (v : ℕ) (u : OE E), IsUnit u ∧ o = ϖ ^ v * u := by
  induction n with
  | zero => exact fun o ho => absurd (nle o) (not_le.2 (by simpa using ho))
  | succ n ih =>
    intro o ho
    by_cases hu : IsUnit o
    · exact ⟨0, o, hu, by simp⟩
    · obtain ⟨c, rfl⟩ := h2 o (by simpa [unit_iff] using hu)
      have h3 : ‖(ϖ : Ql l)‖ ^ n < ‖(c : Ql l)‖ := by
        have h4 : 0 < ‖(ϖ : Ql l)‖ := by
          by_contra h0
          have h5 : ‖(ϖ : Ql l)‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
          simp [h5] at ho
        have h6 : ‖((ϖ * c : OE E) : Ql l)‖ = ‖(ϖ : Ql l)‖ * ‖(c : Ql l)‖ := by simp
        rw [h6, pow_succ, mul_comm] at ho
        exact lt_of_mul_lt_mul_left ho h4.le
      obtain ⟨v, u, hu', rfl⟩ := ih c h3
      exact ⟨v + 1, u, hu', by ring⟩

theorem fin_quot (fd : FiniteDimensional ℚ_[l] E) {a : OE E} (ha : a ≠ 0) : Finite (OE E ⧸ Ideal.span {a}) := by
  have ha' : (a : Ql l) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨T, hT⟩ := net fd (norm_pos_iff.2 ha')
  refine Finite.of_surjective (fun t : T => Ideal.Quotient.mk (Ideal.span {a}) t.1) fun x => ?_
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht, h1⟩ := hT o
  refine ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
  exact Ideal.mem_span_singleton.2 (dvd_of_norm ha' h1.le)

theorem lev_eq (ϖ : OE E) (h b k : ℕ) : uniformizerVariablesPowIdeal ϖ h b k = truncationIdeal (ϖ ^ b) (Fin h) k := by
  simp only [uniformizerVariablesPowIdeal, truncationIdeal, map_pow]

theorem lev_aux (fd : FiniteDimensional ℚ_[l] E) {ϖ u : OE E} {v h b k : ℕ} (h1 : ‖(ϖ : Ql l)‖ < 1) (hϖ : ϖ ≠ 0)
    (hu : IsUnit u) (h2v : (2 : OE E) = ϖ ^ v * u) (hb : 0 < b) (hk : 0 < k) (I : Ideal (PS E h))
    (hI : I = truncationIdeal (ϖ ^ b) (Fin h) k) : Finite (PS E h ⧸ I) ∧ IsLocalRing (PS E h ⧸ I) ∧
      Nonempty (Filt ((Ideal.span (Set.range MvPowerSeries.X)).map (Ideal.Quotient.mk I))
        (Ideal.Quotient.mk I (MvPowerSeries.C ϖ)) v (monCnt (Fin h) k) b) ∧
      ∃ (N : ℕ) (u : (PS E h ⧸ I) ≃+ (Fin N → OE E ⧸ Ideal.span {ϖ ^ b})),
        ∀ (o : OE E) x, u (Ideal.Quotient.mk _ (MvPowerSeries.C o) * x) = o • u x := by
  subst hI
  obtain ⟨e, he⟩ := exists_monomial_enumeration (Fin h) k
  obtain ⟨U, hU⟩ := exists_u he (ϖ ^ b)
  have := fin_quot fd (pow_ne_zero b hϖ)
  refine ⟨Finite.of_equiv _ U.symm.toEquiv, loc_quot ?_ hk, filt he hk hϖ hu h2v, _, U, hU⟩
  rw [unit_iff, not_not]
  simpa using pow_lt_one₀ (norm_nonneg _) h1 hb.ne'

end NormFunctor.FiniteLevelQuotient

namespace NormFunctor.C
open NormFunctor.FiniteLevelQuotient

theorem unip_holds : NormFunctor.C.Unip := NormFunctor.BinomialDivisibilityUnipotence.unip

theorem filtExM : NormFunctor.C.FiltEx := by
  intro l _ E ϖ fd ⟨h1, h2⟩
  have hϖ : ϖ ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := h2 (l : OE E) norm_natCast_coefficientRing_lt_one
    rw [zero_mul] at hc
    exact l_ne (l := l) (by simpa using congrArg Subtype.val hc)
  have h20 : (2 : OE E) ≠ 0 := fun h => two_ne_zero (α := Ql l) (by simpa using congrArg Subtype.val h)
  have h21 : (0 : ℝ) < ‖((2 : OE E) : Ql l)‖ := norm_pos_iff.2 fun h => h20 (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h21 h1
  obtain ⟨v, u, hu, h2v⟩ := val_aux h2 n 2 hn
  exact ⟨v, fun h k => ⟨monCnt (Fin h) k, fun b hb hk =>
    lev_aux fd h1 hϖ hu h2v hb hk _ (lev_eq ϖ h b k)⟩⟩

end NormFunctor.C
end
end
section

noncomputable section
namespace NormFunctor.C
open IsLocalRing AddMonoidAlgebra NormFunctor.FreeQuotientModules NormFunctor.AugmentationMap

theorem twistM : Twist := by
  intro hG A R ι _ _ _ _ _ a l n δ P C c D hl hlm hfree hP hPow hCard
  classical
  obtain ⟨s, hsa, hsδ, hfr⟩ := hfree
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hMpos : 0 < l ^ n := pow_pos hl.pos n
  obtain ⟨r, hr⟩ : ∃ r, maximalIdeal A ^ r = ⊥ := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at h
  have hn : ∀ x ∈ maximalIdeal A, IsNilpotent x := fun x hx =>
    ⟨r, by simpa [hr] using Ideal.pow_mem_pow hx r⟩
  have hGM : ∀ g : ι → ZMod (l ^ n), (l ^ n) • g = 0 := by
    intro g
    funext i
    simp
  let v : ι → R := fun i => (1 + P i) ^ (l ^ n - 1)
  have hv : ∀ i, (1 + P i) * v i = 1 := by
    intro i
    show (1 + P i) * (1 + P i) ^ (l ^ n - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hMpos, hPow]
  have hvM : ∀ i, v i ^ l ^ n = 1 := by
    intro i
    show ((1 + P i) ^ (l ^ n - 1)) ^ l ^ n = 1
    rw [← pow_mul, mul_comm, pow_mul, hPow, one_pow]
  have hδ : ∀ i, (δ i : R) ^ l ^ n = 1 := by
    intro i
    rw [← hsδ i, ← map_pow, AddMonoidAlgebra.single_pow, hGM, one_pow]
    exact map_one s
  let w : ι → R := fun i => (δ i : R) * v i
  have hw : ∀ i, w i ^ l ^ n = 1 := fun i => by
    show ((δ i : R) * v i) ^ l ^ n = 1
    rw [mul_pow, hδ, hvM, one_mul]
  let s' : AddMonoidAlgebra A (ι → ZMod (l ^ n)) →+* R := groupAlgebraCharacterRingHom a w hw
  let alg : A →+* AddMonoidAlgebra A (ι → ZMod (l ^ n)) := algebraMap A _
  have hs'a : ∀ x, s' (alg x) = a x := groupAlgebraCharacterRingHom_alg a w hw
  have hs'g : ∀ i, s' (single (Pi.single i 1) 1) = w i := groupAlgebraCharacterRingHom_gen a w hw
  have hsalg : s.comp alg = a := RingHom.ext hsa
  have hs'alg : s'.comp alg = a := RingHom.ext hs'a
  have h1 : ∀ x, s' x - s x ∈ (maximalIdeal A).map a := by
    refine congr_mod s' s _ (fun x => ?_) (fun i => ?_)
    · have : s' (alg x) - s (alg x) = 0 := by rw [hs'a]; exact sub_eq_zero.2 (hsa x).symm
      exact this ▸ Ideal.zero_mem _
    · rw [hs'g, hsδ]
      have : w i - (δ i : R) = -((δ i : R) * v i) * P i := by
        show (δ i : R) * v i - (δ i : R) = _
        linear_combination (δ i : R) * hv i
      rw [this]
      exact Ideal.mul_mem_left _ _ (hP i)
  have h2 : ∀ x, s' x - (a.comp augMap) x ∈ diamondEliminationIdeal δ P := by
    refine congr_mod s' (a.comp augMap) _ (fun x => ?_) (fun i => ?_)
    · have : s' (alg x) - (a.comp augMap) (alg x) = 0 := by
        rw [hs'a, RingHom.comp_apply]
        exact sub_eq_zero.2 (congrArg a (augMap_alg x).symm)
      exact this ▸ Ideal.zero_mem _
    · rw [hs'g, RingHom.comp_apply, augMap_single, map_one]
      have : w i - 1 = v i * ((δ i : R) - 1 - P i) := by
        show (δ i : R) * v i - 1 = _
        linear_combination hv i
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hz : diamondEliminationIdeal δ P = (RingHom.ker (augMap : AddMonoidAlgebra A (ι → ZMod (l ^ n)) →+* A)).map s' := by
    apply le_antisymm
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h3 : (δ i : R) - 1 - P i = (1 + P i) * s' (single (Pi.single i 1) 1 - 1) := by
        rw [map_sub, hs'g, map_one]
        show _ = (1 + P i) * ((δ i : R) * v i - 1)
        linear_combination (-(δ i : R)) * hv i
      simp only [SetLike.mem_coe]
      rw [h3]
      refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_))
      rw [map_sub, augMap_single, map_one, sub_self]
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      have h3 := h2 x
      rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero, sub_zero] at h3
      exact h3
  have hFr : C.Fr s' := by
    intro j
    obtain ⟨κ, u, hu⟩ := hfr j
    obtain ⟨u', hu'⟩ := fr_congr s s' (maximalIdeal A) r hr
      (fun x => (hsa x).trans (hs'a x).symm) (fun x => by
        have hs2 : s.comp (algebraMap A (AddMonoidAlgebra A (ι → ZMod (l ^ n)))) = a := hsalg
        rw [hs2]; exact h1 x) u hu
    exact ⟨κ, u', hu'⟩
  obtain ⟨hloc, hmax⟩ := local_alg (G := ι → ZMod (l ^ n)) l n hl (hn _ hlm) hGM hn
  have := hloc
  have := fin_alg (A := A) (G := ι → ZMod (l ^ n))
  have hideal : (maximalIdeal (AddMonoidAlgebra A (ι → ZMod (l ^ n)))).map s' =
      diamondAugmentationIdeal δ ⊔ (maximalIdeal A).map a := by
    have hzle : diamondEliminationIdeal δ P ≤ diamondAugmentationIdeal δ ⊔ (maximalIdeal A).map a := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
        (Ideal.mem_sup_right (hP i))
    have hzge : diamondEliminationIdeal δ P ≤ (maximalIdeal (AddMonoidAlgebra A (ι → ZMod (l ^ n)))).map s' := by
      rw [hz]
      refine Ideal.map_mono fun x hx => ?_
      rw [hmax, Ideal.mem_comap, RingHom.mem_ker.1 hx]
      exact Ideal.zero_mem _
    have hIge : (maximalIdeal A).map a ≤
        (maximalIdeal (AddMonoidAlgebra A (ι → ZMod (l ^ n)))).map s' := by
      rw [← hs'alg, ← Ideal.map_map]
      refine Ideal.map_mono (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
      rw [Ideal.mem_comap, hmax, Ideal.mem_comap]
      show augMap (algebraMap A _ x) ∈ _
      rwa [augMap_alg]
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      rw [hmax] at hx
      have h3 := hzle (h2 x)
      have h4 : a (augMap x) ∈ diamondAugmentationIdeal δ ⊔ (maximalIdeal A).map a :=
        Ideal.mem_sup_right (Ideal.mem_map_of_mem a hx)
      have h5 := Ideal.add_mem _ h3 h4
      rw [RingHom.comp_apply, sub_add_cancel] at h5
      exact h5
    · refine sup_le (Ideal.span_le.2 ?_) hIge
      rintro _ ⟨i, rfl⟩
      have h3 : (δ i : R) - 1 = ((δ i : R) - 1 - P i) + P i := by ring
      simp only [SetLike.mem_coe]
      rw [h3]
      exact Ideal.add_mem _ (hzge (Ideal.subset_span ⟨i, rfl⟩)) (hIge (hP i))
  have hCard' : Card C ((maximalIdeal (AddMonoidAlgebra A (ι → ZMod (l ^ n)))).map s') c D := by
    rw [hideal]; exact hCard
  refine ⟨fun j => ?_, fun f hf 𝔟 j => ?_⟩
  · obtain ⟨κ, u', hu'⟩ := hFr j
    obtain ⟨e, he⟩ := free_quot s' augMap alg a (diamondEliminationIdeal δ P) augMap_alg hs'a hz u' hu'
    exact ⟨κ, e, he⟩
  · have h3 := hG (AddMonoidAlgebra A (ι → ZMod (l ^ n))) R s' C c D hFr hCard' f hf
      (RingHom.ker (augMap : AddMonoidAlgebra A (ι → ZMod (l ^ n)) →+* A) ⊔ 𝔟.map alg) j
    rwa [Ideal.map_sup, ← hz, Ideal.map_map, hs'alg] at h3
end NormFunctor.C
end
end
section

open IsLocalRing

namespace NormFunctor.PatchingPushPull
section
variable {T X : Type} [CommRing T] [AddCommGroup X] [Module T X]

theorem spanInd (S : Set T) {p : X → Prop} {v : X} (hv : v ∈ (Ideal.span S • ⊤ : Submodule T X))
    (h1 : ∀ r ∈ S, ∀ x, p (r • x)) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y)) : p v := by
  refine Submodule.smul_induction_on hv (fun r hr x hx => ?_) ha
  clear hx
  induction hr using Submodule.span_induction generalizing x with
  | mem r h => exact h1 r h x
  | zero => simpa using h0
  | add r r' _ _ h h' => rw [add_smul]; exact ha _ _ (h x) (h' x)
  | smul a r _ h => rw [smul_eq_mul, mul_comm, mul_smul]; exact h _

variable {A : Type} [CommRing A]
theorem mapInd (s : A →+* T) (𝔠 : Ideal A) {p : X → Prop} {v : X}
    (hv : v ∈ (𝔠.map s • ⊤ : Submodule T X))
    (h1 : ∀ a ∈ 𝔠, ∀ x, p (s a • x)) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y)) : p v := by
  refine spanInd _ hv ?_ h0 ha
  rintro _ ⟨a, h, rfl⟩ x
  exact h1 a h x

variable {T' Y : Type} [CommRing T'] [AddCommGroup Y] [Module T' Y]
theorem push (s : A →+* T) (s' : A →+* T') (𝔠 : Ideal A) (f : X →+ Y)
    (hf : ∀ a x, f (s a • x) = s' a • f x) {v : X} (hv : v ∈ (𝔠.map s • ⊤ : Submodule T X)) :
    f v ∈ (𝔠.map s' • ⊤ : Submodule T' Y) := by
  refine mapInd s 𝔠 (p := fun v => f v ∈ (𝔠.map s' • ⊤ : Submodule T' Y)) hv ?_ (by simp) ?_
  · intro a ha x
    rw [hf]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy

theorem pull (s : A →+* T) (s' : A →+* T') (𝔠 : Ideal A) (f : X →+ Y) (hs : Function.Surjective f)
    (hf : ∀ a x, f (s a • x) = s' a • f x) {w : Y} (hw : w ∈ (𝔠.map s' • ⊤ : Submodule T' Y)) :
    ∃ v ∈ (𝔠.map s • ⊤ : Submodule T X), f v = w := by
  refine mapInd s' 𝔠 (p := fun w => ∃ v ∈ (𝔠.map s • ⊤ : Submodule T X), f v = w) hw ?_
    ⟨0, zero_mem _, map_zero _⟩ ?_
  · intro a ha y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨s a • x, Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial, hf _ _⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, map_add _ _ _⟩
end

theorem descend {G H K : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] (f : G →+ H)
    (hf : Function.Surjective f) (g : G →+ K) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ u : H →+ K, ∀ x, u (f x) = g x :=
  ⟨f.liftOfSurjective hf ⟨g, fun x hx => h x hx⟩, fun x => by
    simp [AddMonoidHom.liftOfSurjective]⟩

theorem twoSurj {G H K : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] (f : G →+ H)
    (hf : Function.Surjective f) (g : G →+ K) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) : ∃ u : H ≃+ K, ∀ x, u (f x) = g x := by
  obtain ⟨u, hu⟩ := descend f hf g fun x => (h x).1
  refine ⟨AddEquiv.ofBijective u ⟨?_, ?_⟩, hu⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact (h x).2 (hu x ▸ hy)
  · intro z
    obtain ⟨x, rfl⟩ := hg z
    exact ⟨f x, hu x⟩

variable {A : Type} [CommRing A]
theorem coord {κ : Type} (𝔠 : Ideal A) (x : κ →₀ A) :
    x ∈ (𝔠 • ⊤ : Submodule A (κ →₀ A)) ↔ ∀ k, x k ∈ 𝔠 := by
  constructor
  · intro hx k
    refine Submodule.smul_induction_on (p := fun x => x k ∈ 𝔠) hx ?_ ?_
    · intro r hr x _
      simpa using 𝔠.mul_mem_right _ hr
    · intro x y hx hy
      simpa using add_mem hx hy
  · intro h
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun k _ => ?_
    have : Finsupp.single k (x k) = x k • Finsupp.single k (1 : A) := by simp
    rw [this]
    exact Submodule.smul_mem_smul (h k) trivial

theorem indep [IsLocalRing A] [Finite A] {F E : Type} [AddCommGroup F] [Module A F] [AddCommGroup E]
    [Module A E] [Module.Projective A E] (f : F →ₗ[A] E)
    (hf : ∀ x, f x ∈ (maximalIdeal A • ⊤ : Submodule A E) → x ∈ (maximalIdeal A • ⊤ : Submodule A F))
    (𝔟 : Ideal A) (x : F) (hx : f x ∈ (𝔟 • ⊤ : Submodule A E)) : x ∈ (𝔟 • ⊤ : Submodule A F) := by
  have hm : ∀ (g : F →ₗ[A] F) (I : Ideal A) y, y ∈ (I • ⊤ : Submodule A F) → g y ∈ (I • ⊤ : Submodule A F) := by
    intro g I y hy
    have := Submodule.mem_map_of_mem (f := g) hy
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  let fb : (F ⧸ (maximalIdeal A • ⊤ : Submodule A F)) →ₗ[A] (E ⧸ (maximalIdeal A • ⊤ : Submodule A E)) :=
    Submodule.mapQ _ _ f (by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top)
  have hs : Function.Surjective (algebraMap A (A ⧸ maximalIdeal A)) := Ideal.Quotient.mk_surjective
  obtain ⟨gb, hgb⟩ := (fb.extendScalarsOfSurjective hs).exists_leftInverse_of_injective (by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).2 (hf y ((Submodule.Quotient.mk_eq_zero _).1 hy)))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (Submodule.mkQ (maximalIdeal A • ⊤ : Submodule A F))
    ((gb.restrictScalars A) ∘ₗ Submodule.mkQ _) (Submodule.mkQ_surjective _)
  let h : F →ₗ[A] F := LinearMap.id - g ∘ₗ f
  have h1 : ∀ y, h y ∈ (maximalIdeal A • ⊤ : Submodule A F) := by
    intro y
    refine (Submodule.Quotient.eq _).1 ?_
    have e1 := LinearMap.congr_fun hg (f y)
    have e2 := LinearMap.congr_fun hgb (Submodule.Quotient.mk y)
    exact (e1.trans e2).symm
  have h2 : ∀ n y, (h ^ n) y ∈ (maximalIdeal A ^ n • ⊤ : Submodule A F) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ' h, Module.End.mul_apply, pow_succ, mul_smul]
      have := Submodule.mem_map_of_mem (f := h) (ih y)
      rw [Submodule.map_smul''] at this
      refine Submodule.smul_mono le_rfl ?_ this
      rintro _ ⟨z, _, rfl⟩
      exact h1 z
  have h3 : x - h x ∈ (𝔟 • ⊤ : Submodule A F) := by
    have := Submodule.mem_map_of_mem (f := g) hx
    rw [Submodule.map_smul''] at this
    simpa [h] using Submodule.smul_mono le_rfl le_top this
  have h4 : ∀ n, x - (h ^ n) x ∈ (𝔟 • ⊤ : Submodule A F) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := add_mem ih (hm (h ^ n) _ _ h3)
      rw [pow_succ, Module.End.mul_apply]
      simpa using this
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
  have := h2 n x
  rw [hn] at this
  have h5 : (h ^ n) x = 0 := by simpa using this
  simpa [h5] using h4 n

theorem keyF {κ W : Type} {𝔫 : Ideal A} {ϖ : A} {v r b c : ℕ} (Φ : Filt 𝔫 ϖ v r b) (hc : c + r * v ≤ b)
    (G : W → (κ →₀ A) →ₗ[A] (κ →₀ A)) (D : Submodule A (κ →₀ A)) (hD : ∀ w, ∀ d ∈ D, G w d = d)
    (inv : ∀ 𝔠 𝔠' : Ideal A, 𝔫 ≤ 𝔠 → 𝔫 ≤ 𝔠' → (∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') → ∀ z,
      (∀ w, G w z - z ∈ (𝔠 • ⊤ : Submodule A (κ →₀ A))) → ∃ d ∈ D, z - d ∈ (𝔠' • ⊤ : Submodule A (κ →₀ A)))
    (y : κ →₀ A) (hy : ∀ w, G w y = y) :
    ∃ d ∈ D, y - d ∈ (Ideal.span {ϖ ^ c} • ⊤ : Submodule A (κ →₀ A)) := by
  have main : ∀ i e, i + e = r → ∃ d ∈ D,
      y - d ∈ ((Φ.F i ⊔ Ideal.span {ϖ ^ (c + e * v)}) • ⊤ : Submodule A (κ →₀ A)) := by
    intro i
    induction i with
    | zero => intro e _; exact ⟨0, zero_mem _, by simp [Φ.top]⟩
    | succ i ih =>
      intro e he
      obtain ⟨d, hd, h⟩ := ih (e + 1) (by omega)
      have hi : i < r := by omega
      have hle : c + e * v + v ≤ b := by
        have : (e + 1) * v ≤ r * v := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul] at this; omega
      rw [show c + (e + 1) * v = c + e * v + v by ring, Φ.step i hi, sup_right_comm,
        Submodule.sup_smul] at h
      obtain ⟨t, ht, q, hq, e1⟩ := Submodule.mem_sup.1 h
      rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hq
      obtain ⟨z, -, rfl⟩ := hq
      have hz : ∀ w, G w z - z ∈ ((𝔫 ⊔ Ideal.span {ϖ ^ (c + e * v + v)}) • ⊤ : Submodule A (κ →₀ A)) := by
        intro w
        have e2 : Φ.μ i • (G w z - z) = t - G w t := by
          have e3 : G w (t + Φ.μ i • z) = t + Φ.μ i • z := by rw [e1, map_sub, hy, hD w d hd]
          rw [map_add, map_smul] at e3
          rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm]
          exact e3
        have h3 := Submodule.mem_map_of_mem (f := G w) ht
        rw [Submodule.map_smul''] at h3
        have h4 := sub_mem ht (Submodule.smul_mono le_rfl le_top h3)
        rw [← e2, coord] at h4
        rw [coord]
        intro k
        exact Φ.sat i hi _ _ (by simpa using h4 k)
      obtain ⟨d', hd', h'⟩ := inv _ (𝔫 ⊔ Ideal.span {ϖ ^ (c + e * v)}) le_sup_left le_sup_left
        (fun x hx => Φ.two _ x hle hx) z hz
      refine ⟨d + Φ.μ i • d', add_mem hd (D.smul_mem _ hd'), ?_⟩
      have e4 : y - (d + Φ.μ i • d') = t + Φ.μ i • (z - d') := by
        rw [← sub_sub, ← e1, smul_sub]; abel
      rw [e4]
      refine add_mem (Submodule.smul_mono (sup_le_sup_left ?_ _) le_rfl ht) ?_
      · rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (by omega)
      · rw [coord] at h' ⊢
        intro k
        obtain ⟨p, hp, q, hq, e5⟩ := Submodule.mem_sup.1 (h' k)
        rw [Finsupp.smul_apply, ← e5, smul_eq_mul, mul_add]
        exact add_mem (Ideal.mem_sup_left (Φ.mul i hi p hp)) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hq))
  simpa [Φ.bot] using main r 0 rfl
end NormFunctor.PatchingPushPull
end
section

open DerivedPatching (Cx)

namespace NormFunctor.CohomologyAnnihilatorComparison
variable {T T' : Type} [CommRing T] [CommRing T'] (C : Cx T) (D : Cx T') (I : Ideal T) (J : Ideal T')
  (φ : ∀ j, C.X j →+ D.X j) (hs : ∀ j, Function.Surjective (φ j))
  (hI : ∀ j y, φ j y ∈ (J • ⊤ : Submodule T' (D.X j)) ↔ y ∈ (I • ⊤ : Submodule T (C.X j)))
  (hd : ∀ j y, φ (j + 1) (C.d j y) - D.d j (φ j y) ∈ (J • ⊤ : Submodule T' (D.X (j + 1))))
include hI hd

theorem map_mem_cocycles_iff (j : ℕ) (y : C.X j) : φ j y ∈ D.Z J j ↔ y ∈ C.Z I j := by
  simp only [Cx.Z, Submodule.mem_comap]
  rw [← hI]
  constructor
  · intro h; simpa using add_mem (hd j y) h
  · intro h; simpa using sub_mem h (hd j y)

include hs
theorem map_mem_coboundaries_sup_smul_iff (j : ℕ) (y : C.X j) : φ j y ∈ D.B j ⊔ J • ⊤ ↔ y ∈ C.B j ⊔ I • ⊤ := by
  cases j with
  | zero => simpa [Cx.B] using hI 0 y
  | succ j =>
    simp only [Cx.B]
    constructor
    · intro h
      obtain ⟨_, ⟨u, rfl⟩, q, hq, e⟩ := Submodule.mem_sup.1 h
      obtain ⟨u, rfl⟩ := hs j u
      refine Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, y - C.d j u, ?_, by simp⟩
      rw [← hI, map_sub, ← e]
      have := sub_mem hq (hd j u)
      convert this using 1
      abel
    · intro h
      obtain ⟨_, ⟨u, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 h
      refine Submodule.mem_sup.2 ⟨_, ⟨φ j u, rfl⟩, _, add_mem (hd j u) ((hI _ _).2 hq), ?_⟩
      rw [map_add]; abel

theorem nonempty_cohomology_equiv (j : ℕ) : Nonempty (D.H J j ≃ C.H I j) := by
  let z : C.Z I j →+ D.Z J j :=
    ((φ j).comp (C.Z I j).subtype.toAddMonoidHom).codRestrict (D.Z J j) fun y => (map_mem_cocycles_iff C D I J φ hI hd j y).2 y.2
  have hz : Function.Surjective z := by
    rintro ⟨v, hv⟩
    obtain ⟨y, rfl⟩ := hs j v
    exact ⟨⟨y, (map_mem_cocycles_iff C D I J φ hI hd j y).1 hv⟩, rfl⟩
  obtain ⟨u, -⟩ := PatchingPushPull.twoSurj
    ((Submodule.mkQ ((D.B j ⊔ J • ⊤).submoduleOf (D.Z J j))).toAddMonoidHom.comp z)
    ((Submodule.mkQ_surjective _).comp hz)
    (Submodule.mkQ ((C.B j ⊔ I • ⊤).submoduleOf (C.Z I j))).toAddMonoidHom
    (Submodule.mkQ_surjective _) (fun y => by
      refine (Submodule.Quotient.mk_eq_zero _).trans (Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm)
      exact map_mem_coboundaries_sup_smul_iff C D I J φ hs hI hd j y)
  exact ⟨u.toEquiv⟩

theorem annIff (j : ℕ) (f : T) (g : T')
    (h : ∀ y, φ j (f • y) - g • φ j y ∈ (J • ⊤ : Submodule T' (D.X j))) :
    g ∈ D.QuotientCohomologyAnnihilator J j ↔ f ∈ C.QuotientCohomologyAnnihilator I j := by
  have e : ∀ y, g • φ j y ∈ D.B j ⊔ J • ⊤ ↔ f • y ∈ C.B j ⊔ I • ⊤ := by
    intro y
    rw [← map_mem_coboundaries_sup_smul_iff C D I J φ hs hI hd]
    have := Submodule.mem_sup_right (S := D.B j) (h y)
    constructor
    · intro h'; simpa using add_mem this h'
    · intro h'; simpa using sub_mem h' this
  constructor
  · intro hg y hy
    exact (e y).1 (hg _ ((map_mem_cocycles_iff C D I J φ hI hd j y).2 hy))
  · intro hf v hv
    obtain ⟨y, rfl⟩ := hs j v
    exact (e y).2 (hf _ ((map_mem_cocycles_iff C D I J φ hI hd j y).1 hv))
end NormFunctor.CohomologyAnnihilatorComparison
end
section

open DerivedPatching (Cx)

noncomputable section
namespace NormFunctor.NormQuotientLift
theorem quotMem {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] (I J : Ideal R) (m : X) :
    (Submodule.Quotient.mk m : X ⧸ (I • ⊤ : Submodule R X)) ∈ (J • ⊤ : Submodule R _) ↔
      m ∈ ((I ⊔ J) • ⊤ : Submodule R X) := by
  have e : (J • ⊤ : Submodule R (X ⧸ (I • ⊤ : Submodule R X))) = (J • ⊤ : Submodule R X).map (Submodule.mkQ _) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [e, Submodule.sup_smul, ← Submodule.comap_map_mkQ]
  rfl

variable {A R 𝕋 ι W : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ}
  (L : IwahoriLevelComplex A R 𝕋 ι W a α M δ) {P : ι → R}

def weylSum₂ (j : ℕ) : L.C₁.X j →+ L.C₁.X j := ∑ w, L.s w j
theorem nrm_apply (j : ℕ) (x : L.C₁.X j) : weylSum₂ L j x = ∑ w, L.s w j x := by
  simp [weylSum₂]
theorem nrm_d (j : ℕ) (x : L.C₁.X j) : weylSum₂ L (j + 1) (L.C₁.d j x) = L.C₁.d j (weylSum₂ L j x) := by
  simp [nrm_apply, L.s_d]

include L in
theorem stable (hP : ∀ (w : W) i, w • P i = P (w • i)) (𝔞 : Ideal A) (w : W) (r : R)
    (hr : r ∈ diamondEliminationIdeal δ P ⊔ 𝔞.map (α.comp a)) : w • r ∈ diamondEliminationIdeal δ P ⊔ 𝔞.map (α.comp a) := by
  have : diamondEliminationIdeal δ P ⊔ 𝔞.map (α.comp a) ≤
      (diamondEliminationIdeal δ P ⊔ 𝔞.map (α.comp a)).comap (MulSemiringAction.toRingHom W R w) := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 ?_)
    · rintro _ ⟨l, rfl⟩
      refine Ideal.mem_sup_left (Ideal.subset_span ⟨w • l, ?_⟩)
      simp [smul_sub, L.perm, hP]
    · intro x hx
      refine Ideal.mem_sup_right ?_
      simpa [L.fix] using Ideal.mem_map_of_mem (α.comp a) hx
  exact this hr

theorem supEq {𝔫 𝔠 : Ideal A} (hn : ∀ i, P i ∈ 𝔫.map (α.comp a)) (h : 𝔫 ≤ 𝔠) :
    diamondEliminationIdeal δ P ⊔ 𝔠.map (α.comp a) = diamondAugmentationIdeal δ ⊔ 𝔠.map (α.comp a) := by
  refine le_antisymm (sup_le (Ideal.span_le.2 ?_) le_sup_right) (sup_le (Ideal.span_le.2 ?_) le_sup_right)
  · rintro _ ⟨l, rfl⟩
    exact sub_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩))
      (Ideal.mem_sup_right (Ideal.map_mono h (hn l)))
  · rintro _ ⟨l, rfl⟩
    have := add_mem (Ideal.mem_sup_left (T := 𝔠.map (α.comp a)) (Ideal.subset_span ⟨l, rfl⟩ :
      (δ l : R) - 1 - P l ∈ diamondEliminationIdeal δ P)) (Ideal.mem_sup_right (Ideal.map_mono h (hn l)))
    simpa [diamondEliminationIdeal] using this

section
variable {I : Ideal R} (hN : ratioNormIdeal M δ ≤ I)
include hN
theorem s_pres (hI : ∀ (w : W), ∀ r ∈ I, w • r ∈ I) (w : W) (j : ℕ) {m : L.C₁.X j}
    (hm : m ∈ (I • ⊤ : Submodule R (L.C₁.X j))) : L.s w j m ∈ (I • ⊤ : Submodule R (L.C₁.X j)) := by
  refine Submodule.smul_induction_on (p := fun m => L.s w j m ∈ (I • ⊤ : Submodule R (L.C₁.X j))) hm ?_ ?_
  · intro r hr x _
    have := add_mem (Submodule.smul_mono hN le_rfl (L.s_smul w j r x))
      (Submodule.smul_mem_smul (hI w r hr) (Submodule.mem_top (x := L.s w j x)))
    simpa using this
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy
theorem nrm_pres (hI : ∀ (w : W), ∀ r ∈ I, w • r ∈ I) (j : ℕ) {m : L.C₁.X j}
    (hm : m ∈ (I • ⊤ : Submodule R (L.C₁.X j))) : weylSum₂ L j m ∈ (I • ⊤ : Submodule R (L.C₁.X j)) := by
  rw [nrm_apply]
  exact Submodule.sum_mem _ fun w _ => s_pres L hN hI w j hm
theorem nrm_smul (j : ℕ) (r : R) (hr : ∀ w : W, w • r = r) (x : L.C₁.X j) :
    weylSum₂ L j (r • x) - r • weylSum₂ L j x ∈ (I • ⊤ : Submodule R (L.C₁.X j)) := by
  rw [nrm_apply, nrm_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun w _ => Submodule.smul_mono hN le_rfl ?_
  simpa [hr] using L.s_smul w j r x
theorem s_nrm (j : ℕ) (w : W) (x : L.C₁.X j) :
    L.s w j (weylSum₂ L j x) - weylSum₂ L j x ∈ (I • ⊤ : Submodule R (L.C₁.X j)) := by
  have e : weylSum₂ L j x = ∑ w', L.s (w * w') j x := by
    rw [nrm_apply]
    exact (Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun _ => rfl).symm
  nth_rewrite 2 [e]
  rw [nrm_apply, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun w' _ => Submodule.smul_mono hN le_rfl (L.s_mul w w' j x)
theorem nrm_nrm (j : ℕ) (x : L.C₁.X j) :
    weylSum₂ L j (weylSum₂ L j x) - (Fintype.card W : R) • weylSum₂ L j x ∈ (I • ⊤ : Submodule R (L.C₁.X j)) := by
  have := Submodule.sum_mem (I • ⊤ : Submodule R (L.C₁.X j)) (t := Finset.univ)
    fun w _ => s_nrm L hN j w x
  rw [Finset.sum_sub_distrib, ← nrm_apply, Finset.sum_const, Finset.card_univ] at this
  rwa [Nat.cast_smul_eq_nsmul]
end

structure Lift (P : ι → R) (j : ℕ) (ψ : L.C₀.X j →+ L.C₁.X j) : Prop where
  lin : ∀ x y, ψ (a x • y) = α (a x) • ψ y
  inc : ∀ y, L.inc j y = Submodule.Quotient.mk (ψ y)
  nrmW : ∀ y, ∃ x, ψ y - weylSum₂ L j x ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R (L.C₁.X j))

theorem exLift (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P) (j : ℕ) : ∃ ψ, Lift L P j ψ := by
  obtain ⟨κ, u, hu⟩ := L.free₀ j
  choose x hx using fun k : κ => L.projectionSurjective₂ j (u.symm (Finsupp.single k 1))
  let ψ₀ : (κ →₀ A) →+ L.C₁.X j := Finsupp.liftAddHom fun k =>
    { toFun := fun t => α (a t) • weylSum₂ L j (x k), map_zero' := by simp, map_add' := by simp [add_smul] }
  have h0 : ∀ k t, ψ₀ (Finsupp.single k t) = α (a t) • weylSum₂ L j (x k) := by simp [ψ₀]
  have h1 : ∀ t c, ψ₀ (t • c) = α (a t) • ψ₀ c := by
    intro t c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single k s => rw [Finsupp.smul_single, h0, h0, smul_eq_mul, map_mul, map_mul, mul_smul]
  have h2 : ∀ c, L.inc j (u.symm c) = Submodule.Quotient.mk (ψ₀ c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single k s =>
      have : u.symm (Finsupp.single k s) = a s • u.symm (Finsupp.single k 1) := by
        apply u.injective; simp [hu]
      rw [this, L.inc_smul, ← hx, L.incProjectionEqSum, h0, nrm_apply, Submodule.Quotient.mk_smul]
  refine ⟨ψ₀.comp u.toAddMonoidHom, fun t y => by simp [hu, h1], fun y => by simpa using h2 (u y), fun y => ?_⟩
  show ∃ x, ψ₀ (u y) - _ ∈ _
  generalize u y = c
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    refine ⟨p + q, ?_⟩
    convert add_mem hp hq using 1
    simp only [map_add]; abel
  | single k s =>
    refine ⟨α (a s) • x k, ?_⟩
    rw [h0]
    exact sub_mem_comm_iff.1 (nrm_smul L hN j _ (fun w => L.fix w _) _)
end NormFunctor.NormQuotientLift
end
end
section

open DerivedPatching (Cx)
open IsLocalRing

noncomputable section
namespace NormFunctor.NormLiftInjectiveSurjective
open PatchingPushPull NormQuotientLift
variable {A R 𝕋 ι W : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ}
  (L : IwahoriLevelComplex A R 𝕋 ι W a α M δ) {P : ι → R}

theorem back {𝔫 𝔠 : Ideal A} (hn : ∀ i, P i ∈ 𝔫.map (α.comp a)) (h : 𝔫 ≤ 𝔠) {j : ℕ} {ψ : L.C₀.X j →+ L.C₁.X j}
    (hψ : Lift L P j ψ) (y : L.C₀.X j)
    (hy : ψ y ∈ ((diamondEliminationIdeal δ P ⊔ 𝔠.map (α.comp a)) • ⊤ : Submodule R (L.C₁.X j))) :
    y ∈ (𝔠.map a • ⊤ : Submodule 𝕋 (L.C₀.X j)) := by
  refine L.inc_inj j 𝔠 y ?_
  rw [hψ.inc, quotMem, ← supEq hn h]
  exact hy

theorem exProj (hF : FreeMod L.C₁ (α.comp a) (diamondEliminationIdeal δ P)) (j : ℕ) :
    ∃ (κ : Type) (π : L.C₁.X j →+ (κ →₀ A)), Function.Surjective π ∧ (∀ x m, π (α (a x) • m) = x • π m) ∧
      (∀ m, π m = 0 ↔ m ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R (L.C₁.X j))) ∧
      ∀ (𝔠 : Ideal A) m, π m ∈ (𝔠 • ⊤ : Submodule A (κ →₀ A)) ↔
        m ∈ ((diamondEliminationIdeal δ P ⊔ 𝔠.map (α.comp a)) • ⊤ : Submodule R (L.C₁.X j)) := by
  obtain ⟨κ, u, hu⟩ := hF j
  refine ⟨κ, u.toAddMonoidHom.comp (Submodule.mkQ _).toAddMonoidHom,
    u.surjective.comp (Submodule.mkQ_surjective _), fun x m => hu x (Submodule.Quotient.mk m),
    fun m => by simp, fun 𝔠 m => ?_⟩
  rw [← quotMem]
  show u (Submodule.Quotient.mk m) ∈ _ ↔ _
  constructor
  · intro h
    rw [← Ideal.map_id 𝔠] at h
    obtain ⟨v, hv, e⟩ := pull (α.comp a) (RingHom.id A) 𝔠 u.toAddMonoidHom u.surjective hu h
    rwa [← u.injective e]
  · intro h
    have := push (α.comp a) (RingHom.id A) 𝔠 u.toAddMonoidHom hu h
    rwa [Ideal.map_id] at this

theorem mem_map_smul_top_of_map_mem_elimI_sup [IsLocalRing A] [Finite A] {𝔫 : Ideal A} (hn : ∀ i, P i ∈ 𝔫.map (α.comp a)) (h : 𝔫 ≠ ⊤)
    (hF : FreeMod L.C₁ (α.comp a) (diamondEliminationIdeal δ P)) {j : ℕ} {ψ : L.C₀.X j →+ L.C₁.X j}
    (hψ : Lift L P j ψ) (𝔟 : Ideal A) (y : L.C₀.X j)
    (hy : ψ y ∈ ((diamondEliminationIdeal δ P ⊔ 𝔟.map (α.comp a)) • ⊤ : Submodule R (L.C₁.X j))) :
    y ∈ (𝔟.map a • ⊤ : Submodule 𝕋 (L.C₀.X j)) := by
  obtain ⟨κ, π, hs, hl, h0, hc⟩ := exProj L hF j
  let _ : Module A (L.C₀.X j) := Module.compHom _ a
  let f : L.C₀.X j →ₗ[A] (κ →₀ A) :=
    { toFun := fun y => π (ψ y), map_add' := by simp
      map_smul' := fun t y => by
        show π (ψ (a t • y)) = _
        rw [hψ.lin, hl]; rfl }
  have e : ∀ (𝔠 : Ideal A) (y : L.C₀.X j), y ∈ (𝔠 • ⊤ : Submodule A (L.C₀.X j)) ↔
      y ∈ (𝔠.map a • ⊤ : Submodule 𝕋 (L.C₀.X j)) := by
    intro 𝔠 y
    constructor
    · intro h
      rw [← Ideal.map_id 𝔠] at h
      exact push (RingHom.id A) a 𝔠 (AddMonoidHom.id _) (fun _ _ => rfl) h
    · intro h
      have := push a (RingHom.id A) 𝔠 (AddMonoidHom.id _) (fun _ _ => rfl) h
      rwa [Ideal.map_id] at this
  refine (e _ _).1 (indep f (fun x hx => (e _ _).2 ?_) 𝔟 y ((hc _ _).2 hy))
  exact back L hn (le_maximalIdeal h) hψ x ((hc _ _).1 hx)

theorem onto {𝔫 𝔟 : Ideal A} {ϖ : A} {v r b c : ℕ} (Φ : Filt 𝔫 ϖ v r b) (hc : c + r * v ≤ b) (hb : ϖ ^ c ∈ 𝔟)
    (hn : ∀ i, P i ∈ 𝔫.map (α.comp a)) (hP : ∀ (w : W) i, w • P i = P (w • i))
    (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P) (hF : FreeMod L.C₁ (α.comp a) (diamondEliminationIdeal δ P)) {j : ℕ}
    {ψ : L.C₀.X j →+ L.C₁.X j} (hψ : Lift L P j ψ) (x : L.C₁.X j) :
    ∃ y, weylSum₂ L j x - ψ y ∈ ((diamondEliminationIdeal δ P ⊔ 𝔟.map (α.comp a)) • ⊤ : Submodule R (L.C₁.X j)) := by
  obtain ⟨κ, π, hs, hl, h0, hm⟩ := exProj L hF j
  have st : ∀ (w : W), ∀ r ∈ diamondEliminationIdeal δ P, w • r ∈ diamondEliminationIdeal δ P := by
    intro w r hr
    simpa using stable L hP ⊥ w r (Ideal.mem_sup_left hr)
  choose G₀ hG₀ using fun w : W => descend π hs (π.comp (L.s w j))
    fun m hm => (h0 _).2 (s_pres L hN st w j ((h0 _).1 hm))
  have eq : ∀ m m', m - m' ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R (L.C₁.X j)) → π m = π m' := by
    intro m m' h
    rw [← sub_eq_zero, ← map_sub]; exact (h0 _).2 h
  let G : W → (κ →₀ A) →ₗ[A] (κ →₀ A) := fun w =>
    { toFun := G₀ w, map_add' := by simp
      map_smul' := fun t z => by
        obtain ⟨m, rfl⟩ := hs z
        rw [← hl, hG₀, hG₀, RingHom.id_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← hl]
        refine eq _ _ (Submodule.smul_mono hN le_rfl ?_)
        simpa [L.fix] using L.s_smul w j (α (a t)) m }
  have hG : ∀ w m, G w (π m) = π (L.s w j m) := fun w m => hG₀ w m
  have hGN : ∀ w m, G w (π (weylSum₂ L j m)) = π (weylSum₂ L j m) := fun w m =>
    (hG _ _).trans (eq _ _ (s_nrm L hN j w m))
  let D : Submodule A (κ →₀ A) :=
    { carrier := Set.range fun y => π (ψ y)
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', by simp⟩
      smul_mem' := by rintro t _ ⟨y, rfl⟩; exact ⟨a t • y, by simp [hψ.lin, hl]⟩ }
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := keyF Φ hc G D (by
      rintro w _ ⟨y, rfl⟩
      obtain ⟨m, h⟩ := hψ.nrmW y
      show G w (π (ψ y)) = π (ψ y)
      rw [eq _ _ h, hGN]) (by
      intro 𝔠 𝔠' h h' h2 z hz
      obtain ⟨m, rfl⟩ := hs z
      obtain ⟨y, hy⟩ := L.inv j 𝔠 𝔠' h2 m fun w => by
        rw [← supEq hn h, ← hm, map_sub, ← hG]; exact hz w
      refine ⟨π (ψ y), ⟨y, rfl⟩, ?_⟩
      rw [hψ.inc, ← Submodule.Quotient.mk_sub, quotMem, ← supEq hn h', ← hm, map_sub] at hy
      exact hy) (π (weylSum₂ L j x)) fun w => hGN w x
  refine ⟨y, ?_⟩
  rw [← hm, map_sub]
  exact Submodule.smul_mono ((Ideal.span_singleton_le_iff_mem _).2 hb) le_rfl hy
end NormFunctor.NormLiftInjectiveSurjective
end
end
section

open DerivedPatching (Cx)
open IsLocalRing

noncomputable section
namespace NormFunctor.NormComplexTransfer
open PatchingPushPull NormQuotientLift NormLiftInjectiveSurjective
variable {A R 𝕋 ι W : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ}
  (L : IwahoriLevelComplex A R 𝕋 ι W a α M δ) {P : ι → R}

def dquot (I : Ideal R) (j : ℕ) : (L.C₁.X j ⧸ (I • ⊤ : Submodule R (L.C₁.X j))) →ₗ[R]
    (L.C₁.X (j + 1) ⧸ (I • ⊤ : Submodule R (L.C₁.X (j + 1)))) :=
  Submodule.mapQ _ _ (L.C₁.d j) (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top)

def norms {I : Ideal R} (hN : ratioNormIdeal M δ ≤ I) (j : ℕ) :
    Submodule (FixedPoints.subring R W) (L.C₁.X j ⧸ (I • ⊤ : Submodule R (L.C₁.X j))) where
  carrier := Set.range fun x => Submodule.Quotient.mk (weylSum₂ L j x)
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', by simp⟩
  smul_mem' := by
    rintro t _ ⟨y, rfl⟩
    exact ⟨(t : R) • y, (Submodule.Quotient.eq _).2 (nrm_smul L hN j t t.2 y)⟩

def cplx {I : Ideal R} (hN : ratioNormIdeal M δ ≤ I) : Cx (FixedPoints.subring R W) where
  X j := norms L hN j
  d j := ((dquot L I j).restrictScalars (FixedPoints.subring R W)).restrict (by
    rintro _ ⟨y, rfl⟩
    exact ⟨L.C₁.d j y, congrArg Submodule.Quotient.mk (nrm_d L j y)⟩)
  sq := by
    rintro j ⟨_, y, rfl⟩
    apply Subtype.ext
    show Submodule.Quotient.mk (L.C₁.d (j + 1) (L.C₁.d j _)) = 0
    rw [L.C₁.sq]; rfl

def weylSumClass {I : Ideal R} (hN : ratioNormIdeal M δ ≤ I) (j : ℕ) (x : L.C₁.X j) : (cplx L hN).X j :=
  ⟨Submodule.Quotient.mk (weylSum₂ L j x), x, rfl⟩

theorem transfer {I : Ideal R} (hN : ratioNormIdeal M δ ≤ I) (hI : ∀ (w : W), ∀ r ∈ I, w • r ∈ I)
    (x : FixedPoints.subring R W) (j : ℕ) (hx : (x : R) ∈ L.C₁.QuotientCohomologyAnnihilator I j) :
    (Fintype.card W : FixedPoints.subring R W) * x ∈ (cplx L hN).QuotientCohomologyAnnihilator ⊥ j := by
  rintro ⟨_, m, rfl⟩ hv
  have hv' : weylSum₂ L j m ∈ L.C₁.Z I j := by
    simp only [Cx.Z, Submodule.bot_smul] at hv
    exact (Submodule.Quotient.mk_eq_zero (I • ⊤ : Submodule R (L.C₁.X (j + 1)))).1 (congrArg Subtype.val hv)
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hx _ hv')
  have h1 : ((Fintype.card W : R) * x) • weylSum₂ L j m - weylSum₂ L j p ∈ (I • ⊤ : Submodule R (L.C₁.X j)) := by
    have a1 := nrm_smul L hN j x x.2 (weylSum₂ L j m)
    have a2 := Submodule.smul_mem _ (x : R) (nrm_nrm L hN j m)
    have a3 := nrm_pres L hN hI j hq
    rw [← e, map_add] at a1
    convert sub_mem (sub_mem a3 a1) a2 using 1
    rw [smul_sub, mul_comm, mul_smul]; abel
  have h2 : ((Fintype.card W : FixedPoints.subring R W) * x) • weylSumClass L hN j m = weylSumClass L hN j p := by
    apply Subtype.ext
    refine (Submodule.Quotient.eq _).2 ?_
    simpa [Subring.smul_def] using h1
  refine Submodule.mem_sup_left (h2 ▸ ?_ : _ • weylSumClass L hN j m ∈ _)
  cases j with
  | zero =>
    have : p = 0 := hp
    subst this
    apply Subtype.ext
    show Submodule.Quotient.mk (weylSum₂ L 0 0) = 0
    simp
  | succ j =>
    obtain ⟨u, rfl⟩ := hp
    exact ⟨weylSumClass L hN j u, Subtype.ext (congrArg Submodule.Quotient.mk (nrm_d L j u).symm)⟩
end NormFunctor.NormComplexTransfer

namespace NormFunctor.C
open PatchingPushPull NormQuotientLift NormLiftInjectiveSurjective NormComplexTransfer
theorem normCM : ComplexOfNorms := by
  intro A R 𝕋 ι W _ _ _ _ _ _ _ _ _ _ a α M δ L P 𝔫 𝔟 ϖ v r b c α' hα ⟨Φ⟩ hc hb h𝔫 _ hn hP hN hF
  have hN' : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P ⊔ 𝔟.map (α.comp a) := hN.trans le_sup_left
  choose ψ hψ using exLift L hN
  let φ : ∀ j, L.C₀.X j →+ (cplx L hN').X j := fun j =>
    { toFun := fun y => ⟨Submodule.Quotient.mk (ψ j y), by
        obtain ⟨x, hx⟩ := (hψ j).nrmW y
        exact ⟨x, ((Submodule.Quotient.eq _).2 (Submodule.smul_mono le_sup_left le_rfl hx)).symm⟩⟩
      map_zero' := Subtype.ext (congrArg Submodule.Quotient.mk (map_zero _))
      map_add' := fun _ _ => Subtype.ext (congrArg Submodule.Quotient.mk (map_add _ _ _)) }
  have hs : ∀ j, Function.Surjective (φ j) := by
    rintro j ⟨_, x, rfl⟩
    obtain ⟨y, hy⟩ := onto L Φ hc hb hn hP hN hF (hψ j) x
    exact ⟨y, Subtype.ext ((Submodule.Quotient.eq _).2 hy).symm⟩
  have hl : ∀ j t y, φ j (a t • y) = (α'.comp a) t • φ j y := by
    intro j t y
    apply Subtype.ext
    show Submodule.Quotient.mk (ψ j (a t • y)) = Submodule.Quotient.mk ((α' (a t) : R) • ψ j y)
    rw [(hψ j).lin, hα]
  have hk : ∀ j y, φ j y = 0 ↔ y ∈ (𝔟.map a • ⊤ : Submodule 𝕋 (L.C₀.X j)) := by
    intro j y
    constructor
    · intro h
      exact mem_map_smul_top_of_map_mem_elimI_sup L hn h𝔫 hF (hψ j) 𝔟 y ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h))
    · intro h
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mono le_sup_right le_rfl
        (push a (α.comp a) 𝔟 (ψ j) (hψ j).lin h)))
  refine ⟨cplx L hN', fun j => ?_, fun 𝔠 h𝔠 => ?_, transfer L hN' (stable L hP 𝔟)⟩
  · obtain ⟨κ, u, hu⟩ := L.free₀ j
    let g : L.C₀.X j →+ (κ →₀ A ⧸ 𝔟) :=
      (Finsupp.mapRange.addMonoidHom (Ideal.Quotient.mk 𝔟).toAddMonoidHom).comp u.toAddMonoidHom
    have hg : ∀ y k, g y k = Ideal.Quotient.mk 𝔟 (u y k) := fun y k => by simp [g]
    obtain ⟨u', hu'⟩ := twoSurj (φ j) (hs j) g
      ((Finsupp.mapRange_surjective _ (map_zero _) Ideal.Quotient.mk_surjective).comp u.surjective) (fun y => by
        rw [hk, Finsupp.ext_iff]
        simp only [hg, Finsupp.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
        rw [← coord]
        constructor
        · intro h
          have := push a (RingHom.id A) 𝔟 u.toAddMonoidHom hu h
          rwa [Ideal.map_id] at this
        · intro h
          rw [← Ideal.map_id 𝔟] at h
          obtain ⟨v, hv, e⟩ := pull a (RingHom.id A) 𝔟 u.toAddMonoidHom u.surjective hu h
          rwa [← u.injective e])
    refine ⟨κ, u', fun t w => ?_⟩
    obtain ⟨y, rfl⟩ := hs j w
    rw [← hl, hu', hu']
    ext k
    rw [Finsupp.smul_apply, hg, hg, hu]
    rfl
  · have hI : ∀ j y, φ j y ∈ (𝔠.map (α'.comp a) • ⊤ : Submodule (FixedPoints.subring R W) ((cplx L hN').X j)) ↔
        y ∈ (𝔠.map a • ⊤ : Submodule 𝕋 (L.C₀.X j)) := by
      intro j y
      refine ⟨fun h => ?_, push a (α'.comp a) 𝔠 (φ j) (hl j)⟩
      obtain ⟨y', h', e⟩ := pull a (α'.comp a) 𝔠 (φ j) (hs j) (hl j) h
      have : y - y' ∈ (𝔟.map a • ⊤ : Submodule 𝕋 (L.C₀.X j)) := by rw [← hk, map_sub, e, sub_self]
      simpa using add_mem (Submodule.smul_mono (Ideal.map_mono (le_sup_right.trans h𝔠)) le_rfl this) h'
    have hE : ∀ j (w : (cplx L hN').X j) (m : L.C₁.X j), Subtype.val w = Submodule.Quotient.mk m →
        m ∈ (diamondAugmentationIdeal δ • ⊤ : Submodule R (L.C₁.X j)) →
        w ∈ (𝔠.map (α'.comp a) • ⊤ : Submodule (FixedPoints.subring R W) ((cplx L hN').X j)) := by
      intro j w m e hm
      obtain ⟨y, rfl⟩ := hs j w
      refine (hI j y).2 (back L hn (le_sup_left.trans h𝔠) (hψ j) y ?_)
      have h1 := Submodule.smul_mono (sup_le_sup_left (Ideal.map_mono (le_sup_right.trans h𝔠)) _) le_rfl
        ((Submodule.Quotient.eq _).1 e)
      have h2 : m ∈ ((diamondEliminationIdeal δ P ⊔ 𝔠.map (α.comp a)) • ⊤ : Submodule R (L.C₁.X j)) := by
        rw [supEq hn (le_sup_left.trans h𝔠)]
        exact Submodule.smul_mono le_sup_left le_rfl hm
      simpa using add_mem h1 h2
    have hd : ∀ j y, φ (j + 1) (L.C₀.d j y) - (cplx L hN').d j (φ j y) ∈
        (𝔠.map (α'.comp a) • ⊤ : Submodule (FixedPoints.subring R W) ((cplx L hN').X (j + 1))) := by
      intro j y
      refine hE _ _ (ψ (j + 1) (L.C₀.d j y) - L.C₁.d j (ψ j y)) rfl ((Submodule.Quotient.eq _).1 ?_)
      rw [← (hψ _).inc]
      exact L.inc_d j y _ ((hψ j).inc y)
    refine fun j => ⟨CohomologyAnnihilatorComparison.nonempty_cohomology_equiv _ _ _ _ φ hs hI hd j, fun f => CohomologyAnnihilatorComparison.annIff _ _ _ _ φ hs hI hd j f _ fun y => ?_⟩
    refine hE _ _ (ψ j (f • y) - (α' f : R) • ψ j y) rfl ((Submodule.Quotient.eq _).1 ?_)
    rw [← (hψ _).inc, L.inc_smul, hα, (hψ j).inc, Submodule.Quotient.mk_smul]
end NormFunctor.C
end
end
