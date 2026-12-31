import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
section

noncomputable section
namespace ChangeOfWeight
namespace PlainFunctorLocalLength

variable {T : Type} [CommRing T]

def commonAnnihilator {ι : Type} (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module T (X i)] : Ideal T :=
  ⨅ i, Module.annihilator T (X i)

theorem mem_commonAnnihilator {ι : Type} (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module T (X i)] (x : T) :
    x ∈ commonAnnihilator X ↔ ∀ i (v : X i), x • v = 0 := by
  simp [commonAnnihilator, Submodule.mem_iInf, Module.mem_annihilator]

theorem lift_pt {R : Type} [CommRing R] (S : Subring T) (I : Ideal T)
    (hI : ∀ x : T, ∃ s ∈ S, x - s ∈ I) (z : T →+* R) (ξ : Ideal T) [ξ.IsPrime]
    (hξz : ξ ≤ RingHom.ker z) (hSI : ∀ s ∈ S, s ∈ I → s ∈ ξ) :
    ∃ (z' : T →+* R) (ξ' : Ideal T) (_ : ξ'.IsPrime), I ≤ ξ' ∧ ξ' ≤ RingHom.ker z' ∧
      (∀ s ∈ S, z' s = z s) ∧ (∀ s ∈ S, s ∈ ξ' ↔ s ∈ ξ) := by
  let φ : S →+* T ⧸ I := (Ideal.Quotient.mk I).comp S.subtype
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, hs, hx⟩ := hI x
    refine ⟨⟨s, hs⟩, ?_⟩
    simp only [φ, RingHom.comp_apply, Subring.subtype_apply]
    rw [Ideal.Quotient.eq, ← neg_sub]
    exact I.neg_mem hx
  let e := RingHom.quotientKerEquivOfSurjective hφ
  let θ : T →+* S ⧸ RingHom.ker φ := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have hθs : ∀ s : S, θ s = Ideal.Quotient.mk (RingHom.ker φ) s := by
    intro s
    show e.symm (Ideal.Quotient.mk I s) = _
    rw [RingEquiv.symm_apply_eq]
    rfl
  have hk : RingHom.ker φ ≤ ξ.comap S.subtype := by
    intro s hs
    rw [RingHom.mem_ker] at hs
    simp only [φ, RingHom.comp_apply, Subring.subtype_apply, Ideal.Quotient.eq_zero_iff_mem] at hs
    exact hSI s s.2 hs
  let zh : S ⧸ RingHom.ker φ →+* R := Ideal.Quotient.lift (RingHom.ker φ) (z.comp S.subtype)
    (fun s hs => by
      have := hξz (hk hs)
      simpa [RingHom.mem_ker] using this)
  let J : Ideal (S ⧸ RingHom.ker φ) := (ξ.comap S.subtype).map (Ideal.Quotient.mk _)
  have hJp : J.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hk)
  have hJ : ∀ s : S, Ideal.Quotient.mk (RingHom.ker φ) s ∈ J ↔ (s : T) ∈ ξ := by
    intro s
    rw [← Ideal.mem_comap, Ideal.comap_map_mk hk, Ideal.mem_comap, Subring.subtype_apply]
  refine ⟨zh.comp θ, J.comap θ, Ideal.comap_isPrime θ J, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Ideal.mem_comap]
    have : θ x = 0 := by
      show e.symm (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    rw [this]
    exact J.zero_mem
  · intro x hx
    rw [Ideal.mem_comap] at hx
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (θ x)
    rw [← hs', hJ] at hx
    rw [RingHom.mem_ker, RingHom.comp_apply, ← hs']
    simp only [zh, Ideal.Quotient.lift_mk, RingHom.comp_apply, Subring.subtype_apply]
    exact hξz hx
  · intro s hs
    rw [RingHom.comp_apply, show s = ((⟨s, hs⟩ : S) : T) from rfl, hθs]
    simp [zh, Ideal.Quotient.lift_mk]
  · intro s hs
    rw [Ideal.mem_comap, show s = ((⟨s, hs⟩ : S) : T) from rfl, hθs, hJ]

end PlainFunctorLocalLength
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PlainFunctorLocalLength

variable {T : Type} [CommRing T]

theorem iff_of_sub_mem (ξ : Ideal T) {x s : T} (h : x - s ∈ ξ) : x ∈ ξ ↔ s ∈ ξ := by
  constructor
  · intro hx
    have := ξ.sub_mem hx h
    simpa using this
  · intro hs
    have := ξ.add_mem h hs
    simpa using this

theorem lengthAtPrime_of_subsingleton (ξ : Ideal T) [hξ : ξ.IsPrime] (X : Type) [AddCommGroup X] [Module T X]
    [Subsingleton X] : lgP ξ X = 0 := by
  rw [lengthAtPrime_eq_zero_iff]
  intro m
  refine ⟨1, fun h => hξ.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  rw [Subsingleton.elim m 0, smul_zero]

theorem thru {Ob : Type 1} (S : Subring T) (𝒦 : DeltaFunctor T Ob) (V : Ob) (ξ : Ideal T)
    (hK : ∀ x : T, ∃ s ∈ S, ∀ j (v : 𝒦.K j V), x • v = s • v)
    (hI : commonAnnihilator (fun j => 𝒦.K j V) ≤ ξ) :
    ∀ x : T, ∃ s ∈ S, (∀ j (v : 𝒦.K j V), x • v = s • v) ∧ x - s ∈ ξ ∧ (x ∈ ξ ↔ s ∈ ξ) := by
  intro x
  obtain ⟨s, hs, hxs⟩ := hK x
  have h1 : x - s ∈ ξ := by
    apply hI
    rw [mem_commonAnnihilator]
    intro j v
    rw [sub_smul, hxs j v, sub_self]
  exact ⟨s, hs, hxs, h1, iff_of_sub_mem ξ h1⟩

theorem core {Ob : Type 1} (S : Subring T) (𝒦₀ 𝒦 : DeltaFunctor T Ob) (V₀ Vy : Ob)
    (hM : ∀ x : T, ∃ s ∈ S, ∀ j (v : 𝒦₀.K j V₀), x • v = s • v)
    (hK : ∀ x : T, ∃ s ∈ S, ∀ j (v : 𝒦.K j Vy), x • v = s • v)
    (hK0 : Subsingleton (𝒦.K 0 Vy))
    (N C : ∀ j, Submodule T (𝒦₀.K j V₀)) (Ψ : ∀ j, 𝒦.K (j + 1) Vy ≃+ N j)
    (hNC : ∀ j, IsCompl (N j) (C j))
    (hΨ : ∀ j, ∀ s ∈ S, ∀ v, ((Ψ j (s • v) : N j) : 𝒦₀.K j V₀) = s • (Ψ j v : 𝒦₀.K j V₀))
    (ξ ξ' : Ideal T) [ξ.IsPrime] [ξ'.IsPrime]
    (hIM : commonAnnihilator (fun j => 𝒦₀.K j V₀) ≤ ξ) (hIK : commonAnnihilator (fun j => 𝒦.K j Vy) ≤ ξ')
    (hS : ∀ s ∈ S, s ∈ ξ ↔ s ∈ ξ') (hC : ∀ j, lgP ξ (C j) = 0) :
    (∀ j, lgP ξ' (𝒦.K (j + 1) Vy) = lgP ξ (𝒦₀.K j V₀)) ∧ lgP ξ' (𝒦.K 0 Vy) = 0 ∧
      ringKrullDim (T ⧸ ξ) = ringKrullDim (T ⧸ ξ') := by
  have tM := thru S 𝒦₀ V₀ ξ hM hIM
  have tK := thru S 𝒦 Vy ξ' hK hIK
  refine ⟨fun j => ?_, lengthAtPrime_of_subsingleton ξ' _, ?_⟩
  · rw [lengthAtPrime_eq_of_isCompl ξ _ (N j) (C j) (hNC j) (hC j)]
    refine lengthAtPrime_eq_of_addEquiv S ξ' ξ _ _ ?_ ?_ (fun s hs => (hS s hs).symm) (Ψ j) ?_
    · intro x
      obtain ⟨s, hs, h1, -, h3⟩ := tK x
      exact ⟨s, hs, h1 (j + 1), h3⟩
    · intro x
      obtain ⟨s, hs, h1, -, h3⟩ := tM x
      refine ⟨s, hs, fun v => Subtype.ext ?_, h3⟩
      rw [Submodule.coe_smul, Submodule.coe_smul, h1 j]
    · intro s hs v
      apply Subtype.ext
      rw [hΨ j s hs v, Submodule.coe_smul]
  · exact dim_eq S ξ ξ' (fun x => (tM x).imp fun s h => ⟨h.1, h.2.2.1⟩)
      (fun x => (tK x).imp fun s h => ⟨h.1, h.2.2.1⟩) hS

theorem sum_range_eq (f : ℕ → ℤ) (a b : ℕ) (ha : ∀ j, a ≤ j → f j = 0) (hb : ∀ j, b ≤ j → f j = 0) :
    ∑ j ∈ Finset.range a, f j = ∑ j ∈ Finset.range b, f j := by
  rcases le_total a b with hab | hab
  · apply Finset.sum_subset (Finset.range_subset_range.2 hab)
    intro j _ hj
    exact ha j (by simpa using hj)
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.2 hab)
    intro j _ hj
    exact hb j (by simpa using hj)

theorem chi_neg {Ob : Type 1} (𝒦₀ 𝒦 : DeltaFunctor T Ob) (V₀ Vy : Ob) (ξ ξ' : Ideal T) [ξ.IsPrime] [ξ'.IsPrime]
    (hl : ∀ j, lgP ξ' (𝒦.K (j + 1) Vy) = lgP ξ (𝒦₀.K j V₀)) (h0 : lgP ξ' (𝒦.K 0 Vy) = 0) :
    𝒦.chi ξ' Vy = - 𝒦₀.chi ξ V₀ := by
  unfold DeltaFunctor.chi alternatingLength
  rw [Finset.sum_range_succ', h0]
  simp only [hl, pow_succ, ENat.toNat_zero, Nat.cast_zero, mul_zero, add_zero]
  rw [← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
  simp only [mul_neg, mul_one, neg_mul, neg_neg]
  apply sum_range_eq
  · intro j hj
    have := 𝒦.top (j + 1) Vy (by omega)
    rw [← hl j, lengthAtPrime_of_subsingleton]
    simp
  · intro j hj
    have := 𝒦₀.top j V₀ (by omega)
    rw [lengthAtPrime_of_subsingleton]
    simp

end PlainFunctorLocalLength
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PlainFunctorLocalLength

theorem chi_ex {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (V : Ob) (ξ : Ideal T) [ξ.IsPrime]
    (h : 𝒦.chi ξ V ≠ 0) : ∃ j, lgP ξ (𝒦.K j V) ≠ 0 := by
  by_contra hn
  simp only [not_exists, not_not] at hn
  apply h
  unfold DeltaFunctor.chi alternatingLength
  simp [hn]

theorem z_w {T : Type} [CommRing T] (p : ℕ) [Fact p.Prime] (z : T →+* AutomorphyLiftingStatement.Ql p) (uT u0 : T) (hu : IsUnit u0) :
    z (↑(hu.unit⁻¹) * uT - 1) = z uT / z u0 - 1 := by
  have h1 : z (↑(hu.unit⁻¹) : T) * z u0 = 1 := by
    rw [← map_mul, IsUnit.val_inv_mul, map_one]
  rw [map_sub, map_mul, map_one, eq_inv_of_mul_eq_one_left h1, div_eq_inv_mul]

end PlainFunctorLocalLength

open PlainFunctorLocalLength in
theorem plainConeAlgebraComparison_holds : T.PlainConeAlgebraComparison := by
  intro T A _ _ Ob 𝒦₀ 𝒦 V₀ Vy α p _ A₀ yA S uT u0 δ hu _ _ _ huT hinv _ _ hy hM hK hK0 hdisc hΨall
  choose N C Ψ hNC hΨS hΨy hC using hΨall
  have hwS : (↑(hu.unit⁻¹) * uT - 1 : T) ∈ S := S.sub_mem (S.mul_mem hinv huT) S.one_mem
  have hyw : α yA - (↑(hu.unit⁻¹) * uT - 1) ∈ commonAnnihilator (fun j => 𝒦.K j Vy) := by
    rw [mem_commonAnnihilator]
    intro j v
    cases j with
    | zero => exact Subsingleton.elim _ _
    | succ j =>
      apply (Ψ j).injective
      apply Subtype.ext
      rw [map_zero, Submodule.coe_zero, sub_smul, map_sub, Submodule.coe_sub, hΨy j v,
        hΨS j _ hwS v, sub_self]
  have hIKs : ∀ x : T, ∃ s ∈ S, x - s ∈ commonAnnihilator (fun j => 𝒦.K j Vy) := by
    intro x
    obtain ⟨s, hs, hxs⟩ := hK x
    exact ⟨s, hs, (mem_commonAnnihilator _ _).2 fun j v => by rw [sub_smul, hxs j v, sub_self]⟩
  have hIMs : ∀ x : T, ∃ s ∈ S, x - s ∈ commonAnnihilator (fun j => 𝒦₀.K j V₀) := by
    intro x
    obtain ⟨s, hs, hxs⟩ := hM x
    exact ⟨s, hs, (mem_commonAnnihilator _ _).2 fun j v => by rw [sub_smul, hxs j v, sub_self]⟩
  have hyz : ∀ (z : T →+* AutomorphyLiftingStatement.Ql p) (ξ : Ideal T), commonAnnihilator (fun j => 𝒦.K j Vy) ≤ ξ → ξ ≤ RingHom.ker z →
      z (α yA) = z (↑(hu.unit⁻¹) * uT - 1) := by
    intro z ξ h1 h2
    have := h2 (h1 hyw)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  refine ⟨?_, ?_⟩
  · intro z _ hzd hG
    obtain ⟨ξ, hξp, hξz, hδ, hfin, hchi⟩ := hG
    have hCv : ∀ j, lgP ξ (C j) = 0 := fun j => hC j z ξ hξp hξz hzd
    obtain ⟨j0, hj0⟩ := chi_ex 𝒦₀ V₀ ξ hchi
    have hN0 : lgP ξ (N j0) ≠ 0 := by
      rwa [← lengthAtPrime_eq_of_isCompl ξ _ (N j0) (C j0) (hNC j0) (hCv j0)]
    have hIM : commonAnnihilator (fun j => 𝒦₀.K j V₀) ≤ ξ := fun x hx =>
      mem_of_lengthAtPrime_ne_zero ξ _ hj0 x ((mem_commonAnnihilator _ x).1 hx j0)
    have hSI : ∀ s ∈ S, s ∈ commonAnnihilator (fun j => 𝒦.K j Vy) → s ∈ ξ := by
      intro s hs hsa
      refine mem_of_lengthAtPrime_ne_zero ξ _ hN0 s fun n => ?_
      have e : n = Ψ j0 ((Ψ j0).symm n) := ((Ψ j0).apply_symm_apply n).symm
      rw [e]
      apply Subtype.ext
      rw [Submodule.coe_smul, ← hΨS j0 s hs, (mem_commonAnnihilator _ s).1 hsa (j0 + 1), map_zero]
    obtain ⟨z', ξ', hξ'p, hIK, hξ'z, hzz, hSξ⟩ := lift_pt S _ hIKs z ξ hξz hSI
    obtain ⟨hl, h0, hd⟩ := core S 𝒦₀ 𝒦 V₀ Vy hM hK hK0 N C Ψ hNC hΨS ξ ξ' hIM hIK
      (fun s hs => (hSξ s hs).symm) hCv
    refine ⟨z', hzz, ?_, ξ', hξ'p, hξ'z, ?_, ?_, ?_⟩
    · rw [hyz z' ξ' hIK hξ'z, map_sub, map_mul, map_one, hzz _ hinv, hzz _ huT, ← z_w p z uT u0 hu,
        map_sub, map_mul, map_one]
    · rw [← hd]; exact hδ
    · intro j
      cases j with
      | zero => rw [h0]; simp
      | succ j => rw [hl j]; exact hfin j
    · rw [chi_neg 𝒦₀ 𝒦 V₀ Vy ξ ξ' hl h0]
      exact neg_ne_zero.2 hchi
  · intro z' hG
    obtain ⟨ξ', hξ'p, hξ'z, hδ, hfin, hchi⟩ := hG
    obtain ⟨k, hk⟩ := chi_ex 𝒦 Vy ξ' hchi
    have hIK : commonAnnihilator (fun j => 𝒦.K j Vy) ≤ ξ' := fun x hx =>
      mem_of_lengthAtPrime_ne_zero ξ' _ hk x ((mem_commonAnnihilator _ x).1 hx k)
    have hd' := hdisc z' ξ' hξ'p hξ'z ⟨k, hk⟩
    cases k with
    | zero => exact absurd (lengthAtPrime_of_subsingleton ξ' _) hk
    | succ j0 =>
    have hSI : ∀ s ∈ S, s ∈ commonAnnihilator (fun j => 𝒦₀.K j V₀) → s ∈ ξ' := by
      intro s hs hsa
      refine mem_of_lengthAtPrime_ne_zero ξ' _ hk s fun v => ?_
      apply (Ψ j0).injective
      apply Subtype.ext
      rw [hΨS j0 s hs, (mem_commonAnnihilator _ s).1 hsa j0, map_zero, Submodule.coe_zero]
    obtain ⟨z, ξ, hξp, hIM, hξz, hzz, hSξ⟩ := lift_pt S _ hIMs z' ξ' hξ'z hSI
    have hzy : z (α yA) = 0 := hξz (hIM ((mem_commonAnnihilator _ _).2 fun j v => hy j v))
    have hzw : z uT / z u0 - 1 = z' (α yA) := by
      rw [hyz z' ξ' hIK hξ'z, ← z_w p z uT u0 hu, map_sub, map_mul, map_one, map_sub, map_mul, map_one,
        hzz _ hinv, hzz _ huT]
    have hzd : ‖z uT / z u0 - 1‖ < 1 := by rw [hzw]; exact hd'
    have hCv : ∀ j, lgP ξ (C j) = 0 := fun j => hC j z ξ hξp hξz hzd
    obtain ⟨hl, h0, hd⟩ := core S 𝒦₀ 𝒦 V₀ Vy hM hK hK0 N C Ψ hNC hΨS ξ ξ' hIM hIK hSξ hCv
    refine ⟨z, hzz, hzy, ξ, hξp, hξz, ?_, ?_, ?_⟩
    · rw [hd]; exact hδ
    · intro j
      rw [← hl j]; exact hfin (j + 1)
    · intro h
      apply hchi
      rw [chi_neg 𝒦₀ 𝒦 V₀ Vy ξ ξ' hl h0, h, neg_zero]

end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PowerSeries
open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace PowerSeriesModuleOperator
abbrev PowerSeriesBaseChange (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type := R⟦X⟧ ⊗[R] M
def phi {R : Type} [CommRing R] (a u : R) : R⟦X⟧ := C a - C u * X
end PowerSeriesModuleOperator

namespace T
def PowerSeriesBoundedTorsion₂ : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (a u : R) (M : Type) [AddCommGroup M] [Module R M]
  [Module.Finite R M], ∃ N : ℕ, ∀ f : PowerSeriesModuleOperator.PowerSeriesBaseChange R M, PowerSeriesModuleOperator.phi a u • f = 0 → (C u ^ N : R⟦X⟧) • f = 0

def PowerSeriesQuotientLength : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (a u : R) (ξ' : Ideal R⟦X⟧) [ξ'.IsPrime],
  PowerSeriesModuleOperator.phi a u ∈ ξ' → (C u : R⟦X⟧) ∉ ξ' →
  ∃ e : ℕ∞, e ≠ 0 ∧
    ((∀ Q : Ideal R⟦X⟧, Q.IsPrime → (ξ'.comap (C : R →+* R⟦X⟧)).map (C : R →+* R⟦X⟧) ≤ Q → PowerSeriesModuleOperator.phi a u ∈ Q →
      Q ≤ ξ' → Q = ξ') → e < ⊤) ∧
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      lgP ξ' (Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R M)) = lgP (ξ'.comap (C : R →+* R⟦X⟧)) M * e

def PowerSeriesGoingDown : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (a u : R) (q : Ideal R) [q.IsPrime]
  (ξ' : Ideal R⟦X⟧) [ξ'.IsPrime], PowerSeriesModuleOperator.phi a u ∈ ξ' → (C u : R⟦X⟧) ∉ ξ' → q.map (C : R →+* R⟦X⟧) ≤ ξ' →
  (∀ Q : Ideal R⟦X⟧, Q.IsPrime → q.map (C : R →+* R⟦X⟧) ≤ Q → PowerSeriesModuleOperator.phi a u ∈ Q → Q ≤ ξ' → Q = ξ') →
  ξ'.comap (C : R →+* R⟦X⟧) = q

def PowerSeriesDimensionBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A' : CompleteNoetherianLocalAlgebra E) (R : Type) [CommRing R] [Algebra A'.R R]
  [Module.Finite A'.R R] (a u : R) (ξ' : Ideal R⟦X⟧) [ξ'.IsPrime], FiniteDimensional ℚ_[l] E →
  PowerSeriesModuleOperator.phi a u ∈ ξ' → (C u : R⟦X⟧) ∉ ξ' → ((l : ℕ) : R⟦X⟧) ∉ ξ' →
  ringKrullDim (Localization.Away ((l : ℕ) : R⟦X⟧ ⧸ ξ')) ≤
    ringKrullDim (Localization.Away ((l : ℕ) : R ⧸ ξ'.comap (C : R →+* R⟦X⟧))) ∧
  ((∀ Q : Ideal R⟦X⟧, Q.IsPrime → (ξ'.comap (C : R →+* R⟦X⟧)).map (C : R →+* R⟦X⟧) ≤ Q → PowerSeriesModuleOperator.phi a u ∈ Q →
      Q ≤ ξ' → Q = ξ') →
    ringKrullDim (Localization.Away ((l : ℕ) : R⟦X⟧ ⧸ ξ')) =
      ringKrullDim (Localization.Away ((l : ℕ) : R ⧸ ξ'.comap (C : R →+* R⟦X⟧))))

def PowerSeriesPointExtension₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A' : CompleteNoetherianLocalAlgebra E) (R : Type) [CommRing R] [Algebra A'.R R]
  [Module.Finite A'.R R] (a u : R) (z : R →+* Ql l), FiniteDimensional ℚ_[l] E →
  (∀ o : OE E, z (algebraMap A'.R R (algebraMap (OE E) A'.R o)) = (o : Ql l)) → z u ≠ 0 → ‖z a / z u‖ < 1 →
  ∃ z' : R⟦X⟧ →+* Ql l, z'.comp (C : R →+* R⟦X⟧) = z ∧ z' X = z a / z u

def LengthTransferUpToTorsion : Prop := ∀ (G R : Type) [CommRing G] [CommRing R] (p : ℕ) (π : G →+* R) (K N : Type) [AddCommGroup K]
  [Module (Localization.Away ((p : ℕ) : G)) K] [AddCommGroup N] [Module R N] (κ : N →+ K),
  Function.Surjective π → (∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v) →
  (∀ v, κ v = 0 → ∃ k : ℕ, ((p : R) ^ k) • v = 0) →
  (∀ x, ∃ (k : ℕ) (v : N), κ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x) →
  ∀ (P : Ideal (Localization.Away ((p : ℕ) : G))) [P.IsPrime] (Q : Ideal R) [Q.IsPrime],
    Q.comap π = P.comap (algebraMap G _) → lgP P K = lgP Q N

def DimensionTransferUpToTorsion : Prop := ∀ (G R : Type) [CommRing G] [CommRing R] (p : ℕ) (π : G →+* R), Function.Surjective π →
  ∀ (P : Ideal (Localization.Away ((p : ℕ) : G))) [P.IsPrime] (Q : Ideal R) [Q.IsPrime],
    Q.comap π = P.comap (algebraMap G _) →
    ringKrullDim (Localization.Away ((p : ℕ) : G) ⧸ P) = ringKrullDim (Localization.Away ((p : ℕ) : R ⧸ Q))

def PatchedOperatorRingIdentification : Prop := PiCone → PiPow → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A' : CompleteNoetherianLocalAlgebra E) (Δ Tp : Type) [Monoid Δ] [One Tp]
  (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A'.R Δ Tp U) (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A'.R Δ)) (t : Tp) (u₀ yA : A'.R)
  (Vy V₀ : ProfiniteCoefficientModule A'.R Δ) (A₀ : Subring A'.R) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)),
  FiniteDimensional ℚ_[l] E → LocalizedLimitAnnihilation.Hyp 𝔇 l 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV →
  (∀ j, ∃ (s : Finset (Pk.PlainCohomologyLimit 𝔇 V₀ j)) (c : ℕ), ∀ x : Pk.PlainCohomologyLimit 𝔇 V₀ j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V₀ j → A'.R,
    (((l : ℕ) : ∀ n, 𝔇.H n) ^ c) • x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y) →
  IsUnit (𝔇.alg l u₀) →
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra A'.R R) (_ : Module.Finite A'.R R) (N : ℕ → Type)
    (_ : ∀ j, AddCommGroup (N j)) (_ : ∀ j, Module R (N j)) (_ : ∀ j, Module.Finite R (N j))
    (π : (∀ n, 𝔇.H n) →+* R) (ρ : (∀ n, 𝔇.H n) →+* R⟦X⟧),
    Function.Surjective π ∧ Function.Surjective ρ ∧
    (∀ a : A'.R, π (fun n => 𝔇.s n a) = algebraMap A'.R R a) ∧
    (∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) → ρ g = C (π g)) ∧
    ρ (fun n => 𝔇.s n yA) = X ∧ (∀ g, constantCoeff (ρ g) = π g) ∧
    (∀ j, ∃ κ₀ : N j →+ 𝒦₀.K j V₀, (∀ g v, κ₀ (π g • v) = algebraMap _ (𝔇.Tr l) g • κ₀ v) ∧
      (∀ v, κ₀ v = 0 → ∃ k : ℕ, ((l : R) ^ k) • v = 0) ∧
      ∀ x, ∃ (k : ℕ) (v : N j), κ₀ v = (((l : ℕ) : 𝔇.Tr l) ^ k) • x) ∧
    (∀ j, ∃ κ : Quo (ρ fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j)) →+ 𝒦.K (j + 1) Vy,
      (∀ g v, κ (ρ g • v) = algebraMap _ (𝔇.Tr l) g • κ v) ∧
      (∀ v, κ v = 0 → ∃ k : ℕ, ((l : R⟦X⟧) ^ k) • v = 0) ∧
      ∀ x, ∃ (k : ℕ) (v : Quo (ρ fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j))), κ v = (((l : ℕ) : 𝔇.Tr l) ^ k) • x) ∧
    Subsingleton (𝒦.K 0 Vy)
end T
end ChangeOfWeight
end
end
section

open PowerSeries

noncomputable section
namespace ChangeOfWeight
namespace CommonAnnihilator₂

section
variable {G R : Type} [CommRing G] [CommRing R] (l : ℕ)

theorem kill_of {K N : Type} [AddCommGroup K] [Module (Localization.Away ((l : ℕ) : G)) K] [AddCommGroup N]
    [Module R N] (π : G →+* R) (κ : N →+ K)
    (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ v)
    (hs : ∀ x, ∃ (k : ℕ) (v : N), κ v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (g : G) (hg : π g = 0) (x : K) : algebraMap G (Localization.Away ((l : ℕ) : G)) g • x = 0 := by
  obtain ⟨k, v, hv⟩ := hs x
  have hu : IsUnit (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ((l : ℕ) : G)) ((l : ℕ) : G)
    rw [map_natCast] at h
    exact h.pow k
  have h1 : (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • (algebraMap G (Localization.Away ((l : ℕ) : G)) g • x) = 0 := by
    rw [smul_comm, ← hv, ← hκ, hg, zero_smul, map_zero]
  obtain ⟨w, hw⟩ := hu
  have h2 := congrArg (fun y => ((w⁻¹ : (Localization.Away ((l : ℕ) : G))ˣ) : Localization.Away ((l : ℕ) : G)) • y) h1
  simp only [smul_zero] at h2
  rw [← hw, smul_smul, Units.inv_mul, one_smul] at h2
  exact h2

theorem ker_le {K N : Type} [AddCommGroup K] [Module (Localization.Away ((l : ℕ) : G)) K] [AddCommGroup N]
    [Module R N] (π : G →+* R) (κ : N →+ K)
    (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ v)
    (hs : ∀ x, ∃ (k : ℕ) (v : N), κ v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (P : Ideal (Localization.Away ((l : ℕ) : G))) [P.IsPrime] (hP : lgP P K ≠ 0) :
    RingHom.ker π ≤ P.comap (algebraMap G _) := by
  intro g hg
  rw [Ideal.mem_comap]
  exact PlainFunctorLocalLength.mem_of_lengthAtPrime_ne_zero P K hP _ (kill_of l π κ hκ hs g hg)

end
end CommonAnnihilator₂
namespace CommonAnnihilator₂
section
variable {G R : Type} [CommRing G] [CommRing R] (l : ℕ)

theorem down_prime (π : G →+* R) (hπ : Function.Surjective π) (P₀ : Ideal G) [P₀.IsPrime]
    (h : RingHom.ker π ≤ P₀) : (P₀.map π).IsPrime ∧ (P₀.map π).comap π = P₀ := by
  refine ⟨Ideal.map_isPrime_of_surjective hπ h, ?_⟩
  rw [Ideal.comap_map_of_surjective' π hπ, sup_eq_left.2 h]

theorem up_prime (P₀ : Ideal G) [hP : P₀.IsPrime] (hl : ((l : ℕ) : G) ∉ P₀) :
    (P₀.map (algebraMap G (Localization.Away ((l : ℕ) : G)))).IsPrime ∧
      (P₀.map (algebraMap G (Localization.Away ((l : ℕ) : G)))).comap (algebraMap G _) = P₀ := by
  have hd : Disjoint ((Submonoid.powers ((l : ℕ) : G) : Submonoid G) : Set G) (P₀ : Set G) := by
    rw [Set.disjoint_left]
    rintro x ⟨k, rfl⟩ hx
    exact hl (hP.mem_of_pow_mem k hx)
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint _ _ P₀ hP hd,
    IsLocalization.comap_map_of_isPrime_disjoint _ _ hP hd⟩

theorem le_of_comap (P P' : Ideal (Localization.Away ((l : ℕ) : G)))
    (h : P.comap (algebraMap G _) ≤ P'.comap (algebraMap G _)) : P ≤ P' := by
  rw [← IsLocalization.map_comap (Submonoid.powers ((l : ℕ) : G)) (Localization.Away ((l : ℕ) : G)) P,
    ← IsLocalization.map_comap (Submonoid.powers ((l : ℕ) : G)) (Localization.Away ((l : ℕ) : G)) P']
  exact Ideal.map_mono h

theorem lift_pt {K : Type} [CommRing K] (π : G →+* R) (hπ : Function.Surjective π) (z : G →+* K)
    (h : RingHom.ker π ≤ RingHom.ker z) : ∃ zR : R →+* K, zR.comp π = z := by
  refine ⟨RingHom.liftOfRightInverse π (Function.surjInv hπ) (Function.rightInverse_surjInv hπ) ⟨z, h⟩, ?_⟩
  exact RingHom.liftOfRightInverse_comp π _ _ _

theorem ext_pt {K : Type} [Field K] [CharZero K] (hl : l ≠ 0) (z : G →+* K) :
    ∃ z' : Localization.Away ((l : ℕ) : G) →+* K, z'.comp (algebraMap G _) = z := by
  have hu : IsUnit (z ((l : ℕ) : G)) := by
    rw [map_natCast]; exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hl)
  exact ⟨IsLocalization.Away.lift ((l : ℕ) : G) hu, IsLocalization.Away.lift_comp _ hu⟩

end
end CommonAnnihilator₂

namespace CommonAnnihilator₂
section
variable {T : Type} [CommRing T] {Ob : Type 1}

theorem zero_of_top (𝒦 : DeltaFunctor T Ob) (V : Ob) (ξ : Ideal T) [ξ.IsPrime] (j : ℕ) (hj : 𝒦.D < j) :
    lgP ξ (𝒦.K j V) = 0 := by
  have := 𝒦.top j V hj
  exact PlainFunctorLocalLength.lengthAtPrime_of_subsingleton ξ _

theorem chi_mul (𝒦₀ 𝒦 : DeltaFunctor T Ob) (V₀ Vy : Ob) (ξ ξ' : Ideal T) [ξ.IsPrime] [ξ'.IsPrime] (e : ℕ) (he : e ≠ 0)
    (hl : ∀ j, lgP ξ' (𝒦.K (j + 1) Vy) = lgP ξ (𝒦₀.K j V₀) * (e : ℕ∞)) (h0 : lgP ξ' (𝒦.K 0 Vy) = 0) :
    𝒦.chi ξ' Vy = -(e : ℤ) * 𝒦₀.chi ξ V₀ := by
  unfold DeltaFunctor.chi alternatingLength
  rw [Finset.sum_range_succ', h0]
  simp only [hl, ENat.toNat_mul, ENat.toNat_coe, pow_succ, ENat.toNat_zero, Nat.cast_zero, mul_zero, add_zero,
    pow_zero, Nat.cast_mul]
  rw [Finset.mul_sum]
  have hc : ∀ x, ((-1 : ℤ) ^ x * -1 * (((lgP ξ (𝒦₀.K x V₀)).toNat : ℤ) * (e : ℤ))) =
      -(e : ℤ) * ((-1) ^ x * ((lgP ξ (𝒦₀.K x V₀)).toNat : ℤ)) := fun x => by ring
  simp only [hc]
  apply PlainFunctorLocalLength.sum_range_eq (fun i => -(e : ℤ) * ((-1) ^ i * ((lgP ξ (𝒦₀.K i V₀)).toNat : ℤ)))
  · intro j hj
    have h1 := zero_of_top 𝒦 Vy ξ' (j + 1) (by omega)
    rw [hl j] at h1
    have h2 : lgP ξ (𝒦₀.K j V₀) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd (by exact_mod_cast h) he
    rw [h2]; simp
  · intro j hj
    rw [zero_of_top 𝒦₀ V₀ ξ j (by omega)]; simp

end
theorem lengthAtPrime_congr_prime {T : Type} [CommRing T] {I J : Ideal T} [I.IsPrime] [J.IsPrime] (h : I = J) (M : Type)
    [AddCommGroup M] [Module T M] : lgP I M = lgP J M := by
  subst h; rfl

end CommonAnnihilator₂
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PowerSeries

noncomputable section
namespace ChangeOfWeight
namespace PointTransferForward

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A' : CompleteNoetherianLocalAlgebra E} {G : Type} [CommRing G] {R : Type} [CommRing R]
  [Algebra A'.R R] [Module.Finite A'.R R] {N : ℕ → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
  [∀ j, Module.Finite R (N j)] {Ob : Type 1}

theorem fwd (hL : T.PowerSeriesQuotientLength) (hG : T.PowerSeriesGoingDown) (hD : T.PowerSeriesDimensionBound) (hPt : T.PowerSeriesPointExtension₂) (hTr : T.LengthTransferUpToTorsion) (hTD : T.DimensionTransferUpToTorsion)
    (hE : FiniteDimensional ℚ_[l] E)
    (𝒦₀ 𝒦 : DeltaFunctor (Localization.Away ((l : ℕ) : G)) Ob) (V₀ Vy : Ob) (π : G →+* R) (ρ : G →+* R⟦X⟧) (a u : R)
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (κ₀ : ∀ j, N j →+ 𝒦₀.K j V₀)
    (hκ₀ : ∀ j g v, κ₀ j (π g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ₀ j v)
    (hκ₀k : ∀ j v, κ₀ j v = 0 → ∃ k : ℕ, ((l : R) ^ k) • v = 0)
    (hκ₀s : ∀ j x, ∃ (k : ℕ) (v : N j), κ₀ j v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (κ : ∀ j, Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j)) →+ 𝒦.K (j + 1) Vy)
    (hκ : ∀ j g v, κ j (ρ g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ j v)
    (hκk : ∀ j v, κ j v = 0 → ∃ k : ℕ, ((l : R⟦X⟧) ^ k) • v = 0)
    (hκs : ∀ j x, ∃ (k : ℕ) (v : Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j))),
      κ j v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (hK0 : Subsingleton (𝒦.K 0 Vy))
    (gu ga : G) (hgu : π gu = u) (hga : π ga = a)
    (sA : A'.R →+* G) (hsA : ∀ x, π (sA x) = algebraMap A'.R R x)
    (z : Localization.Away ((l : ℕ) : G) →+* Ql l)
    (hzO : ∀ o : OE E, z (algebraMap G _ (sA (algebraMap (OE E) A'.R o))) = (o : Ql l))
    (hzu : z (algebraMap G _ gu) ≠ 0) (hzd : ‖z (algebraMap G _ ga) / z (algebraMap G _ gu)‖ < 1) (δ : ℕ)
    (hgood : Good 𝒦₀ V₀ (RingHom.ker z) δ) :
    ∃ z' : Localization.Away ((l : ℕ) : G) →+* Ql l,
      (∀ g, ρ g = C (π g) → z' (algebraMap G _ g) = z (algebraMap G _ g)) ∧
      (∀ g, ρ g = X → z' (algebraMap G _ g) = z (algebraMap G _ ga) / z (algebraMap G _ gu)) ∧
      Good 𝒦 Vy (RingHom.ker z') δ := by
  obtain ⟨ξ, hξ, hξz, hdim, hfin, hchi⟩ := hgood
  obtain ⟨j0, hj0⟩ := PlainFunctorLocalLength.chi_ex 𝒦₀ V₀ ξ hchi
  have hker := CommonAnnihilator₂.ker_le l π (κ₀ j0) (hκ₀ j0) (hκ₀s j0) ξ hj0
  obtain ⟨hQ, hQc⟩ := CommonAnnihilator₂.down_prime π hπ (ξ.comap (algebraMap G _)) hker
  set Q := (ξ.comap (algebraMap G (Localization.Away ((l : ℕ) : G)))).map π with hQdef
  have hP0z : ξ.comap (algebraMap G (Localization.Away ((l : ℕ) : G))) ≤
      RingHom.ker (z.comp (algebraMap G _)) := fun g hg => hξz hg
  obtain ⟨zR, hzR⟩ := CommonAnnihilator₂.lift_pt π hπ (z.comp (algebraMap G _)) (hker.trans hP0z)
  have hzRg : ∀ g, zR (π g) = z (algebraMap G _ g) := fun g => by
    rw [← RingHom.comp_apply, hzR, RingHom.comp_apply]
  have hRO : ∀ o : OE E, zR (algebraMap A'.R R (algebraMap (OE E) A'.R o)) = (o : Ql l) := fun o => by
    rw [← hsA, hzRg, hzO]
  have hzRu : zR u ≠ 0 := by rw [← hgu, hzRg]; exact hzu
  have hzRd : ‖zR a / zR u‖ < 1 := by rw [← hgu, ← hga, hzRg, hzRg]; exact hzd
  obtain ⟨z₂, hz₂C, hz₂X⟩ := hPt l E A' R a u zR hE hRO hzRu hzRd
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  obtain ⟨z', hz'⟩ := CommonAnnihilator₂.ext_pt l hl0 (z₂.comp ρ)
  have hz'g : ∀ g, z' (algebraMap G _ g) = z₂ (ρ g) := fun g => by
    rw [← RingHom.comp_apply, hz', RingHom.comp_apply]
  have hz₂C' : ∀ r, z₂ (C r) = zR r := fun r => by rw [← RingHom.comp_apply, hz₂C]
  haveI : IsNoetherianRing R := isNoetherian_of_tower A'.R inferInstance
  haveI := hQ
  have hQR : Q ≤ RingHom.ker zR := Ideal.map_le_iff_le_comap.2 fun g hg => by
    rw [Ideal.mem_comap, RingHom.mem_ker, hzRg]; exact hξz hg
  have hφz : PowerSeriesModuleOperator.phi a u ∈ RingHom.ker z₂ := by
    rw [RingHom.mem_ker, PowerSeriesModuleOperator.phi, map_sub, map_mul, hz₂C', hz₂C', hz₂X, mul_div_cancel₀ _ hzRu, sub_self]
  have hQz : Q.map (C : R →+* R⟦X⟧) ≤ RingHom.ker z₂ := Ideal.map_le_iff_le_comap.2 fun r hr => by
    rw [Ideal.mem_comap, RingHom.mem_ker, hz₂C']; exact hQR hr
  have hIz : Q.map (C : R →+* R⟦X⟧) ⊔ Ideal.span {PowerSeriesModuleOperator.phi a u} ≤ RingHom.ker z₂ :=
    sup_le hQz (Ideal.span_le.2 (Set.singleton_subset_iff.2 hφz))
  haveI : (RingHom.ker z₂).IsPrime := RingHom.ker_isPrime z₂
  obtain ⟨Q', hQ'min, hQ'z⟩ := Ideal.exists_minimalPrimes_le hIz
  haveI hQ'p : Q'.IsPrime := hQ'min.1.1
  have hIQ' := hQ'min.1.2
  have hφQ' : PowerSeriesModuleOperator.phi a u ∈ Q' := hIQ' (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hQCQ' : Q.map (C : R →+* R⟦X⟧) ≤ Q' := le_trans le_sup_left hIQ'
  have hmin : ∀ Q'' : Ideal R⟦X⟧, Q''.IsPrime → Q.map (C : R →+* R⟦X⟧) ≤ Q'' → PowerSeriesModuleOperator.phi a u ∈ Q'' →
      Q'' ≤ Q' → Q'' = Q' := fun Q'' hp h1 h2 h3 =>
    le_antisymm h3 (hQ'min.2 ⟨hp, sup_le h1 (Ideal.span_le.2 (Set.singleton_subset_iff.2 h2))⟩ h3)
  have hCu : (C u : R⟦X⟧) ∉ Q' := fun h => hzRu (by
    have := hQ'z h; rwa [RingHom.mem_ker, hz₂C'] at this)
  have hQ'c : Q'.comap (C : R →+* R⟦X⟧) = Q := hG R a u Q Q' hφQ' hCu hQCQ' hmin
  have hlQ' : ((l : ℕ) : R⟦X⟧) ∉ Q' := fun h => by
    have := hQ'z h
    rw [RingHom.mem_ker, map_natCast] at this
    exact hl0 (by exact_mod_cast this)
  have hlP : ((l : ℕ) : G) ∉ Q'.comap ρ := by rw [Ideal.mem_comap, map_natCast]; exact hlQ'
  obtain ⟨hP', hP'c⟩ := CommonAnnihilator₂.up_prime l (Q'.comap ρ) hlP
  set P' := (Q'.comap ρ).map (algebraMap G (Localization.Away ((l : ℕ) : G))) with hP'def
  haveI := hP'
  have hP'z : P' ≤ RingHom.ker z' := CommonAnnihilator₂.le_of_comap l _ _ (by
    rw [hP'c]; intro g hg; rw [Ideal.mem_comap, RingHom.mem_ker, hz'g]; exact hQ'z hg)
  obtain ⟨e, he0, hefin, hlen⟩ := hL R a u Q' hφQ' hCu
  have hefin' : e < ⊤ := hefin (by rw [hQ'c]; exact hmin)
  obtain ⟨en, rfl⟩ := ENat.ne_top_iff_exists.1 hefin'.ne
  have hen : en ≠ 0 := by rintro rfl; exact he0 (by simp)
  have hl1 : ∀ j, lgP P' (𝒦.K (j + 1) Vy) = lgP ξ (𝒦₀.K j V₀) * (en : ℕ∞) := by
    intro j
    rw [hTr G R⟦X⟧ l ρ _ _ (κ j) hρ (hκ j) (hκk j) (hκs j) P' Q' hP'c.symm, hlen, CommonAnnihilator₂.lengthAtPrime_congr_prime hQ'c,
      hTr G R l π _ _ (κ₀ j) hπ (hκ₀ j) (hκ₀k j) (hκ₀s j) ξ Q hQc]
  have hl0' : lgP P' (𝒦.K 0 Vy) = 0 := PlainFunctorLocalLength.lengthAtPrime_of_subsingleton P' _
  refine ⟨z', fun g hg => by rw [hz'g, hg, hz₂C', hzRg], fun g hg => by
    rw [hz'g, hg, hz₂X, ← hgu, ← hga, hzRg, hzRg], P', hP', hP'z, ?_, ?_, ?_⟩
  · have d1 := hTD G R⟦X⟧ l ρ hρ P' Q' hP'c.symm
    have d2 := (hD l E A' R a u Q' hE hφQ' hCu hlQ').2 (by rw [hQ'c]; exact hmin)
    have d3 := hTD G R l π hπ ξ Q hQc
    rw [hQ'c] at d2
    rw [d1, d2, ← d3]; exact hdim
  · intro j
    cases j with
    | zero => rw [hl0']; exact ENat.coe_lt_top 0
    | succ j => rw [hl1 j]; exact lt_top_iff_ne_top.2 (WithTop.mul_ne_top (hfin j).ne (ENat.coe_ne_top en))
  · rw [CommonAnnihilator₂.chi_mul 𝒦₀ 𝒦 V₀ Vy ξ P' en hen hl1 hl0']
    exact mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 hen)) hchi
end
end PointTransferForward
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PowerSeries

noncomputable section
namespace ChangeOfWeight
namespace PointTransferBackward

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A' : CompleteNoetherianLocalAlgebra E} {G : Type} [CommRing G] {R : Type} [CommRing R]
  [Algebra A'.R R] [Module.Finite A'.R R] {N : ℕ → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
  [∀ j, Module.Finite R (N j)] {Ob : Type 1}

theorem phi_kill {R : Type} [CommRing R] (a u : R) (M : Type) [AddCommGroup M] [Module R M]
    (x : Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R M)) : PowerSeriesModuleOperator.phi a u • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

theorem fib (hL : T.PowerSeriesQuotientLength) (hD : T.PowerSeriesDimensionBound) (hTr : T.LengthTransferUpToTorsion) (hTD : T.DimensionTransferUpToTorsion) (hE : FiniteDimensional ℚ_[l] E)
    (hRf : Module.Finite A'.R R)
    (𝒦₀ 𝒦 : DeltaFunctor (Localization.Away ((l : ℕ) : G)) Ob) (V₀ Vy : Ob) (π : G →+* R) (ρ : G →+* R⟦X⟧) (a u : R)
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (κ₀ : ∀ j, N j →+ 𝒦₀.K j V₀)
    (hκ₀ : ∀ j g v, κ₀ j (π g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ₀ j v)
    (hκ₀k : ∀ j v, κ₀ j v = 0 → ∃ k : ℕ, ((l : R) ^ k) • v = 0)
    (hκ₀s : ∀ j x, ∃ (k : ℕ) (v : N j), κ₀ j v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (κ : ∀ j, Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j)) →+ 𝒦.K (j + 1) Vy)
    (hκ : ∀ j g v, κ j (ρ g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ j v)
    (hκk : ∀ j v, κ j v = 0 → ∃ k : ℕ, ((l : R⟦X⟧) ^ k) • v = 0)
    (hκs : ∀ j x, ∃ (k : ℕ) (v : Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j))),
      κ j v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (gu : G) (hρu : ρ gu = C u) (hunit : IsUnit (algebraMap G (Localization.Away ((l : ℕ) : G)) gu))
    (P' : Ideal (Localization.Away ((l : ℕ) : G))) [hP' : P'.IsPrime] (j : ℕ) (hj : lgP P' (𝒦.K (j + 1) Vy) ≠ 0) :
    ∃ (P : Ideal (Localization.Away ((l : ℕ) : G))) (_ : P.IsPrime) (e : ℕ∞), e ≠ 0 ∧
      P.comap (algebraMap G _) = ((((P'.comap (algebraMap G _)).map ρ).comap (C : R →+* R⟦X⟧)).comap π) ∧
      RingHom.ker ρ ≤ P'.comap (algebraMap G _) ∧
      (∀ i, lgP P' (𝒦.K (i + 1) Vy) = lgP P (𝒦₀.K i V₀) * e) ∧
      ringKrullDim (Localization.Away ((l : ℕ) : G) ⧸ P') ≤ ringKrullDim (Localization.Away ((l : ℕ) : G) ⧸ P) := by
  haveI : IsNoetherianRing R := isNoetherian_of_tower A'.R inferInstance
  have hker := CommonAnnihilator₂.ker_le l ρ (κ j) (hκ j) (hκs j) P' hj
  obtain ⟨hQ', hQ'c⟩ := CommonAnnihilator₂.down_prime ρ hρ (P'.comap (algebraMap G _)) hker
  set Q' := (P'.comap (algebraMap G (Localization.Away ((l : ℕ) : G)))).map ρ with hQ'def
  haveI := hQ'
  have hnot : ∀ g, IsUnit (algebraMap G (Localization.Away ((l : ℕ) : G)) g) → ρ g ∉ Q' := by
    intro g hg h
    have h1 : g ∈ Q'.comap ρ := h
    rw [hQ'c, Ideal.mem_comap] at h1
    exact hP'.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 hg)
  have hlu : IsUnit (algebraMap G (Localization.Away ((l : ℕ) : G)) ((l : ℕ) : G)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hCu : (C u : R⟦X⟧) ∉ Q' := by rw [← hρu]; exact hnot gu hunit
  have hlQ' : ((l : ℕ) : R⟦X⟧) ∉ Q' := by
    have := hnot _ hlu; rwa [map_natCast] at this
  have hlen' : lgP Q' (Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j))) ≠ 0 := by
    rwa [← hTr G R⟦X⟧ l ρ _ _ (κ j) hρ (hκ j) (hκk j) (hκs j) P' Q' hQ'c]
  have hφ : PowerSeriesModuleOperator.phi a u ∈ Q' := PlainFunctorLocalLength.mem_of_lengthAtPrime_ne_zero Q' _ hlen' _ (phi_kill a u (N j))
  set Q := Q'.comap (C : R →+* R⟦X⟧) with hQdef
  have hlQ : ((l : ℕ) : G) ∉ Q.comap π := by
    rw [Ideal.mem_comap, map_natCast, hQdef, Ideal.mem_comap, map_natCast]; exact hlQ'
  obtain ⟨hP, hPc⟩ := CommonAnnihilator₂.up_prime l (Q.comap π) hlQ
  haveI := hP
  obtain ⟨e, he0, -, hlen⟩ := hL R a u Q' hφ hCu
  refine ⟨_, hP, e, he0, hPc, hker, fun i => ?_, ?_⟩
  · rw [hTr G R⟦X⟧ l ρ _ _ (κ i) hρ (hκ i) (hκk i) (hκs i) P' Q' hQ'c, hlen,
      hTr G R l π _ _ (κ₀ i) hπ (hκ₀ i) (hκ₀k i) (hκ₀s i) _ Q hPc.symm]
  · rw [hTD G R⟦X⟧ l ρ hρ P' Q' hQ'c, hTD G R l π hπ _ Q hPc.symm]
    exact (hD l E A' R a u Q' hE hφ hCu hlQ').1

theorem bwd (hL : T.PowerSeriesQuotientLength) (hD : T.PowerSeriesDimensionBound) (hTr : T.LengthTransferUpToTorsion) (hTD : T.DimensionTransferUpToTorsion) (hE : FiniteDimensional ℚ_[l] E)
    (hRf : Module.Finite A'.R R)
    (𝒦₀ 𝒦 : DeltaFunctor (Localization.Away ((l : ℕ) : G)) Ob) (V₀ Vy : Ob) (π : G →+* R) (ρ : G →+* R⟦X⟧) (a u : R)
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (κ₀ : ∀ j, N j →+ 𝒦₀.K j V₀)
    (hκ₀ : ∀ j g v, κ₀ j (π g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ₀ j v)
    (hκ₀k : ∀ j v, κ₀ j v = 0 → ∃ k : ℕ, ((l : R) ^ k) • v = 0)
    (hκ₀s : ∀ j x, ∃ (k : ℕ) (v : N j), κ₀ j v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (κ : ∀ j, Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j)) →+ 𝒦.K (j + 1) Vy)
    (hκ : ∀ j g v, κ j (ρ g • v) = algebraMap G (Localization.Away ((l : ℕ) : G)) g • κ j v)
    (hκk : ∀ j v, κ j v = 0 → ∃ k : ℕ, ((l : R⟦X⟧) ^ k) • v = 0)
    (hκs : ∀ j x, ∃ (k : ℕ) (v : Quo (PowerSeriesModuleOperator.phi a u) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j))),
      κ j v = (((l : ℕ) : Localization.Away ((l : ℕ) : G)) ^ k) • x)
    (hK0 : Subsingleton (𝒦.K 0 Vy))
    (gu : G) (hρu : ρ gu = C u) (hunit : IsUnit (algebraMap G (Localization.Away ((l : ℕ) : G)) gu))
    (z' : Localization.Away ((l : ℕ) : G) →+* Ql l) (δ : ℕ)
    (hsup : ∃ (P' : Ideal (Localization.Away ((l : ℕ) : G))) (_ : P'.IsPrime), P' ≤ RingHom.ker z' ∧ 𝒦.Sup P' Vy) :
    ∃ z : Localization.Away ((l : ℕ) : G) →+* Ql l,
      (∀ g, ρ g = C (π g) → z (algebraMap G _ g) = z' (algebraMap G _ g)) ∧
      (∀ g, π g = 0 → z (algebraMap G _ g) = 0) ∧
      (Good 𝒦 Vy (RingHom.ker z') δ → Good 𝒦₀ V₀ (RingHom.ker z) δ) ∧
      ∀ (P' : Ideal (Localization.Away ((l : ℕ) : G))) (_ : P'.IsPrime), P' ≤ RingHom.ker z' → 𝒦.Sup P' Vy →
        ∃ (P : Ideal (Localization.Away ((l : ℕ) : G))) (_ : P.IsPrime), P ≤ RingHom.ker z ∧ 𝒦₀.Sup P V₀ ∧
          ringKrullDim (Localization.Away ((l : ℕ) : G) ⧸ P') ≤
            ringKrullDim (Localization.Away ((l : ℕ) : G) ⧸ P) := by
  have supj : ∀ (P' : Ideal (Localization.Away ((l : ℕ) : G))) [P'.IsPrime], 𝒦.Sup P' Vy →
      ∃ j, lgP P' (𝒦.K (j + 1) Vy) ≠ 0 := by
    intro P' _ hs
    obtain ⟨k, hk⟩ := hs
    cases k with
    | zero => exact absurd (PlainFunctorLocalLength.lengthAtPrime_of_subsingleton P' _) hk
    | succ j => exact ⟨j, hk⟩
  obtain ⟨P₁, hP₁, hP₁z, hs1⟩ := hsup
  haveI := hP₁
  obtain ⟨j1, hj1⟩ := supj P₁ hs1
  have hker := CommonAnnihilator₂.ker_le l ρ (κ j1) (hκ j1) (hκs j1) P₁ hj1
  obtain ⟨z₃, hz₃⟩ := CommonAnnihilator₂.lift_pt ρ hρ (z'.comp (algebraMap G _)) (hker.trans fun g hg => hP₁z hg)
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  obtain ⟨z, hz⟩ := CommonAnnihilator₂.ext_pt l hl0 ((z₃.comp C).comp π)
  have hzg : ∀ g, z (algebraMap G _ g) = z₃ (C (π g)) := fun g => by
    rw [← RingHom.comp_apply, hz]; rfl
  have hz₃g : ∀ g, z₃ (ρ g) = z' (algebraMap G _ g) := fun g => by
    rw [← RingHom.comp_apply, hz₃, RingHom.comp_apply]
  have hPz : ∀ (P' P : Ideal (Localization.Away ((l : ℕ) : G))), P' ≤ RingHom.ker z' →
      P.comap (algebraMap G _) = ((((P'.comap (algebraMap G _)).map ρ).comap (C : R →+* R⟦X⟧)).comap π) →
      P ≤ RingHom.ker z := by
    intro P' P hP'z hPc
    apply CommonAnnihilator₂.le_of_comap l
    rw [hPc]
    intro g hg
    have hm : ((P'.comap (algebraMap G (Localization.Away ((l : ℕ) : G)))).map ρ) ≤ RingHom.ker z₃ :=
      Ideal.map_le_iff_le_comap.2 fun g' hg' => by
        rw [Ideal.mem_comap, RingHom.mem_ker, hz₃g]; exact hP'z hg'
    rw [Ideal.mem_comap, RingHom.mem_ker, hzg]
    exact hm hg
  refine ⟨z, fun g hg => by rw [hzg, ← hg, hz₃g], fun g hg => by rw [hzg, hg, map_zero, map_zero], ?_, ?_⟩
  · rintro ⟨ξ', hξ', hξ'z, hdim', hfin', hchi'⟩
    haveI := hξ'
    obtain ⟨k, hk⟩ := PlainFunctorLocalLength.chi_ex 𝒦 Vy ξ' hchi'
    obtain ⟨j, hj⟩ := supj ξ' ⟨k, hk⟩
    obtain ⟨P, hP, e, he0, hPc, -, hlen, hdim⟩ := fib hL hD hTr hTD hE hRf 𝒦₀ 𝒦 V₀ Vy π ρ a u hπ hρ κ₀ hκ₀ hκ₀k hκ₀s
      κ hκ hκk hκs gu hρu hunit ξ' j hj
    haveI := hP
    have hPj : lgP P (𝒦₀.K j V₀) ≠ 0 := fun h => hj (by rw [hlen j, h, zero_mul])
    have hetop : e ≠ ⊤ := fun h => by
      have := hfin' (j + 1)
      rw [hlen j, h, ENat.mul_top hPj] at this
      exact lt_irrefl _ this
    obtain ⟨en, rfl⟩ := ENat.ne_top_iff_exists.1 hetop
    have hen : en ≠ 0 := by rintro rfl; exact he0 (by simp)
    refine ⟨P, hP, hPz ξ' P hξ'z hPc, le_trans hdim' hdim, fun i => ?_, ?_⟩
    · by_contra hc
      have h1 := hfin' (i + 1)
      rw [hlen i, not_lt_top_iff.1 hc, ENat.top_mul (show (en : ℕ∞) ≠ 0 by exact_mod_cast hen)] at h1
      exact lt_irrefl _ h1
    · intro h
      apply hchi'
      rw [CommonAnnihilator₂.chi_mul 𝒦₀ 𝒦 V₀ Vy P ξ' en hen hlen (PlainFunctorLocalLength.lengthAtPrime_of_subsingleton ξ' _), h, mul_zero]
  · intro P' hP' hP'z hs
    haveI := hP'
    obtain ⟨j, hj⟩ := supj P' hs
    obtain ⟨P, hP, e, he0, hPc, -, hlen, hdim⟩ := fib hL hD hTr hTD hE hRf 𝒦₀ 𝒦 V₀ Vy π ρ a u hπ hρ κ₀ hκ₀ hκ₀k hκ₀s
      κ hκ hκk hκs gu hρu hunit P' j hj
    haveI := hP
    refine ⟨P, hP, hPz P' P hP'z hPc, ⟨j, fun h => hj (by rw [hlen j, h, zero_mul])⟩, hdim⟩
end
end PointTransferBackward
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PowerSeries

noncomputable section
namespace ChangeOfWeight
namespace T
theorem plainConeOf (hC : PiCone) (hP : PiPow) (hI : PatchedOperatorRingIdentification) (hL : PowerSeriesQuotientLength) (hG : PowerSeriesGoingDown) (hD : PowerSeriesDimensionBound) (hPt : PowerSeriesPointExtension₂)
    (hTr : LengthTransferUpToTorsion) (hTD : DimensionTransferUpToTorsion) : PlainCone := by
  intro l _ E A' Δ Tp _ _ U 𝔇 𝒦₀ 𝒦 t u₀ yA Vy V₀ δ A₀ B eV hE h1 h2 h3 h4 h5 h6 h7 h8 h9 hu0 hA0 hB1 hB2 hB3 hB4
    hO hfin hu
  have hH : LocalizedLimitAnnihilation.Hyp 𝔇 l 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hu0, hA0, hB1, hB2, hB3, hB4⟩
  obtain ⟨R, iR1, iR2, iR3, N, iN1, iN2, iN3, π, ρ, hπ, hρ, hπs, hρB, hρy, hcc, hK0s, hKs, hK0⟩ :=
    hI hC hP l E A' Δ Tp U 𝔇 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV hE hH hfin hu
  have hyf : ∀ n (x : 𝔇.H n), x ∈ B n → x ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)) := fun n x hx =>
    Subalgebra.algebraMap_mem (Algebra.adjoin (B n) (Set.range (𝔇.ut n))) (⟨x, hx⟩ : B n)
  have hyu : ∀ n t', 𝔇.ut n t' ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)) := fun n t' =>
    Algebra.subset_adjoin ⟨t', rfl⟩
  set gu : ∀ n, 𝔇.H n := fun n => 𝔇.s n u₀ with hgu
  set ga : ∀ n, 𝔇.H n := fun n => 𝔇.ut n t - 𝔇.s n u₀ with hga
  have hρu : ρ gu = C (π gu) := hρB gu fun n => hyf n _ (hB1 n u₀ hu0)
  have hρa : ρ ga = C (π ga) := hρB ga fun n => Subalgebra.sub_mem _ (hyu n t) (hyf n _ (hB1 n u₀ hu0))
  have hφ : ρ (fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) = PowerSeriesModuleOperator.phi (π ga) (π gu) := by
    have e1 : (fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) = ga - gu * (fun n => 𝔇.s n yA) := by
      funext n; simp only [hga, hgu, Pi.sub_apply, Pi.mul_apply, map_mul, map_add, map_one]; ring
    rw [e1, map_sub, map_mul, hρa, hρu, hρy, PowerSeriesModuleOperator.phi]
  rw [hφ] at hKs
  choose κ₀ hκ₀ hκ₀k hκ₀s using hK0s
  choose κ hκ hκk hκs using hKs
  have hne : ∀ z : 𝔇.Tr l →+* Ql l, z (algebraMap _ (𝔇.Tr l) gu) ≠ 0 := fun z => (hu.map z).ne_zero
  have hw : ∀ z : 𝔇.Tr l →+* Ql l, z (algebraMap _ (𝔇.Tr l) ga) / z (algebraMap _ (𝔇.Tr l) gu) =
      z (𝔇.utT l t) / z (𝔇.alg l u₀) - 1 := by
    intro z
    have e1 : algebraMap _ (𝔇.Tr l) ga = 𝔇.utT l t - algebraMap _ (𝔇.Tr l) gu :=
      map_sub (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)) (fun n => 𝔇.ut n t) gu
    rw [e1, map_sub, sub_div, div_self (hne z)]
    rfl
  have cB : ∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) → ρ g = C (π g) := fun g hg => hρB g fun n => hyf n _ (hg n)
  have cA : ∀ a ∈ A₀, ρ (fun n => 𝔇.s n a) = C (π fun n => 𝔇.s n a) := fun a ha => cB _ fun n => hB1 n a ha
  have cU : ∀ t', ρ (fun n => 𝔇.ut n t') = C (π fun n => 𝔇.ut n t') := fun t' => hρB _ fun n => hyu n t'
  refine ⟨fun z hzO _ hzd hgood => ?_, fun z' hsup => ?_⟩
  · obtain ⟨z', hag, hy, hg'⟩ := PointTransferForward.fwd (A' := A') hL hG hD hPt hTr hTD hE 𝒦₀ 𝒦 V₀ Vy π ρ (π ga) (π gu) hπ hρ
      κ₀ hκ₀ hκ₀k hκ₀s κ hκ hκk hκs hK0 gu ga rfl rfl (RingHom.pi fun n => 𝔇.s n) hπs z hzO (hne z)
      (by rw [hw]; exact hzd) δ hgood
    exact ⟨z', fun g hg => hag g (cB g hg), fun a ha => hag _ (cA a ha),
      fun o => (hag _ (cA _ (hO o))).trans (hzO o), fun t' => hag _ (cU t'), (hy _ hρy).trans (hw z), hg'⟩
  · obtain ⟨z, hag, hy, hg', hfb⟩ := PointTransferBackward.bwd (A' := A') hL hD hTr hTD hE iR3 𝒦₀ 𝒦 V₀ Vy π ρ (π ga) (π gu) hπ hρ
      κ₀ hκ₀ hκ₀k hκ₀s κ hκ hκk hκs hK0 gu hρu hu z' δ hsup
    refine ⟨z, hy _ ?_, fun g hg => hag g (cB g hg), fun a ha => hag _ (cA a ha), fun t' => hag _ (cU t'), hg', hfb⟩
    exact (hcc _).symm.trans ((congrArg constantCoeff hρy).trans constantCoeff_X)
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthUnderSaturation

section
variable {G R : Type} [CommRing G] [CommRing R] (p : ℕ) (π : G →+* R) {K N : Type} [AddCommGroup K]
  [Module (Localization.Away ((p : ℕ) : G)) K] [AddCommGroup N] [Module R N] (κ : N →+ K)

theorem isUnit_pT : IsUnit ((p : ℕ) : Localization.Away ((p : ℕ) : G)) := by
  have h := IsLocalization.map_units (M := Submonoid.powers ((p : ℕ) : G)) (Localization.Away ((p : ℕ) : G))
    ⟨((p : ℕ) : G), Submonoid.mem_powers _⟩
  simpa using h

theorem pT_notMem (P : Ideal (Localization.Away ((p : ℕ) : G))) [hP : P.IsPrime] (m : ℕ) :
    ((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ m ∉ P := fun h =>
  hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_pT p (G := G)).pow m))

theorem map_mem_iff_algebraMap_mem_of_comap_eq (P : Ideal (Localization.Away ((p : ℕ) : G))) (Q : Ideal R)
    (hPQ : Q.comap π = P.comap (algebraMap G _)) (g : G) :
    π g ∈ Q ↔ algebraMap G (Localization.Away ((p : ℕ) : G)) g ∈ P := by
  rw [← Ideal.mem_comap, hPQ, Ideal.mem_comap]

theorem natCast_pow_notMem_of_comap_eq (P : Ideal (Localization.Away ((p : ℕ) : G))) [P.IsPrime] (Q : Ideal R)
    (hPQ : Q.comap π = P.comap (algebraMap G _)) (m : ℕ) : ((p : ℕ) : R) ^ m ∉ Q := by
  have h := map_mem_iff_algebraMap_mem_of_comap_eq p π P Q hPQ (((p : ℕ) : G) ^ m)
  simp only [map_pow, map_natCast] at h
  rw [h]
  exact pT_notMem p P m

theorem kappa_pow (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v)
    (k : ℕ) (v : N) : κ (((p : ℕ) : R) ^ k • v) = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • κ v := by
  have h := hκ (((p : ℕ) : G) ^ k) v
  simpa only [map_pow, map_natCast] using h

def localizedImageSubmodule (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v) (B : Submodule R N) :
    Submodule (Localization.Away ((p : ℕ) : G)) K where
  carrier := {x | ∃ v ∈ B, ∃ k : ℕ, κ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x}
  add_mem' := by
    rintro x y ⟨v1, hv1, k1, e1⟩ ⟨v2, hv2, k2, e2⟩
    refine ⟨((p : ℕ) : R) ^ k2 • v1 + ((p : ℕ) : R) ^ k1 • v2,
      B.add_mem (B.smul_mem _ hv1) (B.smul_mem _ hv2), k1 + k2, ?_⟩
    rw [map_add, kappa_pow p π κ hκ, kappa_pow p π κ hκ, e1, e2, smul_smul, smul_smul, smul_add, pow_add]
    congr 1 <;> (congr 1; ring)
  zero_mem' := ⟨0, B.zero_mem, 0, by simp⟩
  smul_mem' := by
    rintro t x ⟨v, hv, k, e⟩
    obtain ⟨⟨g, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : G)) t
    obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.2
    refine ⟨π g • v, B.smul_mem _ hv, k + m, ?_⟩
    simp only at hs
    rw [hκ, ← hs, e, ← hm, map_pow, map_natCast, smul_smul, smul_smul, pow_add]
    congr 1
    ring

theorem mem_localizedImageSubmodule (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v)
    (B : Submodule R N) (x : K) :
    x ∈ localizedImageSubmodule p π κ hκ B ↔ ∃ v ∈ B, ∃ k : ℕ, κ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x :=
  Iff.rfl

def localizedPreimageSubmodule (hπ : Function.Surjective π)
    (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v)
    (A : Submodule (Localization.Away ((p : ℕ) : G)) K) : Submodule R N where
  carrier := {v | κ v ∈ A}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact A.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro r v hv
    obtain ⟨g, rfl⟩ := hπ r
    simp only [Set.mem_ofPred_eq] at *
    rw [hκ]
    exact A.smul_mem _ hv

theorem mem_localizedPreimageSubmodule (hπ : Function.Surjective π)
    (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v)
    (A : Submodule (Localization.Away ((p : ℕ) : G)) K) (v : N) : v ∈ localizedPreimageSubmodule p π κ hπ hκ A ↔ κ v ∈ A :=
  Iff.rfl

end
end LengthUnderSaturation
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthUnderSaturation

section
variable {G R : Type} [CommRing G] [CommRing R] (p : ℕ) (π : G →+* R) {K N : Type} [AddCommGroup K]
  [Module (Localization.Away ((p : ℕ) : G)) K] [AddCommGroup N] [Module R N] (κ : N →+ K)
  (hπ : Function.Surjective π)
  (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v)
  (hker : ∀ v, κ v = 0 → ∃ k : ℕ, ((p : R) ^ k) • v = 0)
  (hsurj : ∀ x, ∃ (k : ℕ) (v : N), κ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x)
  (P : Ideal (Localization.Away ((p : ℕ) : G))) [hP : P.IsPrime] (Q : Ideal R) [hQ : Q.IsPrime]
  (hPQ : Q.comap π = P.comap (algebraMap G _))

include hPQ in
theorem saturated_localizedPreimageSubmodule (A : Submodule (Localization.Away ((p : ℕ) : G)) K) (hA : PlainFunctorLocalLength.IsSaturatedAwayPrime P A) :
    PlainFunctorLocalLength.IsSaturatedAwayPrime Q (localizedPreimageSubmodule p π κ hπ hκ A) := by
  intro m r hr hm
  obtain ⟨g, rfl⟩ := hπ r
  rw [mem_localizedPreimageSubmodule, hκ] at hm
  rw [mem_localizedPreimageSubmodule]
  exact hA _ _ (fun h => hr ((map_mem_iff_algebraMap_mem_of_comap_eq p π P Q hPQ g).2 h)) hm

include hker hsurj hPQ in
theorem saturated_localizedImageSubmodule (B : Submodule R N) (hB : PlainFunctorLocalLength.IsSaturatedAwayPrime Q B) : PlainFunctorLocalLength.IsSaturatedAwayPrime P (localizedImageSubmodule p π κ hκ B) := by
  intro x t ht hx
  obtain ⟨v, hv, k, e⟩ := hx
  obtain ⟨⟨g, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : G)) t
  obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.2
  simp only at hs
  rw [← hm, map_pow, map_natCast] at hs
  obtain ⟨j, u, hu⟩ := hsurj x
  have hg : π g ∉ Q := by
    rw [map_mem_iff_algebraMap_mem_of_comap_eq p π P Q hPQ g, ← hs]
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact ht h
    · exact pT_notMem p P m h
  have h0 : κ (((p : ℕ) : R) ^ k • π g • u - ((p : ℕ) : R) ^ (j + m) • v) = 0 := by
    rw [map_sub, kappa_pow p π κ hκ, hκ, kappa_pow p π κ hκ, hu, e, ← hs, smul_smul, smul_smul,
      smul_smul, smul_smul, sub_eq_zero, pow_add]
    congr 1
    ring
  obtain ⟨i, hi⟩ := hker _ h0
  rw [smul_sub, sub_eq_zero, smul_smul, smul_smul, smul_smul] at hi
  refine ⟨u, ?_, j, hu⟩
  refine hB u _ ?_ (hi ▸ B.smul_mem _ hv)
  intro h
  rcases hQ.mem_or_mem h with h | h
  · rcases hQ.mem_or_mem h with h | h
    · exact natCast_pow_notMem_of_comap_eq p π P Q hPQ i h
    · exact natCast_pow_notMem_of_comap_eq p π P Q hPQ k h
  · exact hg h

include hsurj in
theorem localizedImage_localizedPreimage (A : Submodule (Localization.Away ((p : ℕ) : G)) K) (hA : PlainFunctorLocalLength.IsSaturatedAwayPrime P A) :
    localizedImageSubmodule p π κ hκ (localizedPreimageSubmodule p π κ hπ hκ A) = A := by
  ext x
  rw [mem_localizedImageSubmodule]
  constructor
  · rintro ⟨v, hv, k, e⟩
    rw [mem_localizedPreimageSubmodule, e] at hv
    exact hA _ _ (pT_notMem p P k) hv
  · intro hx
    obtain ⟨k, v, e⟩ := hsurj x
    exact ⟨v, by rw [mem_localizedPreimageSubmodule, e]; exact A.smul_mem _ hx, k, e⟩

include hker hPQ in
theorem localizedPreimage_localizedImage (B : Submodule R N) (hB : PlainFunctorLocalLength.IsSaturatedAwayPrime Q B) :
    localizedPreimageSubmodule p π κ hπ hκ (localizedImageSubmodule p π κ hκ B) = B := by
  ext w
  rw [mem_localizedPreimageSubmodule, mem_localizedImageSubmodule]
  constructor
  · rintro ⟨v, hv, k, e⟩
    have h0 : κ (v - ((p : ℕ) : R) ^ k • w) = 0 := by
      rw [map_sub, kappa_pow p π κ hκ, e, sub_self]
    obtain ⟨i, hi⟩ := hker _ h0
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hi
    exact hB w _ (natCast_pow_notMem_of_comap_eq p π P Q hPQ (i + k)) (hi ▸ B.smul_mem _ hv)
  · intro hw
    exact ⟨w, hw, 0, by simp⟩

end
end LengthUnderSaturation
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthUnderSaturation

section
variable {G R : Type} [CommRing G] [CommRing R] (p : ℕ) (π : G →+* R) {K N : Type} [AddCommGroup K]
  [Module (Localization.Away ((p : ℕ) : G)) K] [AddCommGroup N] [Module R N] (κ : N →+ K)
  (hπ : Function.Surjective π)
  (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v)
  (hker : ∀ v, κ v = 0 → ∃ k : ℕ, ((p : R) ^ k) • v = 0)
  (hsurj : ∀ x, ∃ (k : ℕ) (v : N), κ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x)
  (P : Ideal (Localization.Away ((p : ℕ) : G))) [hP : P.IsPrime] (Q : Ideal R) [hQ : Q.IsPrime]
  (hPQ : Q.comap π = P.comap (algebraMap G _))

def satIsoT : {A : Submodule (Localization.Away ((p : ℕ) : G)) K // PlainFunctorLocalLength.IsSaturatedAwayPrime P A} ≃o
    {B : Submodule R N // PlainFunctorLocalLength.IsSaturatedAwayPrime Q B} where
  toFun A := ⟨localizedPreimageSubmodule p π κ hπ hκ A.1, saturated_localizedPreimageSubmodule p π κ hπ hκ P Q hPQ A.1 A.2⟩
  invFun B := ⟨localizedImageSubmodule p π κ hκ B.1, saturated_localizedImageSubmodule p π κ hκ hker hsurj P Q hPQ B.1 B.2⟩
  left_inv A := Subtype.ext (localizedImage_localizedPreimage p π κ hπ hκ hsurj P A.1 A.2)
  right_inv B := Subtype.ext (localizedPreimage_localizedImage p π κ hπ hκ hker P Q hPQ B.1 B.2)
  map_rel_iff' := by
    intro a b
    change localizedPreimageSubmodule p π κ hπ hκ a.1 ≤ localizedPreimageSubmodule p π κ hπ hκ b.1 ↔ a.1 ≤ b.1
    constructor
    · intro h x hx
      obtain ⟨k, v, e⟩ := hsurj x
      have hv : v ∈ localizedPreimageSubmodule p π κ hπ hκ a.1 := by rw [mem_localizedPreimageSubmodule, e]; exact a.1.smul_mem _ hx
      have hv' := h hv
      rw [mem_localizedPreimageSubmodule, e] at hv'
      exact b.2 _ _ (pT_notMem p P k) hv'
    · intro h v hv
      exact h hv

end

theorem lengthAtPrime_localizationAway_eq_of_comap_eq {G R : Type} [CommRing G] [CommRing R] (p : ℕ) (π : G →+* R) (K N : Type)
    [AddCommGroup K] [Module (Localization.Away ((p : ℕ) : G)) K] [AddCommGroup N] [Module R N] (κ : N →+ K)
    (hπ : Function.Surjective π)
    (hκ : ∀ g v, κ (π g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v)
    (hker : ∀ v, κ v = 0 → ∃ k : ℕ, ((p : R) ^ k) • v = 0)
    (hsurj : ∀ x, ∃ (k : ℕ) (v : N), κ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x)
    (P : Ideal (Localization.Away ((p : ℕ) : G))) [P.IsPrime] (Q : Ideal R) [Q.IsPrime]
    (hPQ : Q.comap π = P.comap (algebraMap G _)) : lgP P K = lgP Q N := by
  apply WithBot.coe_injective
  rw [PlainFunctorLocalLength.lengthAtPrime_eq_krullDim_saturated, PlainFunctorLocalLength.lengthAtPrime_eq_krullDim_saturated,
    Order.krullDim_eq_of_orderIso (satIsoT p π κ hπ hκ hker hsurj P Q hPQ)]

end LengthUnderSaturation

end ChangeOfWeight
end
end
