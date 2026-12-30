import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Fintype.Card
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.Algebra.Patching.ExtendingPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

open Filter

namespace NormFunctor.UltrafilterPoints

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {c : ℕ} (cd : ∀ n, R n → Fin c) (𝔍 : ∀ n, Ideal (R n))

open Classical in
noncomputable def elementWithCode (a : Fin c) : ∀ n, R n := fun n => if h : ∃ r, cd n r = a then h.choose else 0

open Classical in
noncomputable def idealElementWithCode (a : Fin c) : ∀ n, R n := fun n => if h : ∃ r ∈ 𝔍 n, cd n r = a then h.choose else 0

theorem code_elementWithCode {a : Fin c} {n : ℕ} (h : a ∈ Set.range (cd n)) : cd n (elementWithCode cd a n) = a := by
  obtain ⟨r, hr⟩ := h
  have h' : ∃ r, cd n r = a := ⟨r, hr⟩
  simp only [elementWithCode, dif_pos h']
  exact h'.choose_spec

theorem idealElementWithCode_mem (a : Fin c) (n : ℕ) : idealElementWithCode cd 𝔍 a n ∈ 𝔍 n := by
  unfold idealElementWithCode
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

theorem code_idealElementWithCode {a : Fin c} {n : ℕ} (h : a ∈ cd n '' (𝔍 n : Set (R n))) : cd n (idealElementWithCode cd 𝔍 a n) = a := by
  obtain ⟨r, hr, e⟩ := h
  have h' : ∃ r ∈ 𝔍 n, cd n r = a := ⟨r, hr, e⟩
  simp only [idealElementWithCode, dif_pos h']
  exact h'.choose_spec.2

noncomputable def datum (n : ℕ) :
    Set (Fin c) × Set (Fin c) × (Fin c → Fin c → Fin c) × (Fin c → Fin c → Fin c) × Fin c :=
  (Set.range (cd n), cd n '' (𝔍 n : Set (R n)), fun a b => cd n (elementWithCode cd a n + elementWithCode cd b n),
    fun a b => cd n (elementWithCode cd a n * elementWithCode cd b n), cd n 1)

variable {F : Type} [CommRing F] {U : Ultrafilter ℕ} (𝔎 : ∀ n, Ideal (R n))

theorem intl_code (hcd : ∀ n x y, cd n x = cd n y ↔ x - y ∈ 𝔎 n) (ψ : (∀ n, R n) →+* F)
    (hψ : ∀ f : ∀ n, R n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔎 n) → ψ f = 0)
    (h𝔍 : ∀ f : ∀ n, R n, (∀ n, f n ∈ 𝔍 n) → ψ f = 0) :
    ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* F, (∀ n hn, 𝔍 n ≤ RingHom.ker (x n hn)) ∧
      ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = ψ f := by
  have L1 : ∀ T ∈ U, ∀ f g : ∀ n, R n, (∀ m ∈ T, cd m (f m) = cd m (g m)) → ψ f = ψ g := by
    intro T hT f g h
    rw [← sub_eq_zero, ← map_sub]
    exact hψ _ (Filter.mem_of_superset hT fun m hm => (hcd m _ _).1 (h m hm))
  have cadd : ∀ n (x x' y y' : R n), cd n x = cd n x' → cd n y = cd n y' → cd n (x + y) = cd n (x' + y') := by
    intro n x x' y y' h1 h2
    rw [hcd] at h1 h2 ⊢
    have := add_mem h1 h2
    rwa [show x - x' + (y - y') = x + y - (x' + y') by ring] at this
  have cmul : ∀ n (x x' y y' : R n), cd n x = cd n x' → cd n y = cd n y' → cd n (x * y) = cd n (x' * y') := by
    intro n x x' y y' h1 h2
    rw [hcd] at h1 h2 ⊢
    have := add_mem (Ideal.mul_mem_left _ x h2) (Ideal.mul_mem_right y' _ h1)
    rwa [show x * (y - y') + (x - x') * y' = x * y - x' * y' by ring] at this
  obtain ⟨d0, hd0⟩ := Ultrafilter.eq_pure_of_finite (U.map (datum cd 𝔍))
  have h1 : ({d0} : Set _) ∈ U.map (datum cd 𝔍) := by rw [hd0]; exact Ultrafilter.mem_pure.2 rfl
  have hS : {n | datum cd 𝔍 n = d0} ∈ U := Ultrafilter.mem_map.1 h1
  set S := {n | datum cd 𝔍 n = d0} with hSdef
  have hSS : ∀ n ∈ S, ∀ m ∈ S, datum cd 𝔍 n = datum cd 𝔍 m := fun n hn m hm => hn.trans hm.symm
  have G0 : ∀ n (r : R n), cd n (elementWithCode cd (cd n r) n) = cd n r := fun n r => code_elementWithCode cd ⟨r, rfl⟩
  have G1 : ∀ n ∈ S, ∀ m ∈ S, ∀ r : R n, cd m (elementWithCode cd (cd n r) m) = cd n r := by
    intro n hn m hm r
    refine code_elementWithCode cd ?_
    have h := congrArg Prod.fst (hSS n hn m hm)
    simp only [datum] at h
    rw [← h]
    exact ⟨r, rfl⟩
  have Gadd : ∀ n ∈ S, ∀ m ∈ S, ∀ r s : R n,
      cd m (elementWithCode cd (cd n r) m + elementWithCode cd (cd n s) m) = cd n (r + s) := by
    intro n hn m hm r s
    have h := congrArg (fun d => d.2.2.1 (cd n r) (cd n s)) (hSS n hn m hm)
    simp only [datum] at h
    rw [← h]
    exact cadd n _ _ _ _ (G0 n r) (G0 n s)
  have Filtration_mul_mem : ∀ n ∈ S, ∀ m ∈ S, ∀ r s : R n,
      cd m (elementWithCode cd (cd n r) m * elementWithCode cd (cd n s) m) = cd n (r * s) := by
    intro n hn m hm r s
    have h := congrArg (fun d => d.2.2.2.1 (cd n r) (cd n s)) (hSS n hn m hm)
    simp only [datum] at h
    rw [← h]
    exact cmul n _ _ _ _ (G0 n r) (G0 n s)
  have hx : ∀ n ∈ S, ∃ x : R n →+* F, ∀ r, x r = ψ (elementWithCode cd (cd n r)) := by
    intro n hn
    have hadd : ∀ r s : R n, ψ (elementWithCode cd (cd n (r + s))) = ψ (elementWithCode cd (cd n r)) + ψ (elementWithCode cd (cd n s)) := by
      intro r s
      rw [← map_add]
      exact L1 S hS _ _ fun m hm => by rw [G1 n hn m hm, Pi.add_apply, Gadd n hn m hm]
    have hone : ψ (elementWithCode cd (cd n 1)) = 1 := by
      rw [← map_one ψ]
      refine L1 S hS _ _ fun m hm => ?_
      rw [G1 n hn m hm, Pi.one_apply]
      have h := congrArg (fun d => d.2.2.2.2) (hSS n hn m hm)
      simpa only [datum] using h
    have hmul : ∀ r s : R n, ψ (elementWithCode cd (cd n (r * s))) = ψ (elementWithCode cd (cd n r)) * ψ (elementWithCode cd (cd n s)) := by
      intro r s
      rw [← map_mul]
      exact L1 S hS _ _ fun m hm => by rw [G1 n hn m hm, Pi.mul_apply, Filtration_mul_mem n hn m hm]
    have hzero : ψ (elementWithCode cd (cd n 0)) = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    exact ⟨{ toFun := fun r => ψ (elementWithCode cd (cd n r))
             map_one' := hone
             map_mul' := hmul
             map_zero' := hzero
             map_add' := hadd }, fun r => rfl⟩
  choose x hxe using hx
  refine ⟨S, hS, x, fun n hn r hr => ?_, fun f => ?_⟩
  · rw [RingHom.mem_ker, hxe]
    have ha : cd n r ∈ cd n '' (𝔍 n : Set (R n)) := ⟨r, hr, rfl⟩
    rw [L1 S hS (elementWithCode cd (cd n r)) (idealElementWithCode cd 𝔍 (cd n r)) fun m hm => by
      rw [G1 n hn m hm]
      refine (code_idealElementWithCode cd 𝔍 ?_).symm
      have h := congrArg (fun d => d.2.1) (hSS n hn m hm)
      simp only [datum] at h
      rw [← h]
      exact ha]
    exact h𝔍 _ (idealElementWithCode_mem cd 𝔍 _)
  · obtain ⟨v, hv⟩ := Ultrafilter.eq_pure_of_finite (U.map fun n => cd n (f n))
    have h2 : ({v} : Set _) ∈ U.map (fun n => cd n (f n)) := by rw [hv]; exact Ultrafilter.mem_pure.2 rfl
    have hT : {n | cd n (f n) = v} ∈ U := Ultrafilter.mem_map.1 h2
    filter_upwards [hT] with n hn hnS
    rw [hxe]
    refine L1 _ (Filter.inter_mem hS hT) _ _ fun m hm => ?_
    rw [G1 n hnS m hm.1]
    exact hn.trans hm.2.symm

theorem intl (𝔎 𝔍 : ∀ n, Ideal (R n)) (c : ℕ)
    (hfin : ∀ n, Finite (R n ⧸ 𝔎 n) ∧ Nat.card (R n ⧸ 𝔎 n) ≤ c) (ψ : (∀ n, R n) →+* F)
    (hψ : ∀ f : ∀ n, R n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔎 n) → ψ f = 0)
    (h𝔍 : ∀ f : ∀ n, R n, (∀ n, f n ∈ 𝔍 n) → ψ f = 0) :
    ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* F, (∀ n hn, 𝔍 n ≤ RingHom.ker (x n hn)) ∧
      ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = ψ f := by
  have : ∀ n, ∃ e : R n ⧸ 𝔎 n → Fin c, Function.Injective e := fun n => by
    have := (hfin n).1
    let _ := Fintype.ofFinite (R n ⧸ 𝔎 n)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := R n ⧸ 𝔎 n) (β := Fin c)
      (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact (hfin n).2)
    exact ⟨e, e.injective⟩
  choose e he using this
  exact intl_code (fun n r => e n (Ideal.Quotient.mk _ r)) 𝔍 𝔎
    (fun n x y => by rw [(he n).eq_iff, Ideal.Quotient.eq]) ψ hψ h𝔍
end

end NormFunctor.UltrafilterPoints
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter

namespace NormFunctor.PointNormBounds
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem int_le {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {b : B} (hb : φ.IsIntegralElem b)
    (ψ : B →+* Ql l) (h : ∀ a, ‖ψ (φ a)‖ ≤ 1) : ‖ψ b‖ ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hb
  let ρ : A →+* Ol l := (ψ.comp φ).codRestrict (Ol l) fun a => mem_padicClosureIntegers_iff_norm_le_one₂.2 (h a)
  have h1 : IsIntegral (Ol l) (ψ b) := by
    refine ⟨p.map ρ, hm.map ρ, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap (Ol l) (Ql l)).comp ρ = ψ.comp φ := rfl
    rw [this, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  rw [← hy]
  exact mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2

theorem map_le {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (ζ : B →+* Ql l) (I : Ideal A)
    {ε : ℝ} (hε : 0 ≤ ε) (hI : ∀ a ∈ I, ‖ζ (φ a)‖ ≤ ε) (h1 : ∀ b, ‖ζ b‖ ≤ 1) :
    ∀ b ∈ I.map φ, ‖ζ b‖ ≤ ε := by
  intro b hb
  rw [Ideal.map, Ideal.span] at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact hI a ha
  | zero => simpa using hε
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    simpa using mul_le_mul (h1 a) hx (norm_nonneg _) zero_le_one

variable {h : ℕ}

noncomputable def ptAlg (fd : FiniteDimensional ℚ_[l] E) (x : PolarisedDeformation.PS E h →+* Ql l)
    (hx : ∀ o, x (MvPowerSeries.C o) = o) : (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).R →ₐ[OE E] Ql l :=
  { x with commutes' := fun o => hx o }

theorem ps_bd (fd : FiniteDimensional ℚ_[l] E) [IsLocalRing (PolarisedDeformation.PS E h)] (x : PolarisedDeformation.PS E h →+* Ql l)
    (hx : ∀ o, x (MvPowerSeries.C o) = o) : (∀ r, ‖x r‖ ≤ 1) ∧
    ∃ c < (1 : ℝ), 0 ≤ c ∧ ∀ N : ℕ, ∀ r ∈ maximalIdeal (PolarisedDeformation.PS E h) ^ N, ‖x r‖ ≤ c ^ N :=
  ⟨fun r => pt_le _ (ptAlg fd x hx) r, pt_pow _ (ptAlg fd x hx)⟩

theorem exists_norm_le_pow_of_mem_maximalIdeal_pow (fd : FiniteDimensional ℚ_[l] E) [IsLocalRing (PolarisedDeformation.PS E h)] (x : PolarisedDeformation.PS E h →+* Ql l)
    (hx : ∀ o, x (MvPowerSeries.C o) = o) (k : ℕ) :
    ∃ k', ∀ r ∈ maximalIdeal (PolarisedDeformation.PS E h) ^ k', ‖x r‖ ≤ ‖(l : Ql l)‖ ^ k := by
  obtain ⟨c, hc1, hc0, hc⟩ := (ps_bd fd x hx).2
  have hpos : 0 < ‖(l : Ql l)‖ ^ k := pow_pos (norm_pos_iff.2 l_ne) k
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hc1
  exact ⟨N, fun r hr => (hc N r hr).trans hN.le⟩

theorem ps_mem (fd : FiniteDimensional ℚ_[l] E) [IsLocalRing (PolarisedDeformation.PS E h)] (x : PolarisedDeformation.PS E h →+* Ql l)
    (hx : ∀ o, x (MvPowerSeries.C o) = o) (E1 : Cf l) (hE : E ≤ E1) (fd1 : FiniteDimensional ℚ_[l] E1)
    (hX : ∀ i, x (MvPowerSeries.X i) ∈ E1) (r : PolarisedDeformation.PS E h) : x r ∈ E1 := by
  have polarization_condition : ∀ q : MvPolynomial (Fin h) (OE E), x (q : MvPowerSeries (Fin h) (OE E)) ∈ E1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.coe_C, hx]
      exact hE (mem_coefficientRing_iff.1 a.2).1
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]; exact mul_mem hp (hX i)
  have hcl : IsClosed (E1 : Set (Ql l)) :=
    Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule E1.toSubalgebra)
  obtain ⟨c, hc1, hc0, hc⟩ := (ps_bd fd x hx).2
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
  refine ⟨x (MvPowerSeries.truncTotal N r : MvPowerSeries (Fin h) (OE E)) , polarization_condition _, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (hc N _ (Ideal.pow_right_mono LocalLiftingRing.A.variableIdeal_le_maximalIdeal N (LocalLiftingRing.A.tail r N))).trans_lt hN
section
variable [IsLocalRing (PS E h)]
  {W : Type} [Group W] [Finite W] {R : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)]
  {s : ∀ n, PS E h →+* FixedPoints.subring (R n) W} {𝔄 : Ideal (∀ n, FixedPoints.subring (R n) W)}

omit [IsLocalRing (PS E h)] [Finite W] in
theorem ext1 {P : Type} [CommRing P] (σ : PS E h →+* P) (α : P →+* ∀ n, FixedPoints.subring (R n) W)
    (z : P →+* Ql l) (hα : α.comp σ = RingHom.pi s)
    (hfin : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite) (hz : 𝔄.comap α ≤ RingHom.ker z) :
    ∃ zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l, zt.comp α = z ∧ 𝔄 ≤ RingHom.ker zt := by
  have hint : ((Ideal.Quotient.mk 𝔄).comp α).IsIntegral := by
    refine RingHom.IsIntegral.tower_top σ _ ?_
    rw [RingHom.comp_assoc, hα]
    exact hfin.to_isIntegral
  obtain ⟨z', hz', -⟩ := IntegralPointExtension.ext_pt _ hint z ⊥ fun a ha =>
    hz (show α a ∈ 𝔄 from Ideal.Quotient.eq_zero_iff_mem.1 (Ideal.mem_bot.1 (Ideal.mem_comap.1 ha)))
  refine ⟨z'.comp (Ideal.Quotient.mk 𝔄), ?_, fun b hb => ?_⟩
  · rw [RingHom.comp_assoc]
    exact hz'
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]

omit [Finite W] in
theorem ext2 [Finite W] (𝔍 : ∀ n, Ideal (R n)) (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l)
    (hJ : ∀ b : ∀ n, FixedPoints.subring (R n) W, (∀ n, (b n : R n) ∈ 𝔍 n) → zt b = 0) :
    ∃ zz0 : (∀ n, R n) →+* Ql l, zz0.comp (IntegralPointExtension.incl W R) = zt ∧
      ∀ f : ∀ n, R n, (∀ n, f n ∈ 𝔍 n) → zz0 f = 0 := by
  obtain ⟨z', hz', hI⟩ := IntegralPointExtension.ext_pt (IntegralPointExtension.incl W R) IntegralPointExtension.incl_int zt (Ideal.pi 𝔍) fun b hb =>
    hJ b fun n => (Ideal.mem_pi _ _).1 hb n
  exact ⟨z', hz', fun f hf => hI ((Ideal.mem_pi _ _).2 hf)⟩

theorem sum_le {ι : Type} (t : Finset ι) (g : ι → Ql l) {ε : ℝ} (h0 : 0 ≤ ε) (hg : ∀ i, ‖g i‖ ≤ ε) :
    ‖∑ i ∈ t, g i‖ ≤ ε := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg a) ih)

omit [Finite W] in
theorem norm_le_one_on_fixedPoints (fd : FiniteDimensional ℚ_[l] E) (hfin : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite)
    (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l) (hA : 𝔄 ≤ RingHom.ker zt)
    (hx0 : ∀ o, zt (RingHom.pi s (MvPowerSeries.C o)) = o) (b : ∀ n, FixedPoints.subring (R n) W) :
    ‖zt b‖ ≤ 1 := by
  let zq := Ideal.Quotient.lift 𝔄 zt fun a ha => hA ha
  have := int_le _ (hfin.to_isIntegral (Ideal.Quotient.mk 𝔄 b)) zq fun a =>
    (ps_bd fd (zt.comp (RingHom.pi s)) hx0).1 a
  exact this

theorem norm_le_one_of_extension (fd : FiniteDimensional ℚ_[l] E) (hfin : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite)
    (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l) (hA : 𝔄 ≤ RingHom.ker zt)
    (hx0 : ∀ o, zt (RingHom.pi s (MvPowerSeries.C o)) = o) (zz0 : (∀ n, R n) →+* Ql l)
    (hzz : zz0.comp (IntegralPointExtension.incl W R) = zt) (f : ∀ n, R n) : ‖zz0 f‖ ≤ 1 :=
  int_le _ (IntegralPointExtension.incl_int f) zz0 fun b => by
    rw [← RingHom.comp_apply, hzz]
    exact norm_le_one_on_fixedPoints fd hfin zt hA hx0 b

end

end NormFunctor.PointNormBounds
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter

namespace NormFunctor.SmallValueField
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} [IsLocalRing (PS E h)]
  {W : Type} [Group W] [Finite W] {R : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)]
  {s : ∀ n, PS E h →+* FixedPoints.subring (R n) W} {𝔄 : Ideal (∀ n, FixedPoints.subring (R n) W)}

omit [Finite W] in
theorem valFld (fd : FiniteDimensional ℚ_[l] E) (hfin : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite)
    {G : ℕ} (γ : ∀ n, Fin G → R n)
    (hγ : ∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤)
    (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l) (hA : 𝔄 ≤ RingHom.ker zt)
    (hx0 : ∀ o, zt (RingHom.pi s (MvPowerSeries.C o)) = o) (zz0 : (∀ n, R n) →+* Ql l)
    (hzz : zz0.comp (IntegralPointExtension.incl W R) = zt) :
    ∃ E' : Cf l, E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧ ∀ f, zz0 f ∈ E' := by
  let _ := ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).toAlgebra
  obtain ⟨S, hS⟩ := hfin.1
  let zq := Ideal.Quotient.lift 𝔄 zt fun a ha => hA ha
  let v : Fin h ⊕ (S ⊕ Fin G) → Ql l := Sum.elim (fun i => zt (RingHom.pi s (MvPowerSeries.X i)))
    (Sum.elim (fun a => zq a) fun i => zz0 fun n => γ n i)
  let E' : Cf l := E ⊔ IntermediateField.adjoin ℚ_[l] (Set.range v)
  have fd' : FiniteDimensional ℚ_[l] E' := by
    have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range v)) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
    infer_instance
  have hv : ∀ j, v j ∈ E' := fun j => le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  have h0 : ∀ r, zt (RingHom.pi s r) ∈ E' :=
    PointNormBounds.ps_mem fd (zt.comp (RingHom.pi s)) hx0 E' le_sup_left fd' fun i => hv (Sum.inl i)
  have h1 : ∀ b, zt b ∈ E' := by
    intro b
    have hb : Ideal.Quotient.mk 𝔄 b ∈ Submodule.span (PS E h) (S : Set (_ ⧸ 𝔄)) := by rw [hS]; trivial
    have : zq (Ideal.Quotient.mk 𝔄 b) ∈ E' := by
      generalize Ideal.Quotient.mk 𝔄 b = y at hb ⊢
      induction hb using Submodule.span_induction with
      | mem y hy => exact hv (Sum.inr (Sum.inl ⟨y, hy⟩))
      | zero => rw [map_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
      | smul r y _ hy => rw [Algebra.smul_def, map_mul]; exact mul_mem (h0 r) hy
    exact this
  refine ⟨E', le_sup_left, fd', fun f => ?_⟩
  obtain ⟨b, rfl⟩ := IntegralPointExtension.span_dec γ hγ f
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, ← RingHom.comp_apply zz0 (IntegralPointExtension.incl W R), hzz]
  exact mul_mem (h1 _) (hv (Sum.inr (Sum.inr i)))

theorem small (fd : FiniteDimensional ℚ_[l] E) (hfin : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite)
    {U : Ultrafilter ℕ} (hI : Intl U s 𝔄) {G : ℕ} (γ : ∀ n, Fin G → R n)
    (hγ : ∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤)
    (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l) (hA : 𝔄 ≤ RingHom.ker zt)
    (hx0 : ∀ o, zt (RingHom.pi s (MvPowerSeries.C o)) = o) (zz0 : (∀ n, R n) →+* Ql l)
    (hzz : zz0.comp (IntegralPointExtension.incl W R) = zt) (k : ℕ) :
    ∃ (c : ℕ) (𝔨 : ∀ n, Ideal (FixedPoints.subring (R n) W)),
      (∀ n, Finite (FixedPoints.subring (R n) W ⧸ 𝔨 n) ∧ Nat.card (FixedPoints.subring (R n) W ⧸ 𝔨 n) ≤ c) ∧
      ∀ f : ∀ n, R n, (∀ᶠ n in (U : Filter ℕ), f n ∈ (𝔨 n).map (FixedPoints.subring (R n) W).subtype) →
        ‖zz0 f‖ ≤ ‖(l : Ql l)‖ ^ k := by
  obtain ⟨k', hk'⟩ := PointNormBounds.exists_norm_le_pow_of_mem_maximalIdeal_pow fd (zt.comp (RingHom.pi s)) hx0 k
  obtain ⟨c, 𝔨, hc, hI'⟩ := hI k'
  have hε : (0 : ℝ) ≤ ‖(l : Ql l)‖ ^ k := pow_nonneg (norm_nonneg _) k
  have hz1 := PointNormBounds.norm_le_one_on_fixedPoints fd hfin zt hA hx0
  have hzz' : ∀ b, zz0 (IntegralPointExtension.incl W R b) = zt b := fun b => by rw [← RingHom.comp_apply, hzz]
  have K1 : ∀ b : ∀ n, FixedPoints.subring (R n) W, (∀ᶠ n in (U : Filter ℕ), b n ∈ 𝔨 n) →
      ‖zt b‖ ≤ ‖(l : Ql l)‖ ^ k := by
    intro b hb
    obtain ⟨y, hy, m, hm, rfl⟩ := Submodule.mem_sup.1 (hI' b hb)
    rw [map_add, hA hy, zero_add]
    exact PointNormBounds.map_le (RingHom.pi s) zt _ hε (fun a ha => hk' a ha) hz1 m hm
  refine ⟨c, 𝔨, hc, fun f hf => ?_⟩
  classical
  have hd : ∀ n, ∃ b : Fin G → FixedPoints.subring (R n) W,
      f n ∈ (𝔨 n).map (FixedPoints.subring (R n) W).subtype →
        (∀ i, b i ∈ 𝔨 n) ∧ f n = ∑ i, (b i : R n) * γ n i := by
    intro n
    by_cases hn : f n ∈ (𝔨 n).map (FixedPoints.subring (R n) W).subtype
    · obtain ⟨b, hb, he⟩ := IntegralPointExtension.map_dec _ (γ n) (hγ n) (𝔨 n) (f n) hn
      exact ⟨b, fun _ => ⟨hb, he⟩⟩
    · exact ⟨0, fun h' => absurd h' hn⟩
  choose bb hbb using hd
  let ind : ∀ n, FixedPoints.subring (R n) W := fun n =>
    if f n ∈ (𝔨 n).map (FixedPoints.subring (R n) W).subtype then 0 else 1
  let e := f - ∑ i, IntegralPointExtension.incl W R (fun n => bb n i) * (fun n => γ n i)
  have he : f = ∑ i, IntegralPointExtension.incl W R (fun n => bb n i) * (fun n => γ n i) + e * IntegralPointExtension.incl W R ind := by
    funext n
    simp only [e, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, IntegralPointExtension.incl_apply, ind]
    split_ifs with hn
    · rw [← (hbb n hn).2]
      simp
    · simp
  have hb' : ∀ i, ‖zt (fun n => bb n i)‖ ≤ ‖(l : Ql l)‖ ^ k := fun i =>
    K1 _ (hf.mono fun n hn => (hbb n hn).1 i)
  have hind : ‖zt ind‖ ≤ ‖(l : Ql l)‖ ^ k := K1 _ (hf.mono fun n hn => by simp [ind, hn])
  have h2 := PointNormBounds.norm_le_one_of_extension fd hfin zt hA hx0 zz0 hzz
  rw [he, map_add, map_sum, map_mul, hzz']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine PointNormBounds.sum_le _ _ hε fun i => ?_
    rw [map_mul, hzz', norm_mul]
    simpa using mul_le_mul (hb' i) (h2 _) (norm_nonneg _) hε
  · rw [norm_mul]
    simpa using mul_le_mul (h2 e) hind (norm_nonneg _) zero_le_one
end NormFunctor.SmallValueField
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter

namespace NormFunctor.ProductPointAnnihilation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} [IsLocalRing (PS E h)]
  {W : Type} [Group W] [Finite W] {R : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)]
  {s : ∀ n, PS E h →+* FixedPoints.subring (R n) W} {𝔄 : Ideal (∀ n, FixedPoints.subring (R n) W)}

theorem core (fd : FiniteDimensional ℚ_[l] E) (hfin : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite)
    {U : Ultrafilter ℕ} (hI : Intl U s 𝔄) (𝔍 : ∀ n, Ideal (R n)) {G : ℕ} (γ : ∀ n, Fin G → R n)
    (hγ : ∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤)
    (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l) (hA : 𝔄 ≤ RingHom.ker zt)
    (hx0 : ∀ o, zt (RingHom.pi s (MvPowerSeries.C o)) = o) (zz0 : (∀ n, R n) →+* Ql l)
    (hzz : zz0.comp (IntegralPointExtension.incl W R) = zt) (hJ0 : ∀ f : ∀ n, R n, (∀ n, f n ∈ 𝔍 n) → zz0 f = 0) :
    ∃ (E' : Cf l) (zz : (∀ n, R n) →+* OE E'), E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧
      (∀ f, (zz f : Ql l) = zz0 f) ∧
      ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* OE E' ⧸ Ideal.span {(l : OE E') ^ k},
        (∀ n hn, 𝔍 n ≤ RingHom.ker (x n hn)) ∧
        ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = Ideal.Quotient.mk _ (zz f) := by
  obtain ⟨E', hEE', fdE', hmem⟩ := SmallValueField.valFld fd hfin γ hγ zt hA hx0 zz0 hzz
  have h2 := PointNormBounds.norm_le_one_of_extension fd hfin zt hA hx0 zz0 hzz
  let zz : (∀ n, R n) →+* OE E' := zz0.codRestrict (OE E') fun f => mem_coefficientRing_iff.2 ⟨hmem f, h2 f⟩
  refine ⟨E', zz, hEE', fdE', fun f => rfl, fun k => ?_⟩
  obtain ⟨c, 𝔨, hc, hsm⟩ := SmallValueField.small fd hfin hI γ hγ zt hA hx0 zz0 hzz k
  exact UltrafilterPoints.intl (fun n => (𝔨 n).map (FixedPoints.subring (R n) W).subtype) 𝔍 (c ^ G)
    (fun n => IntegralPointExtension.card_map _ (γ n) (hγ n) (𝔨 n) c (hc n).1 (hc n).2)
    ((Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ k})).comp zz)
    (fun f hf => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine dvd_of_norm ?_ ?_
      · simpa using pow_ne_zero k l_ne
      · simpa [show ((zz f : OE E') : Ql l) = zz0 f from rfl] using hsm f hf)
    (fun f hf => by rw [RingHom.comp_apply, show zz f = 0 from Subtype.ext (hJ0 f hf), map_zero])

theorem final {P : Type} [CommRing P] (σ : PS E h →+* P) (α : P →+* ∀ n, FixedPoints.subring (R n) W)
    (z : P →+* Ql l) (fd : FiniteDimensional ℚ_[l] E) (hα : α.comp σ = RingHom.pi s)
    (hfin : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite) {U : Ultrafilter ℕ} (hI : Intl U s 𝔄)
    (𝔍 : ∀ n, Ideal (R n)) {G : ℕ} (γ : ∀ n, Fin G → R n)
    (hγ : ∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤)
    (hz : ∀ o : OE E, z (σ (MvPowerSeries.C o)) = o)
    (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l) (hzt : zt.comp α = z) (hA : 𝔄 ≤ RingHom.ker zt)
    (hJ : ∀ b : ∀ n, FixedPoints.subring (R n) W, (∀ n, (b n : R n) ∈ 𝔍 n) → zt b = 0) :
    ∃ (E' : Cf l) (zz : (∀ n, R n) →+* OE E'), E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧
      (∀ f, (zz (fun n => (α f n : R n)) : Ql l) = z f) ∧
      ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* OE E' ⧸ Ideal.span {(l : OE E') ^ k},
        (∀ n hn, 𝔍 n ≤ RingHom.ker (x n hn)) ∧
        ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = Ideal.Quotient.mk _ (zz f) := by
  have hx0 : ∀ o, zt (RingHom.pi s (MvPowerSeries.C o)) = o := fun o => by
    rw [← hα, RingHom.comp_apply, ← RingHom.comp_apply zt α, hzt]
    exact hz o
  obtain ⟨zz0, hzz, hJ0⟩ := PointNormBounds.ext2 𝔍 zt hJ
  obtain ⟨E', zz, hEE', fdE', hzz0, hk⟩ := core fd hfin hI 𝔍 γ hγ zt hA hx0 zz0 hzz hJ0
  refine ⟨E', zz, hEE', fdE', fun f => ?_, hk⟩
  rw [hzz0]
  show zz0 (IntegralPointExtension.incl W R (α f)) = z f
  rw [← RingHom.comp_apply zz0, hzz, ← RingHom.comp_apply zt α, hzt]

omit [Finite W] in
theorem kill (zt : (∀ n, FixedPoints.subring (R n) W) →+* Ql l) (hA : 𝔄 ≤ RingHom.ker zt)
    (a b : ∀ n, FixedPoints.subring (R n) W) (ha : zt a ≠ 0) (c : ℕ) (hc : c ≠ 0)
    (hm : (c : ∀ n, FixedPoints.subring (R n) W) * (a * b) ∈ 𝔄.radical) : zt b = 0 := by
  obtain ⟨m, hm⟩ := hm
  have h1 := hA hm
  rw [RingHom.mem_ker, map_pow] at h1
  have h2 := pow_eq_zero_iff'.1 h1 |>.1
  rw [map_mul, map_mul, map_natCast] at h2
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (Nat.cast_ne_zero.2 hc)
  · exact (mul_eq_zero.1 h).resolve_left ha
end NormFunctor.ProductPointAnnihilation


theorem NormFunctor.C.pts_holds₃ : NormFunctor.C.Pts := by
  intro l _ E h _ U W _ _ R _ _ s 𝔄 𝔍 G γ P _ σ α g z fd hα hfin hI hγ hg hz hker hzg
  obtain ⟨zt, hzt, hA⟩ := NormFunctor.PointNormBounds.ext1 σ α z hα hfin hker
  have hzg' : zt (α g) ≠ 0 := by rwa [← RingHom.comp_apply zt α, hzt]
  refine NormFunctor.ProductPointAnnihilation.final σ α z fd hα hfin hI 𝔍 γ hγ hz zt hzt hA fun b hb => ?_
  obtain ⟨c, hc, hm⟩ := hg b hb
  exact NormFunctor.ProductPointAnnihilation.kill zt hA (α g) b hzg' c hc hm

theorem NormFunctor.C.pts2_holds : NormFunctor.C.PointsWithFiniteIdealFamilies := by
  intro l _ E h _ U W _ _ R _ _ s 𝔄 κ _ _ 𝔍 G γ P _ σ α g z fd hα hfin hI hγ hg hz hker hzg
  obtain ⟨zt, hzt, hA⟩ := NormFunctor.PointNormBounds.ext1 σ α z hα hfin hker
  have hzg' : zt (α g) ≠ 0 := by rwa [← RingHom.comp_apply zt α, hzt]
  have hi : ∃ i, ∀ b : ∀ n, FixedPoints.subring (R n) W, (∀ n, (b n : R n) ∈ 𝔍 i n) → zt b = 0 := by
    by_contra hne
    have hne' : ∀ i, ∃ b : ∀ n, FixedPoints.subring (R n) W, (∀ n, (b n : R n) ∈ 𝔍 i n) ∧ zt b ≠ 0 :=
      fun i => by_contra fun h' => hne ⟨i, fun b hb => by_contra fun h'' => h' ⟨b, hb, h''⟩⟩
    choose bb hbb hne using hne'
    obtain ⟨c, hc, hm⟩ := hg bb hbb
    have h0 := NormFunctor.ProductPointAnnihilation.kill zt hA (α g) (∏ i, bb i) hzg' c hc hm
    rw [map_prod] at h0
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    exact hne i hi
  obtain ⟨i, hi⟩ := hi
  obtain ⟨E', zz, h1, h2, h3, h4⟩ := NormFunctor.ProductPointAnnihilation.final σ α z fd hα hfin hI (𝔍 i) γ hγ hz zt hzt hA hi
  exact ⟨i, E', zz, h1, h2, h3, h4⟩
end
