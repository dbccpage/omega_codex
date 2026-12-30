import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.MaximalIdeal
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.Basic
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.LocalFlatnessCriterion

namespace RamanujanBound.Formal

open IsLocalRing RegularLocal RingTheory.Sequence

variable {k : Type} [Field k] {d : ℕ} {ι κ : Type} [Fintype ι]

theorem Chart.le_dim : d ≤ ringKrullDim (MvPowerSeries (Fin d) k) := by
  induction d with
  | zero => exact ringKrullDim_nonneg_of_nontrivial
  | succ d ih =>
    rw [(MvPowerSeries.finSuccEquiv k d).toRingEquiv.ringKrullDim, Nat.cast_succ]
    exact (add_le_add ih le_rfl).trans ringKrullDim_succ_le_ringKrullDim_powerseries

instance Chart.isRegularLocalRing : IsRegularLocalRing (MvPowerSeries (Fin d) k) := by
  refine .of_spanFinrank_maximalIdeal_le _ (le_trans (Nat.cast_le.2 ?_) le_dim)
  rw [maximalIdeal_eq, ← Set.image_univ]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans (by simp))

structure IsParameters (z : ι → MvPowerSeries (Fin d) k) : Prop where
  card : Fintype.card ι = d
  radical : (Ideal.span (.range z)).radical = maximalIdeal _

variable {z : ι → MvPowerSeries (Fin d) k}

theorem IsParameters.mem (h : IsParameters z) (i : ι) : z i ∈ maximalIdeal _ := h.radical.le (Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩))

theorem IsParameters.mem_of_mul (h : IsParameters z) {s : Set ι} {j : ι} (n : j ∉ s) {f : MvPowerSeries (Fin d) k}
    (m : z j * f ∈ Ideal.span (z '' s)) : f ∈ Ideal.span (z '' s) := by
  classical
  lift s to Finset ι using s.toFinite
  have e (l : List ι) : Ideal.ofList (l.map z) = .span (z '' {i | i ∈ l}) := congrArg Ideal.span (by ext; simp)
  obtain ⟨l, r, E, len⟩ := exists_isWeaklyRegular (R := MvPowerSeries (Fin d) k)
  have := Depth.isWeaklyRegular (I := ⊥) (l := (s.toList ++ [j] ++ (insert j s)ᶜ.toList).map z)
    ⟨l, rfl, fun a m => E.le (Ideal.subset_span m), r⟩ bot_le (List.forall_mem_map.2 fun i _ => h.mem i) ?_
  · rw [List.map_append, isWeaklyRegular_append_iff, List.map_append, List.map_singleton, isWeaklyRegular_snoc] at this
    simpa [e, m] using this.1.2 f
  rw [e, bot_sup_eq, Set.eq_univ_of_forall (s := {i | i ∈ (_ : List ι)}) fun i => by simp; tauto, Set.image_univ]
  have : Ring.KrullDimLE 0 (_ ⧸ Ideal.span (.range z)) := Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun P m =>
    (maximalIdeal.isMaximal _).eq_of_le m.1.1.ne_top (h.radical ▸ m.1.1.radical_le_iff.2 m.1.2) ▸ inferInstance
  refine (add_le_add (Ring.krullDimLE_iff.1 this) (Nat.cast_le.2 (?_ : _ ≤ d))).trans (by simpa [len] using Chart.le_dim)
  simp only [← h.card, ← (insert j s).card_add_card_compl, Finset.card_insert_of_notMem n, List.length_map, List.length_append, Finset.length_toList]
  rfl

theorem IsParameters.flat_quotient (h : IsParameters z) {g : κ → ι} (i : g.Injective) {s : Set ι} (n : ∀ j, g j ∉ s) :
    (MvPolynomial.aeval (R := k) fun j => Ideal.Quotient.mk (.span (z '' s)) (z (g j))).toRingHom.Flat := by
  have := Fintype.ofInjective g i
  have main {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (φ : MvPolynomial κ k →+* S) (m : ∀ j, φ (.X j) ∈ maximalIdeal S)
      (r : IsWeaklyRegular S (Finset.univ.toList.map fun j => φ (.X j))) : φ.Flat := by
    let _ := φ.toAlgebra
    have t := torFree_ofList ((isWeaklyRegular_map_algebraMap_iff S S (Finset.univ.toList.map (.X : κ → MvPolynomial κ k))).1 (by rwa [List.map_map]))
    have e : Ideal.ofList (Finset.univ.toList.map .X) = RingHom.ker (MvPolynomial.constantCoeff (σ := κ) (R := k)) := by
      ext P
      simpa [Finsupp.degree_eq_zero_iff, Ideal.ofList, MvPolynomial.idealOfVars, Set.range, MvPolynomial.constantCoeff_eq] using P.mem_pow_idealOfVars_iff' 1
    refine Module.Flat.iff_lTensor_injective'.2 fun I => (torFree_of_class S (fun _ => True) (fun I _ => ?_) trivial).injective
    refine or_iff_not_imp_right.2 fun no => ?_
    obtain rfl | ne := eq_or_ne I ⊤
    · exact torFree_top
    rwa [← (e ▸ RingHom.ker_isMaximal_of_surjective _ fun a => ⟨MvPolynomial.C a, by simp⟩ : Ideal.IsMaximal (.ofList _)).eq_of_le ne
      (Ideal.span_le.2 (List.forall_mem_map.2 fun j _ => by_contra fun n => no ⟨_, n, m j, trivial, trivial⟩))]
  let q := Ideal.Quotient.mk (.span (z '' s))
  have := Ideal.Quotient.nontrivial_iff.2 <| ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top <|
    (Ideal.span_le (s := z '' s)).2 (Set.forall_mem_image.2 fun i _ => h.mem i)
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  refine main _ (fun j => by simpa using map_nonunit q _ (h.mem (g j))) ?_
  suffices ∀ l : List κ, l.Nodup → IsWeaklyRegular (_ ⧸ Ideal.span (z '' s)) (l.map fun j => q (z (g j))) by
    simpa using this _ Finset.univ.nodup_toList
  intro l nd
  induction l using List.reverseRecOn with
  | nil => exact .nil ..
  | append_singleton l j ih =>
    have e (f) : q f ∈ Ideal.ofList (l.map fun j => q (z (g j))) ↔ f ∈ Ideal.span (z '' (g '' {j | j ∈ l} ∪ s)) := by
      rw [Set.image_union, Ideal.span_union, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Ideal.ofList]
      congr! 2; ext; simp [q]
    rw [List.map_append, List.map_singleton, isWeaklyRegular_snoc]
    refine ⟨ih nd.of_append_left, Ideal.Quotient.mk_surjective.forall.2 fun f m => ?_⟩
    rw [smul_eq_mul, Ideal.mul_top] at m ⊢
    exact (e f).2 (h.mem_of_mul (by simpa [n, i.eq_iff] using nd.disjoint) ((e (z (g j) * f)).1 m))

theorem IsParameters.flat (h : IsParameters z) {g : κ → ι} (i : g.Injective) : (MvPolynomial.aeval (R := k) (z ∘ g)).toRingHom.Flat := by
  let e := (Ideal.quotientEquivAlgOfEq k (by simp : Ideal.span (z '' ∅) = ⊥)).trans (.quotientBot k _)
  have := (h.flat_quotient i (s := ∅) fun _ => id).comp (.of_bijective (f := e.toAlgHom.toRingHom) e.bijective)
  have E := MvPolynomial.comp_aeval (fun j => Ideal.Quotient.mk _ (z (g j))) e.toAlgHom
  exact (congrArg (fun φ : _ →ₐ[k] _ => φ.toRingHom.Flat) E).mp this

end RamanujanBound.Formal
