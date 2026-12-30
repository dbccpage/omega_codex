import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Defs

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

variable {F : Type} [Field F] [NumberField F] {bad bad' : Finset ℕ} {Z Z' : Completion.System F} {Y : Completion.System ℚ}

omit [NumberField F] in
theorem traces_product (Z Z' : Completion.System F) : traces (product Z Z') = traces Z * traces Z' := by
  ext v
  have left (a : ℂ) : ((Z' v).map (a * ·)).sum = a * (Z' v).sum := (map_multiset_sum (AddMonoidHom.mulLeft a) _).symm
  simp only [traces, product, Multiset.sum_bind, left, Pi.mul_apply]
  exact (map_multiset_sum (AddMonoidHom.mulRight (Z' v).sum) _).symm

private theorem almost_all_good (bad : Finset ℕ) : ∀ᶠ v : Place F in cofinite, v.residueChar ∉ bad :=
  tendsto_residueChar.eventually bad.eventually_cofinite_notMem

private theorem bind_of_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (g : ℂ → Multiset ℂ) : (∑ i ∈ s, a i).bind g = ∑ i ∈ s, (a i).bind g :=
  map_sum (⟨⟨(·.bind g), Multiset.zero_bind g⟩, fun a b => Multiset.add_bind a b g⟩ : Multiset ℂ →+ Multiset ℂ) a s

private theorem map_of_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (g : ℂ → ℂ) : (∑ i ∈ s, a i).map g = ∑ i ∈ s, (a i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) a s

private theorem bind_to_sum {ι : Type} (s : Finset ι) (a : Multiset ℂ) (g : ι → ℂ → Multiset ℂ) :
    (a.bind fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, a.bind (g i) := by
  induction a using Multiset.induction <;> simp [Finset.sum_add_distrib, *]

private theorem of_sums {ι : Type} [Fintype ι] {π : ι → RamanujanSelberg.RealIsobaricSum F} (unitary : ∀ i, (π i).Unitary) (i₀ : ι) (pos : 0 < (π i₀).rank)
    (sat : ∀ v : Place F, v.residueChar ∉ bad → ∃ b : ι → Multiset ℂ, (∀ i, (π i).HasIsobaricSatakeParameters v (b i)) ∧ Z v = ∑ i, b i ∧ ∀ z ∈ Z v, ‖z‖ = 1) :
    IsAutomorphic bad Z := by
  obtain ⟨k, -⟩ := Finset.nonempty_of_sum_ne_zero pos.ne'
  refine ⟨Σ i, Fin (π i).r, inferInstance, ⟨i₀, k⟩, fun x => (π x.1).f x.2, fun v good => ?_⟩
  obtain ⟨b, hb, eq, unit⟩ := sat v good
  choose c hc sum using hb
  refine ⟨fun x => (satake_eq (hc x.1 x.2)).symm ▸ hc x.1 x.2, ?_, unit⟩
  rw [eq, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (sum i).trans (Finset.sum_congr rfl fun k _ => by simp [unitary i k, satake_eq (hc i k)])

namespace IsAutomorphic

theorem mono (h : IsAutomorphic bad Z) (le : bad ⊆ bad') : IsAutomorphic bad' Z := by
  obtain ⟨ι, finite, nonempty, f, h⟩ := h
  exact ⟨ι, finite, nonempty, f, fun v good => h v fun mem => good (le mem)⟩

theorem isAutomorphic_of_isobaric {π : RamanujanSelberg.RealIsobaricSum F} (unitary : π.Unitary)
    (sat : ∀ v : Place F, v.residueChar ∉ bad → π.HasIsobaricSatakeParameters v (Z v) ∧ Z v ≠ 0 ∧ ∀ z ∈ Z v, ‖z‖ = 1) : IsAutomorphic bad Z := by
  refine of_sums (π := fun _ : Unit => π) (fun _ => unitary) () ?_ fun v good => ⟨fun _ => Z v, fun _ => (sat v good).1, by simp, (sat v good).2.2⟩
  obtain ⟨v, good⟩ := exists_place (almost_all_good (F := F) bad)
  obtain ⟨⟨b, -, eq⟩, ne, -⟩ := sat v good
  exact Finset.sum_pos (fun i _ => (π.f i).pos) (Finset.nonempty_of_sum_ne_zero (eq ▸ ne))

theorem exists_bound (h : IsAutomorphic bad Z) : ∃ C, ∀ v, ‖traces Z v‖ ≤ C := by
  obtain ⟨ι, _, -, f, h⟩ := h
  refine exists_bound_of_eventually (C := (∑ i, (f i).n : ℕ)) ((almost_all_good bad).mono fun v good => ?_)
  obtain ⟨sat, eq, unit⟩ := h v good
  have card : (Z v).card = ∑ i, (f i).n := by rw [eq, Multiset.card_sum]; exact Finset.sum_congr rfl fun i _ => (sat i).1
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr rfl unit, ← card]
  simp

theorem mul (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (h : IsAutomorphic bad Z) (h' : IsAutomorphic bad Z') : IsAutomorphic bad (product Z Z') := by
  obtain ⟨ι, _, ⟨i₀⟩, f, h⟩ := h
  obtain ⟨κ, _, ⟨k₀⟩, g, h'⟩ := h'
  have tempered (i) : (f i).IsTemperedAtAlmostAllPlaces := (almost_all_good bad).mono fun v good =>
    ⟨_, (h v good).1 i, fun z hz => (h v good).2.2 z ((h v good).2.1 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩)⟩
  choose π rank unitary sat _ using fun x : ι × κ => tensor (f x.1) (g x.2) (tempered x.1)
  refine of_sums unitary (i₀, k₀) ((Nat.mul_pos (f i₀).pos (g k₀).pos).trans_eq (rank (i₀, k₀)).symm) fun v good => ?_
  obtain ⟨hf, eq, unit⟩ := h v good
  obtain ⟨hg, eq', unit'⟩ := h' v good
  refine ⟨_, fun x => sat x v _ _ (hf x.1) (hg x.2), ?_, fun z hz => ?_⟩
  · rw [product, eq, eq', bind_of_sum, Fintype.sum_prod_type]
    simp only [map_of_sum, bind_to_sum]
  · simp only [product, Multiset.mem_bind, Multiset.mem_map] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [norm_mul, unit a ha, unit' b hb, mul_one]

theorem induce (induction : RamanujanSelberg.C1 ℚ F) (h : IsAutomorphic bad Z) (ramified : ramifiedPrimes F ⊆ bad) : IsAutomorphic bad (inducedAt Z) := by
  obtain ⟨ι, _, ⟨i₀⟩, f, h⟩ := h
  choose π rank unitary sat _ using fun i => induction (f i)
  refine of_sums unitary i₀ ((Nat.mul_pos (f i₀).pos Module.finrank_pos).trans_eq (rank i₀).symm) fun v good => ?_
  have above (w : Place F) (mem : w ∈ primesAbove F {v.residueChar}) := h w ((mem_primesAbove_singleton.1 mem).symm ▸ good)
  have finite (X : Completion.System F) :
      inducedAt X v = ∑ w ∈ primesAbove F {v.residueChar}, (X w).bind (Polynomial.nthRoots (residueDegree w)) := by
    rw [inducedAt, show {w : Place F | w.under (𝓞 ℚ) = v} = ↑(primesAbove F {v.residueChar}) from
      Set.ext fun w => under_eq_iff.trans mem_primesAbove_singleton.symm, finsum_mem_coe_finset]
    rfl
  refine ⟨fun i => inducedAt (satake (f i)) v, fun i => ?_, ?_, fun z hz => ?_⟩
  · have := sat i v (satake (f i)) fun w e => ⟨w.ramificationIdx_ringOfIntegers_rat.trans (by_contra fun ne => good <| ramified <|
      Nat.mem_primeFactors.2 ⟨v.residueChar_prime, Int.natCast_dvd.1 <|
        (dvd_discr_iff_exists_ramificationIdx_ne_one F v.residueChar_prime).2 ⟨w, under_eq_iff.1 e, ne⟩, Int.natAbs_ne_zero.2 (discr_ne_zero F)⟩),
      (above w (mem_primesAbove_singleton.2 (under_eq_iff.1 e))).1 i⟩
    simp only [inertiaDeg_rat] at this
    exact this
  · simp only [finite]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w mem => by rw [(above w mem).2.1, bind_of_sum]
  · simp only [finite, Multiset.mem_sum, Multiset.mem_bind, Polynomial.mem_nthRoots (residueDegree_pos _)] at hz
    obtain ⟨w, hw, _, mem, rfl⟩ := hz
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (residueDegree_pos w).ne').1 (by simpa using (above w hw).2.2 _ mem)

theorem restrict (change : RamanujanSelberg.BaseChangeExists ℚ F) (h : IsAutomorphic bad Y) : IsAutomorphic bad (restriction F Y) := by
  obtain ⟨ι, _, ⟨i₀⟩, f, h⟩ := h
  choose π rank unitary sat _ using fun i => change (f i)
  simp only [inertiaDeg_rat] at sat
  refine of_sums unitary i₀ ((f i₀).pos.trans_eq (rank i₀).symm) fun v good => ?_
  obtain ⟨hf, eq, unit⟩ := h (v.under (𝓞 ℚ)) ((under_eq_iff (w := v)).1 rfl ▸ good)
  exact ⟨_, fun i => sat i v _ (hf i), by rw [restriction, eq, map_of_sum], Multiset.forall_mem_map_iff.2 fun z hz => by simp [unit z hz]⟩

end IsAutomorphic

end FontaineMazurTheory.Automorphy.EllipticTwists
