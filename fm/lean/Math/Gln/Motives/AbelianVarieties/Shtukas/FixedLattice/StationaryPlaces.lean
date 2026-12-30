import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.FrobeniusWeightBound
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.Distance

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Filter Module TensorProduct Fibre Shtuka MeasureTheory Topology

variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {I : Index} {R : Type} [CommRing R] [Adic R] {W : HeightedPlaceSystem}
  {s s' Δ : I → ℝ} {p n t : I → ℕ} {a b T ν : ℝ} {v : I → AlgebraicPrime} {σ : I → GalQ} {ω : I → W.Place}

theorem exists_prime {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, W.Flag (X i)}
    {P : I → Finset ℕ} (ne : ∀ᶠ i in I.𝒰, (P i).Nonempty) (hs : ∀ i, 0 < s i) (st : (W.generic I).State Y)
    (l : W.Light Y fun i => s i * (P i).card) (f : ∀ i, X i →+ X' i) : ∃ q : I → ℕ, (∀ᶠ i in I.𝒰, q i ∈ P i) ∧
    ∀ᶠ ω in I.nearly fun i => W.above (q i), (W.fibre I ω s).rk Y f = (W.generic I).rk Y f := by
  let μ i := ((P i).card : ENNReal)⁻¹ • ∑ q ∈ P i, W.above q
  have inv {i} (h : (P i).Nonempty) : ((P i).card : ENNReal) * ((P i).card : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simpa using h.ne_empty) (by simp)
  have load : W.Load μ s fun i => s i * (P i).card := ne.mono fun i h => ⟨mul_pos (hs i) (by simpa), by
    rw [ENNReal.ofReal_mul (hs i).le, ENNReal.ofReal_natCast, smul_smul, mul_assoc, inv h, mul_one]
    refine Measure.le_iff.2 fun A m => ?_
    simp only [Measure.smul_apply, Measure.finsetSum_apply, Preworld.above, Measure.restrict_apply m, smul_eq_mul]
    gcongr
    rw [← measure_biUnion_finset (f := fun q => A ∩ {ω | W.char ω = q})
      (fun p _ q _ ne => Set.disjoint_left.2 fun _ a b => ne (a.2.symm.trans b.2))
      fun q _ => m.inter (W.law.measurable.fst (measurableSet_singleton q))]
    exact measure_mono (by simp)⟩
  obtain ⟨A, small, h⟩ := load.rk st l f
  obtain ⟨q, hq⟩ := I.skolem (α := fun _ => ℕ) (P := fun i q => q ∈ P i ∧ W.above q (A i) ≤ μ i (A i))
    (ne.mono fun i h => ENNReal.exists_le_of_sum_le h (by simp [μ, ← mul_assoc, inv h]))
  exact ⟨q, hq.mono fun _ => And.left, A, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (.of_forall fun _ => bot_le) (hq.mono fun _ => And.right), h⟩

theorem many_of_not_rare {x : I → ℝ} {B : I → Set ℕ} (hx : I.Moderate x) (h : ¬ I.Rare x B) : ∃ P : I → Finset ℕ,
    (∀ᶠ i in I.𝒰, (P i).Nonempty) ∧ I.Negligible (fun i => x i / (P i).card) ∧
      ∀ i, ∀ q ∈ P i, q ∈ B i ∧ x i ≤ q ∧ q ≤ 2 * x i := by
  classical
  let P i := (Galois.window ∅ (x i)).filter (· ∈ B i)
  obtain ⟨ε, pos, e⟩ : ∃ ε > 0, ∀ᶠ i in I.𝒰, ε ≤ ∑ q ∈ P i, Real.log q / q := by
    contrapose! h
    refine tendsto_order.2 ⟨fun c lt => .of_forall fun i => lt.trans_le (by positivity), fun c lt => ?_⟩
    simpa using h c lt
  have ne : ∀ᶠ i in I.𝒰, (P i).Nonempty := e.mono fun i e => Finset.nonempty_of_sum_ne_zero (pos.trans_le e).ne'
  obtain ⟨c, -, hc⟩ := hx.exists_log_le
  refine ⟨P, ne, (((Index.SizeLE.const 1).add (I.hasSize_U.sizeLE.const_mul c)).const_mul ε⁻¹).of_le ?_,
    fun i q m => ⟨(Finset.mem_filter.1 m).2, (window_bounds (Finset.mem_filter.1 m).1).2⟩⟩
  filter_upwards [e, ne, hc] with i e ne hc
  have c0 : (0 : ℝ) < (P i).card := by simpa
  obtain ⟨q, m⟩ := ne
  have x0 := one_pos.trans_le (window_bounds (Finset.mem_filter.1 m).1).1
  have := e.trans (Finset.sum_le_card_nsmul _ _ _ fun q m => (weight_bounds (Finset.mem_filter.1 m).1).2)
  rw [nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ x0] at this
  rw [abs_of_pos (by positivity), inv_mul_eq_div, div_le_div_iff₀ c0 pos]
  nlinarith

variable [W.HasShtukas]

section One
variable {O : Type} [Ring O] [Algebra R O] {V : I → GalRep R O} {tr : O →ₗ[R] R}

abbrev boxMorphismClassSubgroupNoise (φ : W.Fibre I) (V : I → GalRep R O) (n t : I → ℕ) (s : I → ℝ) := φ.N fun i => Z W V s i (n i) (t i)

variable (h : Small V tr)
include h

theorem state_Z (φ : W.Fibre I) (hs : ∀ i, 0 < s i) (hn : I.Modulus n) (le : t ≤ n) :
    φ.State fun i => Z W V s i (n i) (t i) :=
  have := h.finite
  (W.generic_finer φ).state (((HeightedPlaceSystem.HasShtukas.zFacts h).low hs).toIsLattice.state hn le)

theorem hom_mem_boxMorphismClassSubgroupNoise {φ : W.Fibre I} {f} (b : φ.Bdd (Z W V s) (Z W V s') f 0) (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i)
    (hn : I.Modulus n) (le : t ≤ n) : ∀ y ∈ boxMorphismClassSubgroupNoise φ V n t s, φ.hom (fun i => Res.map (n i) (f i)) y ∈ boxMorphismClassSubgroupNoise φ V n t s' :=
  have := h.finite
  ((state_Z h φ hs hn le).mor_iff (state_Z h φ hs' hn le)).1 <| b n t t hn le le <| by
    have : (Adic.L R : ℝ) ≠ 0 := by exact_mod_cast (Adic.one_lt (R := R)).ne_bot
    simpa [this] using Index.SizeLE.const (I := I) 1

theorem bdd_scale (hω : GoodPlace W V ω) (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (e : I.HasSize (s' / s) 0) :
    (W.fibre I ω Δ).Bdd (Z W V s') (Z W V s) (fun _ => .id) 0 ∧ (W.fibre I ω Δ).Bdd (Z W V s) (Z W V s') (fun _ => .id) 0 :=
  have := h.finite
  have z := HeightedPlaceSystem.HasShtukas.zFacts (W := W) h
  have k := (z.scale hs e).fibre (W.fibre I ω Δ)
  ⟨k.bdd (z.lattice Δ hs' hω), k.symm.bdd (z.lattice Δ hs hω)⟩

omit h in
theorem hom_res_self {φ : W.Fibre I} {f : ∀ i, Res R O (n i) →+ Res R O (n i)}
    (e : ∀ᶠ i in I.𝒰, ∀ z : O, f i (Submodule.Quotient.mk z) = Submodule.Quotient.mk z) (y) : φ.hom f y = y := by
  rw [hom_congr (f := f) (f' := fun _ => .id _) (e.mono fun i e => AddMonoidHom.ext ((Submodule.mkQ_surjective _).forall.2 e)), hom_id]

theorem noise_fibre_invariant_of_hasSize_div_zero (hω : GoodPlace W V ω) (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (e : I.HasSize (s' / s) 0)
    (hn : I.Modulus n) (le : t ≤ n) : boxMorphismClassSubgroupNoise (W.fibre I ω Δ) V n t s' = boxMorphismClassSubgroupNoise (W.fibre I ω Δ) V n t s := by
  have b := bdd_scale (Δ := Δ) h hω hs hs' e
  have k := hom_res_self (φ := W.fibre I ω Δ) (f := fun i => Res.map (n i) (.id : O →ₗ[R] O)) (.of_forall fun _ _ => rfl)
  exact le_antisymm (fun y m => k y ▸ hom_mem_boxMorphismClassSubgroupNoise h b.1 hs' hs hn le y m) fun y m => k y ▸ hom_mem_boxMorphismClassSubgroupNoise h b.2 hs hs' hn le y m

theorem boxMorphismClassSubgroupNoise_eq_comap (hω : GoodPlace W V ω) (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (hΔ : I.Negligible (Δ / s))
    (ha : I.HasSize (fun i => W.char (ω i)) a) (e : I.HasSize (s' / s) a) (hn : I.Modulus n) (le : t ≤ n) :
    boxMorphismClassSubgroupNoise (W.fibre I ω Δ) V n t s' = (boxMorphismClassSubgroupNoise (W.fibre I ω Δ) V n t s).comap
      ((W.fibre I ω Δ).hom fun i => Res.map (n i) ((V i).conj (W.frob (ω i)))) := by
  have := h.finite
  let j i := if W.char (ω i) = 0 then 0 else 1
  have hj : ∀ᶠ i in I.𝒰, j i = 1 := hω.prime.mono fun i p => by simp [j, p.ne_zero]
  have pos (i) : 0 < (W.char (ω i) : ℝ) ^ j i * s i := by
    have := hs i
    dsimp only [j]; split_ifs <;> positivity
  obtain ⟨b, b'⟩ := (HeightedPlaceSystem.HasShtukas.zFacts (W := W) h).frob j hs hω hΔ
  replace b := b.of_eq (f' := fun i => (V i).conj (W.frob (ω i))) (hj.mono fun i e => by rw [e, pow_one])
  rw [noise_fibre_invariant_of_hasSize_div_zero h hω pos hs' (sub_self a ▸ (e.div ha).congr (hj.mono fun i e => by simp [e, div_div, mul_comm])) hn le]
  refine le_antisymm (hom_mem_boxMorphismClassSubgroupNoise h b pos hs hn le) fun y m => ?_
  have := hom_mem_boxMorphismClassSubgroupNoise h b' hs pos hn le _ m
  rwa [hom_hom, hom_res_self ((hj.and hω.degOne).mono fun i e z => ?_)] at this
  rw [e.1, pow_one]
  exact congrArg Submodule.Quotient.mk ((V i).conj_inv_conj e.2 z)

theorem still_of_negligible (hω : GoodPlace W V ω) (hp : I.Negligible fun i => W.char (ω i)) : Still W V ω :=
  .of_forall fun _ => .of_forall fun _ n t hn tn _ s one le y _ =>
    have hs (i) := one_pos.trans_le (one i)
    SetLike.ext_iff.1 (noise_fibre_invariant_of_hasSize_div_zero (s := 1) h hω (fun _ => one_pos) hs (by
      rw [div_one]
      exact Index.Negligible.hasSize (hp.of_le (le.mono fun i e => by rwa [abs_of_pos (hs i)])) (.of_forall one))
      hn.modulus tn) y

end One

variable {O₁ O₂ : Type} [Ring O₁] [Algebra R O₁] [Ring O₂] [Algebra R O₂] {V : I → GalRep R (O₁ ⊗[R] O₂)}
  {V₁ : I → GalRep R O₁} {V₂ : I → GalRep R O₂} {C t₁ t₂ : ℕ}

theorem frob_acts {O M : Type} [Ring O] [Algebra R O] [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M]
    {V : I → GalRep R O} {tr d} {Y : I → W.Boxes R M} (h : HasWeight V tr d 1) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s)
    (hp : Good V p) (ha : I.HasSize (fun i => p i) a) (pos : 0 < a) : HoldsAtPlacesOverPrimeSequence W V p fun ω => ∀ z : I → O,
      (z = fun i => (V i).ρ (W.frob (ω i))) ∨ (∀ᶠ i in I.𝒰, (V i).ρ (W.frob (ω i)) * z i = p i) →
      (W.fibre I ω s).Bdd (tensor W V s Y) (tensor W V s Y) (fun i => (LinearMap.mulLeft R (z i)).rTensor M) (a / 2) ∧
      (W.fibre I ω s).Bdd (tensor W V s Y) (tensor W V s Y) (fun i => (LinearMap.mulRight R (z i)).rTensor M) (a / 2) := by
  have := h.small.finite
  filter_upwards [frob_bdd h hs hY hp ha.sizeLE (standard_self hs),
    (HeightedPlaceSystem.HasShtukas.facts h.small hs hY).tfae hp (standard_self hs), nearly_char_eq W p] with ω b t ch deg z e
  replace b := b deg
  rw [show ((1 : ℕ) : ℝ) / 2 * a = a / 2 by push_cast; ring] at b
  suffices k : _ from ⟨(t z _ _ (.head _) _ (.tail _ (.head _))).1 k, (t z _ _ (.head _) _ (.tail _ (.tail _ (.head _)))).1 k⟩
  rcases e with rfl | e
  · exact b.1
  obtain ⟨C, hC⟩ := h.frob
  refine b.2.of_eq ?_
  filter_upwards [hC, ch, deg, hp.prime, hp.notMem, (ha.tendsto_atTop pos).eventually_ge_atTop C, e] with i k e g a b c m
  rw [← e] at a b c m
  have := k (W.pri (ω i))
  rw [place_p, (V i).place_mem a b, (V i).place_eq a b g, pow_one] at this
  rw [((V i).isUnit g).mul_left_cancel ((this a c b g).1.trans m.symm)]

variable [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]

theorem IsProduct.acts (h : IsProduct V V₁ V₂) (hs : ∀ i, 0 < s i) (le : Δ ≤ s) (p₁ : Good V₁ p) (p₂ : Good V₂ p)
    (ha : I.HasSize (fun i => p i) a) (pos : 0 < a) : HoldsAtPlacesOverPrimeSequence W V p fun ω => ∀ (z : I → O₁) (w : I → O₂),
      (z = fun i => (V₁ i).ρ (W.frob (ω i))) ∨ (∀ᶠ i in I.𝒰, (V₁ i).ρ (W.frob (ω i)) * z i = p i) →
      (w = fun i => (V₂ i).ρ (W.frob (ω i))) ∨ (∀ᶠ i in I.𝒰, (V₂ i).ρ (W.frob (ω i)) * w i = p i) →
      Acts (R := R) (O₁ := O₁) (O₂ := O₂) (W.fibre I ω Δ) (Z W V s) z w (a / 2) := by
  obtain ⟨tr, tr₁, tr₂, d₁, d₂, sm, w₁, w₂, e⟩ := h.weights
  have := w₁.small.free; have := w₁.small.finite; have := w₂.small.free; have := w₂.small.finite
  have β := lowLattice_β W R s
  have f₂ := HeightedPlaceSystem.HasShtukas.facts w₂.small hs β
  have f₁ := HeightedPlaceSystem.HasShtukas.facts w₁.small hs f₂.low
  have st := standard_self hs
  obtain ⟨u, u'⟩ := HeightedPlaceSystem.HasShtukas.changes.product w₁.small w₂.small sm e hs β h.tmul
  filter_upwards [frob_acts w₁ hs f₂.low p₁ ha pos, frob_acts w₂ hs β p₂ ha pos, f₁.loc f₂.low p₁ st,
    nearly_isLattice f₁.low hs st p, nearly_isLattice (HeightedPlaceSystem.HasShtukas.facts sm hs β).low hs st p]
    with ω a₁ a₂ loc l' l deg z w hz hw
  replace a₁ := a₁ ((h.tmul.and deg).mono fun i e => (e.1 _ e.2).1) z hz
  replace a₂ := a₂ ((h.tmul.and deg).mono fun i e => (e.1 _ e.2).2.1) w hw
  have key {f g} (b : (W.fibre I ω s).Bdd (tensor W V₁ s (tensor W V₂ s fun _ => W.β R))
      (tensor W V₁ s (tensor W V₂ s fun _ => W.β R)) f (a / 2))
      (e : ∀ i x y, (TensorProduct.rid R _) ((TensorProduct.assoc R _ _ _).symm (f i (x ⊗ₜ (y ⊗ₜ 1)))) =
        (g i : End R (O₁ ⊗[R] O₂)) (x ⊗ₜ y)) : (W.fibre I ω Δ).Bdd (Z W V s) (Z W V s) g (a / 2) := by
    refine (W.fibre_finer ω (Δ := s) 1 zero_le_one (.of_forall fun i => by simpa using le i)).bdd (bdd_Z_left.2 (bdd_Z_right.2 ?_))
    refine ((((W.generic_finer _).bdd u').comp (b.comp ((W.generic_finer _).bdd u) l l' l') l l' l).of_eq
      (.of_forall fun i => ?_)).mono (by simp)
    ext x y
    simp [← e, -TensorProduct.rid_symm_apply]
  exact ⟨key a₁.1 (by simp), key a₁.2 (by simp), key (loc _ _ a₂.1) (by simp), key (loc _ _ a₂.2) (by simp)⟩

theorem IsProduct.period (h : IsProduct V V₁ V₂) (hs : ∀ i, 0 < s i) (hΔ : ∀ i, |Δ i| ≤ s i)
    (o : ∀ᶠ i in I.𝒰, OrdinaryAt (V₁ i) C (v i) t₁ ∧ OrdinaryAt (V₂ i) C (v i) t₂) (ha : I.HasSize (fun i => (v i).p) a)
    (pos : 0 < a) : ∀ᶠ ω in I.nearly fun i => W.above (v i).p, ∀ σ, Anchored W V v σ ω → ∀ {s' : I → ℝ} {n t ν T}, (∀ i, 0 < s' i) →
      I.HasSize (s' / s) a → I.PowSize R n ν → I.PowSize R t T → t ≤ n → 2 * a ≤ T → T + 2 * a ≤ ν →
      dim (boxMorphismClassSubgroupNoise (W.fibre I ω Δ) V n t s ⊓ boxMorphismClassSubgroupNoise (W.fibre I ω Δ) V n t s') =
        finrank R (O₁ ⊗[R] O₂) * T - speed R O₁ O₂ t₁ t₂ * a := by
  obtain ⟨tr, _, _, _, _, sm, w₁, w₂, -⟩ := h.weights
  have := w₁.small.free; have := w₁.small.finite; have := w₂.small.free; have := w₂.small.finite
  have pr : ∀ᶠ i in I.𝒰, (v i).p.Prime := o.mono fun i e => e.1.ordinary.choose_spec.prime
  filter_upwards [h.acts (W := W) hs (fun i => (le_abs_self _).trans (hΔ i)) ⟨pr, o.mono fun _ e => e.1.notMem, ha.moderate⟩
    ⟨pr, o.mono fun _ e => e.2.notMem, ha.moderate⟩ ha pos] with ω acts σ an s' n t ν T hs' e hn ht le hT hν
  have hω := anchored_good an
  rw [boxMorphismClassSubgroupNoise_eq_comap sm hω hs hs' ((Index.SizeLE.const 1).of_le (.of_forall fun i => by
    rw [Pi.div_apply, abs_div, abs_of_pos (hs i), div_le_one (hs i)]; exact hΔ i))
    (ha.congr ((anchored_frob an).mono fun _ e => by rw [e.1])) e hn.modulus le]
  obtain ⟨z, k⟩ := I.skolem (α := fun _ => O₁ × O₂) (P := fun i z =>
    Ordinary R C (v i).p ((V₁ i).ρ (W.frob (ω i))) z.1 t₁ ∧ Ordinary R C (v i).p ((V₂ i).ρ (W.frob (ω i))) z.2 t₂) (by
    filter_upwards [o, pr, h.tmul, an.mem, an.frob, an.pri] with i ⟨⟨a, _, b⟩, a', _, b'⟩ p t m f e
    rw [((V₁ i).anchored_frob p a (t _ m).1 (t _ f).1 e).2.2, ((V₂ i).anchored_frob p a' (t _ m).2.1 (t _ f).2.1 e).2.2]
    exact ⟨(_, _), b.map ((V₁ i).conjEquiv (t _ m).1), b'.map ((V₂ i).conjEquiv (t _ m).2.1)⟩)
  refine distance (R := R) (O₁ := O₁) (O₂ := O₂) (Y := Z W V s) ((HeightedPlaceSystem.HasShtukas.zFacts sm).lattice Δ hs hω) ha pos (C := C) ?_ (acts hω.degOne _ _ (.inl rfl) (.inl rfl))
    (acts hω.degOne (fun i => (z i).1) (fun i => (z i).2) (.inr (k.mono fun _ e => e.1.mul))
      (.inr (k.mono fun _ e => e.2.mul))) hn ht le hT hν
  filter_upwards [k, h.tmul, hω.degOne] with i k t m
  refine ⟨k.1, k.2, TensorProduct.ext' fun x y => ?_⟩
  have e₁ : (z i).1 = ((v i).p : ℤ) • (V₁ i).ρ (W.frob (ω i))⁻¹ := by
    rw [zsmul_eq_mul', Int.cast_natCast, ← k.1.mul, ← mul_assoc, (V₁ i).inv_mul (t _ m).1, one_mul]
  have e₂ : (z i).2 = ((v i).p : ℤ) • (V₂ i).ρ (W.frob (ω i))⁻¹ := by
    rw [zsmul_eq_mul', Int.cast_natCast, ← k.2.mul, ← mul_assoc, (V₂ i).inv_mul (t _ m).2.1, one_mul]
  simp only [LinearMap.smul_apply, GalRep.conj_apply, (t _ m).2.2, (t _ (inv_mem m)).2.2, sides_tmul, e₁, e₂, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, tmul_smul, smul_tmul', smul_smul, sq, mul_assoc]

theorem IsProduct.limit (h : IsProduct V V₁ V₂) (lim : Limit V V₁ V₂ t₁ t₂) (r₁ : 2 * t₁ ≤ finrank R O₁)
    (r₂ : 2 * t₂ ≤ finrank R O₂) (hω : GoodPlace W V ω) (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (e : I.HasSize (s' / s) b)
    (b0 : 0 ≤ b) (hn : I.PowSize R n ν) (ht : I.PowSize R t T) (le : t ≤ n) (hT : 2 * b ≤ T) (hν : T + 2 * b ≤ ν) :
    finrank R (O₁ ⊗[R] O₂) * T - speed R O₁ O₂ t₁ t₂ * b ≤
      dim (boxMorphismClassSubgroupNoise (W.fibre I ω 0) V n t s ⊓ boxMorphismClassSubgroupNoise (W.fibre I ω 0) V n t s') := by
  obtain ⟨tr, _, _, _, _, sm, -⟩ := h.weights
  have := sm.free; have := sm.finite
  have zf := HeightedPlaceSystem.HasShtukas.zFacts (W := W) sm
  have dm {ω} {s : I → ℝ} (Δ) (hs : ∀ i, 0 < s i) (hω : GoodPlace W V ω) := (zf.lattice Δ hs hω).dim_N hn.modulus le ht
  rcases b0.eq_or_lt with rfl | pos
  · rw [noise_fibre_invariant_of_hasSize_div_zero sm hω hs hs' e hn.modulus le, inf_idem, dm 0 hs hω]; simp
  have st (φ : W.Fibre I) {s : I → ℝ} (hs : ∀ i, 0 < s i) := state_Z sm φ hs hn.modulus le
  have mod {ω} (Δ) (hω : GoodPlace W V ω) := HasDim.modular (st (W.fibre I ω Δ) hs).def_N (st _ hs').def_N
  obtain ⟨x, C, hx, nr⟩ := lim b pos
  obtain ⟨P, ne, many, hP⟩ := many_of_not_rare hx.moderate nr
  have H : ∀ᶠ i in I.𝒰, 0 < s i * (P i).card := ne.mono fun i h => mul_pos (hs i) (by simpa)
  let f (i) := (AddMonoidHom.id (Res R (O₁ ⊗[R] O₂) (n i))).coprod (.id _)
  obtain ⟨q, hq, gen⟩ := exists_prime ne hs ((st _ hs).oplus (st _ hs')) (HeightedPlaceSystem.Low.oplus
    (((zf.low hs).low n t hn.modulus le).mono H ((Index.SizeLE.const 1).of_le (.of_forall fun i => by
      simpa [div_mul_cancel_left₀ (hs i).ne'] using Nat.cast_inv_le_one (α := ℝ) (P i).card)))
    (((zf.low hs').low n t hn.modulus le).mono H (((sub_self b ▸ e.div hx).sizeLE.mul_negligible many).congr
      (hx.pos.mono fun i p => by simp only [Pi.div_apply]; field_simp)))).light f
  obtain ⟨v, k⟩ := @I.skolem (fun _ => AlgebraicPrime) (fun _ => ⟨.base 0⟩) _ (hq.mono fun i m => (hP i _ m).1)
  obtain ⟨u₁, k₁⟩ := I.skolem (α := fun _ => ℕ) (k.mono fun _ e => e.2.2.2.1)
  obtain ⟨u₂, k₂⟩ := I.skolem (α := fun _ => ℕ) (k.mono fun _ e => e.2.2.2.2)
  obtain ⟨c₁, e₁⟩ := exists_const (k₁.mono fun _ => And.left)
  obtain ⟨c₂, e₂⟩ := exists_const (k₂.mono fun _ => And.left)
  replace k₁ := (k₁.and e₁).mono fun _ e => e.2 ▸ e.1
  replace k₂ := (k₂.and e₂).mono fun _ e => e.2 ▸ e.1
  have hv : I.HasSize (fun i => (v i).p) b := (hx.squeeze (m := fun i => q i) (hq.mono fun i m => (hP i _ m).2.1)
    ((hx.sizeLE.const_mul 2).of_le (hq.mono fun i m => by simpa using (hP i _ m).2.2))).congr (k.mono fun _ e => by rw [e.1])
  obtain ⟨ω', ⟨σ, an⟩, gen, per⟩ := ((frequently_anchored W sm ⟨k₁.mono fun _ e => e.2.ordinary.choose_spec.prime,
    k.mono fun _ e => e.1 ▸ e.2.1, hv.moderate⟩ (k.mono fun _ e => e.2.2.1)).and_eventually
    ((show ∀ᶠ ω in I.nearly fun i => W.above (v i).p, _ from
      gen.imp fun A e => ⟨e.1.congr' (k.mono fun _ e => by simp only [e.1]), e.2⟩).and
    (h.period (Δ := s) hs (fun i => (abs_of_pos (hs i)).le) ((k₁.and k₂).mono fun _ e => ⟨e.1.2, e.2.2⟩) hv pos))).exists
  replace per := per σ an hs' e hn ht le hT hν
  have m := mod 0 hω
  have m' := mod s (anchored_good an)
  rw [(st _ hs).dim_sup (st _ hs'), dm _ hs hω, dm _ hs' hω] at m
  rw [(st _ hs).dim_sup (st _ hs'), dm _ hs (anchored_good an), dm _ hs' (anchored_good an)] at m'
  have fin := (W.generic_finer (W.fibre I ω 0)).rk_le ((st _ hs).oplus (st _ hs')) f
  have sp : speed R O₁ O₂ c₁ c₂ ≤ speed R O₁ O₂ t₁ t₂ := by
    obtain ⟨-, ⟨a, -⟩, b, -⟩ := (k₁.and k₂).exists
    rify at a b r₁ r₂
    unfold speed; nlinarith
  have := mul_le_mul_of_nonneg_right sp b0
  linarith

theorem IsProduct.still (h : IsProduct V V₁ V₂) (lim : Limit V V₁ V₂ t₁ t₂)
    (o : ∀ᶠ i in I.𝒰, OrdinaryAt (V₁ i) C (v i) t₁ ∧ OrdinaryAt (V₂ i) C (v i) t₂) :
    ∀ᶠ ω in I.nearly fun i => W.above (v i).p, ∀ σ, Anchored W V v σ ω → Still W V ω := by
  obtain ⟨tr, _, _, _, _, sm, -⟩ := h.weights
  have := sm.free; have := sm.finite
  by_cases g : Good V fun i => (v i).p
  swap; · exact .of_forall fun _ _ an => (g an.toGood).elim
  obtain ⟨a, a0, ha⟩ := g.moderate.exists_hasSize (g.prime.mono fun _ p => by exact_mod_cast p.one_le)
  have ha' {σ ω} (an : Anchored W V v σ ω) : I.HasSize (fun i => W.char (ω i)) a :=
    ha.congr ((anchored_frob an).mono fun _ e => by rw [e.1])
  rcases a0.eq_or_lt with rfl | pos
  · exact .of_forall fun _ _ an => still_of_negligible sm (anchored_good an) (ha' an).sizeLE
  let E (x : ℝ) (i : I) := Real.exp (x * I.U i)
  have E0 (x i) : 0 < E x i := Real.exp_pos _
  have hE (x) : I.HasSize (E x) x := .exp x
  filter_upwards [eventually_countable_forall.2 fun x : ℚ =>
    h.period (W := W) (Δ := 0) (E0 x) (fun i => by simpa using (E0 x i).le) o ha pos] with ω per σ an
  have hω := anchored_good an
  obtain ⟨-, ⟨-, -, o₁⟩, -, -, o₂⟩ := Exists.imp (fun _ e => And.intro (e.1.ordinary.imp fun _ e => And.intro trivial e.type_le)
    (e.2.ordinary.imp fun _ e => And.intro trivial e.type_le)) o.exists
  filter_upwards [eventually_ge_atTop (2 * a)] with T hT
  filter_upwards [eventually_ge_atTop (T + 2 * a)] with ν hν n t hn tn ht s one le y fix
  have hs (i) := one_pos.trans_le (one i)
  obtain ⟨b, b0, hb⟩ := ((ha' an).moderate.of_le (m := s) (le.mono fun i e => by rwa [abs_of_pos (hs i)])).exists_hasSize
    (.of_forall one)
  have ba := hb.le (ha' an) le
  let φ := W.fibre I ω 0
  let γ i := Res.map (n i) ((V i).conj (W.frob (ω i)))
  let K := (φ.hom fun i => γ i - .id _).ker
  have mK {z} : z ∈ K ↔ φ.hom γ z = z := by simp [K, hom_sub, sub_eq_zero]
  let N := boxMorphismClassSubgroupNoise φ V n t
  suffices k : N 1 ⊓ K ≤ N s ∧ N s ⊓ K ≤ N 1 by
    have m := mK.2 fix
    exact ⟨fun e => k.2 ⟨e, m⟩, fun e => k.1 ⟨e, m⟩⟩
  have D {s : I → ℝ} (hs : ∀ i, 0 < s i) : Def (N s) := (state_Z sm φ hs hn.modulus tn).def_N
  have dm {s : I → ℝ} (hs : ∀ i, 0 < s i) : dim (N s) = _ := ((HeightedPlaceSystem.HasShtukas.zFacts sm).lattice 0 hs hω).dim_N hn.modulus tn ht
  have L {s s' : I → ℝ} {x x' : ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (u : I.HasSize s x) (u' : I.HasSize s' x') (l : x ≤ x')
      (l' : x' ≤ x + a) : _ ≤ dim (N s ⊓ N s') :=
    h.limit lim o₁ o₂ hω hs hs' (u'.div u) (by linarith) hn ht tn (by linarith) (by linarith)
  have sh {s : I → ℝ} {x : ℝ} (hs : ∀ i, 0 < s i) (u : I.HasSize s x) : N (E (x + a)) = (N s).comap (φ.hom γ) :=
    boxMorphismClassSubgroupNoise_eq_comap sm hω hs (E0 _) (by simpa [Pi.div_def] using Index.SizeLE.zero (I := I) 0) (ha' an)
      (by simpa using! (hE (x + a)).div u) hn.modulus tn
  have key (x : ℚ) {s : I → ℝ} {b : ℝ} (hs : ∀ i, 0 < s i) (u : I.HasSize s b) (l : x ≤ b) (l' : b ≤ x + a) : N (E x) ⊓ K ≤ N s := by
    have p : dim (N (E x) ⊓ N (E (x + a))) = _ :=
      per x σ an (E0 (x + a)) (by simpa using! (hE (x + a)).div (hE x)) hn ht tn hT hν
    have A := (D (E0 x)).inf (D hs)
    have B := (D hs).inf (D (E0 (x + a)))
    have e := (A.inf B).eq_of_dim_le ((D (E0 x)).inf (D (E0 (x + a)))) (fun _ k => ⟨k.1.1, k.2.2⟩) (by
      linarith [HasDim.modular A B, (A.sup B).dim_mono (D hs) (sup_le inf_le_right inf_le_left), dm hs,
        L (E0 x) hs (hE x) u l l', L hs (E0 (x + a)) u (hE _) l' (by linarith)])
    exact fun z k => (e.ge ⟨k.1, (sh (E0 x) (hE x)).ge (show φ.hom γ z ∈ _ from (mK.1 k.2).symm ▸ k.1)⟩).1.2
  refine ⟨by simpa [E] using! key 0 hs hb (by simpa) (by simpa), ?_⟩
  have A : Def (N s ⊓ K) := (D hs).inf_ker _
  have D1 := D (s := 1) fun _ => one_pos
  rw [A.le_iff D1, A.excess_eq D1]
  have bd (x : ℚ) (l : 0 ≤ (x : ℝ)) (l' : x ≤ b) : dim (N s ⊓ K) - dim (N s ⊓ K ⊓ N 1) ≤ speed R O₁ O₂ t₁ t₂ * (b - x) := by
    have B := (D (E0 x)).inf (D hs)
    have := (A.inf B).dim_mono (A.inf D1) fun z k => ⟨k.1, mK.1 k.1.2 ▸
      (sh (s := 1) (fun _ => one_pos) .one).le (key x (E0 (0 + a)) (hE _) (by linarith) (by linarith) ⟨k.2.1, k.1.2⟩)⟩
    linarith [HasDim.modular A B, (A.sup B).dim_mono (D hs) (sup_le inf_le_left inf_le_right), dm hs,
      L (E0 x) hs (hE x) hb l' (by linarith)]
  rcases b0.eq_or_lt with rfl | b0
  · simpa using bd 0
  by_contra! lt
  obtain ⟨c, cb, k⟩ := (nhdsLT_basis b).eventually_iff.1 (nhdsWithin_le_nhds ((lt_mem_nhds b0).and
    (ContinuousAt.eventually_lt (f := fun x => speed R O₁ O₂ t₁ t₂ * (b - x)) (by fun_prop) continuousAt_const
      (by simpa only [sub_self, mul_zero] using lt))))
  obtain ⟨x, hx⟩ := exists_rat_btwn cb
  exact (k hx).2.not_ge (bd x (k hx).1.le hx.2.le)

end ShtukaTheory.Speed
