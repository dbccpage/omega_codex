import Gln.Reciprocity.FontaineMazur.Local.Lattice.Shape.RationalRepresentation

noncomputable section

open Real NumberField Filter Topology FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (AdicBase IsArithmetic IsIrreducibleTrace IsGoodFrobenius inertiaOutside)

namespace FontaineMazurTheory.Local.Infinity

theorem normalCore_map_subtype {Γ : Type} [Group Γ] {H : Subgroup Γ} (N : Subgroup H) [n : N.Normal] :
    (N.map H.subtype).normalCore = ⨅ q : Γ ⧸ H, (N.map H.subtype).comap (MulAut.conj q.out⁻¹).toMonoidHom := by
  refine le_antisymm (le_iInf fun q g m => m _) fun g m b => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H b⁻¹
  obtain ⟨x, mem, (eq : x.1 = _ * g * _)⟩ := Subgroup.mem_iInf.1 m (b⁻¹ : Γ)
  exact ⟨_, n.conj_mem x mem h, by simp [eq, e, mul_assoc]⟩

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} (T : Tower K Ω G) {ℓ : ℕ} [Fact ℓ.Prime] {B : AdicBase ℓ} {bad : Finset ℕ} {H : Subgroup Gal(Ω/ℚ)} {w r : ℕ}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

variable (B bad w τ) in
structure IsForm (R : H →* Matrix (Fin r) (Fin r) B.Adic) : Prop where
  isArithmetic : IsArithmetic bad H w τ
  pos : 0 < r
  trace_eq : ∀ g : H, B.toCl (R g).trace = τ g
  eventually_dvd : ∀ k : ℕ, ∀ᶠ g in 𝓝 1, ∀ i j, B.gen ^ k ∣ (R g - 1) i j
  unramified : ∀ g : H, g.1 ∈ inertiaOutside Ω bad → R g = 1
  span : ∃ e : ℕ, ∀ X : Matrix (Fin r) (Fin r) B.Adic, B.gen ^ e • X ∈ Submodule.span B.Adic (Set.range R)
  trace : ∀ {p φ}, IsGoodFrobenius bad p φ → ∀ i : ℕ, ∃ a : 𝓞 B.E, B.j a = τ (φ ^ i) ∧ ‖B.emb a‖ ≤ r * √p ^ (i * w)

theorem eventually_isForm (ar : IsArithmetic bad H w τ) (irr : IsIrreducibleTrace H τ) (rank : τ 1 = r) :
    ∀ᶠ B in largeBases ℓ, ∃ R : H →* Matrix (Fin r) (Fin r) B.Adic, IsForm B bad w τ R := by
  obtain ⟨n, pos, ρ, span, eq⟩ := irr.exists_rep
  obtain rfl : r = n := by simpa [rank] using eq 1
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen ar.isOpen).isCompact
  have each X (m : X ∈ Submodule.span (PadicAlgCl ℓ) (Set.range ρ)) : Continuous fun g => (X * ρ g).trace := by
    induction m using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      simp only [← map_mul, ← eq]; exact ar.continuous.comp (by fun_prop)
    | zero => simpa using continuous_const
    | add _ _ _ _ a b => simp only [add_mul, Matrix.trace_add]; exact a.add b
    | smul c _ _ a => simp only [smul_mul_assoc, Matrix.trace_smul]; exact a.const_smul c
  have hρ : Continuous ρ := continuous_matrix fun i j => by simpa [Matrix.trace_single_mul] using each (.single j i 1) (span ▸ trivial)
  obtain ⟨P, hP⟩ := exists_integralForm ρ hρ
  obtain ⟨E, fin, mem⟩ := ar.rational
  have field : ∀ᶠ B in largeBases ℓ, (E : Set _) ⊆ Set.range B.j := ⟨E, fin, fun _ => id⟩
  filter_upwards [hP, field, eventually_span (Character.Linear.span_range_comp span
    (MulSemiringAction.toAlgEquiv (PadicAlgCl ℓ) _ (ConjAct.toConjAct P)))] with B ⟨R, hR⟩ sub order
  have cont : Continuous fun g => (R g).map B.toCl := by simp only [hR]; fun_prop
  refine ⟨R, ar, pos, fun g => by rw [AddMonoidHom.map_trace, hR, Matrix.trace_units_conj, eq], fun k => ?_, fun g hg => ?_,
    order R hR, fun hφ i => ?_⟩
  · simp only [eventually_all, B.dvd_iff, Matrix.sub_apply, map_sub]
    exact fun i j => (((cont.matrix_elem i j).sub continuous_const).norm.tendsto 1).eventually_le_const
      (by simpa [-Matrix.map_one] using pow_pos B.norm_gen_pos k)
  · have : (Matrix.traceLinearMap (Fin r) (PadicAlgCl ℓ) (PadicAlgCl ℓ)).comp (.mulRight _ (ρ g)) = Matrix.traceLinearMap _ _ _ :=
      LinearMap.ext_on_range span fun a => by simpa using (eq (a * g)).symm.trans ((ar.unramified g hg a).trans (eq a))
    have one : ρ g = 1 := Matrix.ext_iff_trace_mul_left.2 fun X => by simpa using LinearMap.congr_fun this X
    exact Matrix.map_injective B.toCl_injective (by simp [hR, one])
  · obtain ⟨a, ha⟩ := Character.exists_integer_eq B.j (sub (mem hφ i)) (ar.isIntegral hφ i)
    exact ⟨a, ha.symm, B.norm_emb_le fun σ => by simpa [← ha, rank] using ar.norm_le σ hφ i⟩

namespace IsForm

variable {R : H →* Matrix (Fin r) (Fin r) B.Adic} (h : IsForm B bad w τ R) (n : ℕ)

variable (R) in
def reduce : H →* (Matrix (Fin r) (Fin r) (Res B.toBase n))ˣ := ((Ideal.Quotient.mk _).mapMatrix.toMonoidHom.comp R).toHomUnits

theorem reduce_eq_one {g} : reduce R n g = 1 ↔ ∀ j l, B.gen ^ n ∣ (R g - 1) j l := by
  rw [Units.ext_iff, Units.val_one, ← (Ideal.Quotient.mk (.span {B.gen ^ n})).mapMatrix.map_one, ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ => Ideal.Quotient.eq.trans Ideal.mem_span_singleton

def level : Level Ω where
  toSubgroup := ((reduce R n).ker.map H.subtype).normalCore
  isOpen' := by
    have := H.quotient_finite_of_isOpen h.isArithmetic.isOpen
    change IsOpen (((reduce R n).ker.map H.subtype).normalCore : Set Gal(Ω/ℚ))
    rw [normalCore_map_subtype, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun q => (h.isArithmetic.isOpen.isOpenMap_subtype_val _ <| (reduce R n).ker.isOpen_of_mem_nhds (g := 1)
      ((h.eventually_dvd n).mono fun _ => (reduce_eq_one n).2)).preimage (IsTopologicalGroup.continuous_conj _)

theorem ramified_level : Primes.ramified (h.level n).Fixed ⊆ bad :=
  (Lifting.ramified_subset_iff _).2 <| Subgroup.normal_le_normalCore.2 fun g hg =>
    ⟨⟨g, h.isArithmetic.inertia_le hg⟩, (reduce_eq_one n).2 (by simp [h.unramified ⟨g, _⟩ hg]), rfl⟩

theorem log_index_level : log (h.level n).toSubgroup.index ≤ H.index * (r ^ 2 * (n * B.unit) + log H.index) := by
  have := H.quotient_finite_of_isOpen h.isArithmetic.isOpen
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  have le : log (reduce R n).ker.index ≤ r ^ 2 * (n * B.unit) := by
    rw [Subgroup.index_ker, ← log_card_res]
    refine (Fine.Scale.log_natCast_mono (Nat.card_le_card_of_injective _
      (Units.val_injective.comp (reduce R n).range.subtype_injective))).trans_eq ?_
    rw [← Nat.card_congr Matrix.of, Nat.card_fun, Nat.card_fun]; simp; ring
  have pow : (h.level n).toSubgroup.index ≤ ((reduce R n).ker.index * H.index) ^ H.index := by
    refine (congrArg Subgroup.index (normalCore_map_subtype _)).trans_le ((Subgroup.index_iInf_le _).trans_eq ?_)
    rw [Finset.prod_congr rfl fun q _ => Subgroup.index_comap_of_surjective _ (MulEquiv.surjective _), Finset.prod_const,
      Subgroup.index_map_subtype, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  grw [Fine.Scale.log_natCast_mono pow, Nat.cast_pow, log_pow, Fine.Scale.log_natCast_mul_le, le]

theorem logRootDiscr_level : ∃ d ≥ (0 : ℝ), ∀ n : ℕ, logRootDiscr (h.level n).Fixed ≤ d * (n + 1) := by
  have := B.unit_pos
  refine ⟨∑ p ∈ bad, (log p + H.index * (r ^ 2 * B.unit + log H.index)), by positivity, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine (Primes.logRootDiscr_le_sum _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (h.ramified_level n) fun _ _ _ => by positivity).trans
    (Finset.sum_le_sum fun p _ => ?_))
  rw [Level.finrank_eq]
  linarith [h.log_index_level n, show 0 ≤ log p * n + H.index * (r ^ 2 * B.unit + n * log H.index) by positivity]

open Classical in
variable (R) in
def adic (g : Gal(Ω/ℚ)) : Matrix (Fin r) (Fin r) B.Adic := if m : g ∈ H then R ⟨g, m⟩ else 0

omit [IsGalois ℚ Ω] in
@[simp] theorem adic_coe (g : H) : adic R g = R g := dif_pos g.2

include h in
omit [IsGalois ℚ Ω] in
theorem trace_adic (g) : B.toCl (adic R g).trace = τ g := by
  by_cases m : g ∈ H <;> simp [adic, m, h.trace_eq, h.isArithmetic.isTrace.zero, -AddMonoidHom.map_trace]

@[simps] def rep : Lattice.Rep T B.toBase (Fin r) where
  sub := H
  adic := adic R
  adic_one := (adic_coe 1).trans R.map_one
  adic_mul {a b} ha hb := by rw [adic_coe ⟨a, ha⟩, adic_coe ⟨b, hb⟩, ← map_mul, ← adic_coe]; rfl
  span := by simpa only [adic_coe] using h.span
  level := h.level
  antitone _ _ le := Subgroup.normalCore_mono <| Subgroup.map_mono fun _ m =>
    (reduce_eq_one _).2 fun j l => (pow_dvd_pow _ le).trans ((reduce_eq_one _).1 m j l)
  of_mem m := by
    obtain ⟨g, one, rfl⟩ := Subgroup.normalCore_le _ m
    exact ⟨g.2, by simpa using (reduce_eq_one _).1 one⟩
  β := w / 2
  real _ := 1
  real_one := rfl
  real_mul _ _ := (one_mul _).symm
  norm_le _ _ _ := by rw [Matrix.one_apply]; split_ifs <;> simp
  lipschitz := ⟨0, by simp⟩

include h in
theorem exists_trace {v : T.Place} (hp : (T.prime v).Prime) (good : T.prime v ∉ bad) (κ : K) : ∃ a : 𝓞 B.E,
    (adic R (T.gal (κ⁻¹ * T.sheet v * κ))).trace = algebraMap _ _ a ∧ ‖B.emb a‖ ≤ r * exp (w / 2 * log (T.prime v)) :=
  (h.trace (IsGoodFrobenius.conj ⟨hp, good, T.isFrobenius v hp⟩ (T.gal κ)) 1).imp fun a k =>
    ⟨B.toCl_injective (by rw [h.trace_adic, B.toCl_algebraMap, k.1]; simp), by simpa [IsIntegralForm.exp_half_mul hp] using k.2⟩

theorem hasTraces (ι) : (h.rep T).HasTraces ι bad 0 False := ⟨r, fun v hp good κ _ => by simpa using h.exists_trace T hp good κ⟩

theorem nonempty_far [Registers G] [NeZero r] (ι) : Nonempty (Far (h.rep T) ι False) :=
  let ⟨_, pos, le⟩ := h.logRootDiscr_level
  Lattice.Rep.nonempty_far False.elim (h.hasTraces T ι) h.ramified_level pos le

variable {T} {σ : PadicAlgCl ℓ →+* ℂ} {U : K → Matrix (Fin r) (Fin r) ℂ} (hU : T.Realises σ H w τ U)

include hU in
theorem realised_one : U 1 = 1 :=
  have m : T.gal 1 ∈ H := by simp
  (Unitary.toUnits ⟨_, hU.unitary m⟩).isUnit.mul_eq_left.1 ((hU.map_mul m m).symm.trans (congrArg U (one_mul 1)))

@[simps!] def realRep : Lattice.Rep T B.toBase (Fin r) :=
  { h.rep T with
    real := U
    real_one := realised_one hU
    real_mul := hU.map_mul
    norm_le m := entry_norm_bound_of_unitary (hU.unitary m)
    lipschitz := hU.lipschitz.imp fun _ k a => realised_one hU ▸ k a 1 }

theorem hasTraces_real {ι} (emb : B.embedding ι = σ.comp B.j) : (h.realRep hU).HasTraces ι (T.bad ∪ bad) 0 True := by
  refine ⟨r, fun v hp good κ _ => ?_⟩
  rw [Finset.notMem_union] at good
  obtain ⟨a, eq, le⟩ := h.exists_trace T hp good.2 κ
  have tr := hU.trace_eq v hp good.1 κ 1
  rw [pow_one, one_mul, ← h.trace_adic, eq, B.toCl_algebraMap] at tr
  refine ⟨a, by simpa [realRep] using eq, by simpa using le, fun _ => ?_⟩
  change (exp (w / 2 * _) : ℝ) * (U _).trace * _ = _
  rw [IsIntegralForm.exp_half_mul hp, tr, Complex.ofReal_pow, mul_div_cancel₀ _ (by simp [hp.ne_zero]), B.emb_apply, emb]; simp

theorem nonempty_far_real [Registers G] [NeZero r] (conductor : T.LogConductor) {ι} (emb : B.embedding ι = σ.comp B.j) :
    Nonempty (Far (h.realRep hU) ι True) :=
  let ⟨_, pos, le⟩ := h.logRootDiscr_level
  Lattice.Rep.nonempty_far (fun _ => conductor) (h.hasTraces_real hU emb) (fun n => (h.ramified_level n).trans Finset.subset_union_right) pos le

end IsForm

end FontaineMazurTheory.Local.Infinity
