import Gln.GaussianModel.RankTwo.BaseField.RayClass.DegreeOnePrimes

noncomputable section
namespace RayClassTheory.Part
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MulAction MeasureTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)
open Maass.Legs (Factors Selects Restricts mem_primesAbove_of_eq)
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Z Z' : Flow}
  {div : Place F → L.Div} {N : Cover Θ Z} {N' : Cover Θ Z'} (P : Part div N) {Fr₀ : ℕ → Z}

omit [HasCopies L] in
theorem pnorm_eq_of_pos {𝔭} {p : Nat.Primes} (h : Z.pos (P.Fr 𝔭) = Real.log p) : pnorm 𝔭.1 = p :=
  Nat.cast_injective (Real.log_injOn_pos (prime_pos ⟨_, 𝔭.2⟩) (prime_pos p) ((P.pos_Fr 𝔭).symm.trans h))

omit [HasCopies L] in
theorem mem_of_conj : ∀ᶠ 𝔭 in cofinite, ∀ (w : P.S) (g : Z), IsConj (P.Fr 𝔭) w → g * P.Fr 𝔭 * g⁻¹ = w → g ∈ P.S :=
  P.mem_of_commute.mono fun 𝔭 h w g c e => by
    obtain ⟨s, rfl⟩ := isConj_iff.1 c
    refine (P.S.mul_mem_cancel_left s⁻¹.2).1 (h _ ?_)
    simp [Commute, SemiconjBy, mul_assoc, mul_inv_eq_iff_eq_mul.1 e]

section
variable (pos : ∀ p, Z.pos (Fr₀ p) = Real.log p) (conj : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr₀ x.1) u)
include pos conj

theorem isConj_iff_exists : ∀ᶠ p : Nat.Primes in cofinite, ∀ w : P.S, IsConj (Fr₀ p) w ↔ ∃ 𝔭 : DegOne F, pnorm 𝔭.1 = p ∧ IsConj (P.Fr 𝔭) w := by
  filter_upwards [exists_of_likely (conj.and P.exists_prime), P.factors.exists_selects (conj.and (P.period.and (period_unique N P.lie)))]
    with p ⟨v, ⟨u, per, c⟩, all⟩ some w
  refine ⟨fun k => (all u per (by rw [pos_of_isConj c, pos]) w (c.symm.trans k)).imp fun 𝔭 h =>
    ⟨P.pnorm_eq_of_pos ((pos_of_isConj (k.trans (P.S.subtype.map_isConj h.symm))).trans (pos p)), h⟩, fun ⟨𝔭, e, k⟩ => ?_⟩
  obtain ⟨v, -, s, ⟨u, per, c⟩, h, unique⟩ := some _ (mem_primesAbove_of_eq e) ∅ (by simp)
  obtain ⟨y, c', per'⟩ := h 𝔭 s
  obtain rfl := unique u per y per' (by rw [pos_of_isConj c, pos, ← e, ← P.pos_Fr]; exact pos_of_isConj (P.S.subtype.map_isConj c'.symm))
  exact c.trans (P.S.subtype.map_isConj (c'.symm.trans k))

theorem sum_induced : ∀ᶠ p : Nat.Primes in cofinite, ∀ {E : Type} [AddCommMonoid E] (f : Z → E), (∀ z ∉ P.S, f z = 0) →
    (∀ s ∈ P.S, ∀ z, f (s * z) = f (z * s)) → ∑ᶠ 𝔭 : Ones F p, f (P.Fr 𝔭) = ∑ᶠ c : Z ⧸ P.S, f (c.out⁻¹ * Fr₀ p * c.out) := by
  filter_upwards [P.isConj_iff_exists pos conj, eventually_degOne.2 (P.eq_of_isConj.and P.mem_of_conj)] with p iff h E _ f off cl
  have := finiteIndex P.isOpen
  have := Fintype.ofFinite (Z ⧸ P.S); have := Fintype.ofFinite (Ones F p)
  choose g e using fun 𝔭 : Ones F p => isConj_iff.1 ((iff _).2 ⟨𝔭, 𝔭.2, .refl _⟩).symm
  simp only [finsum_eq_sum_of_fintype]
  refine Fintype.sum_of_injective (fun 𝔭 => (g 𝔭 : Z ⧸ P.S)) (fun 𝔭 𝔮 k => Subtype.ext <| (h _ 𝔭.2).1 _ <| isConj_iff.2 ⟨⟨_, QuotientGroup.eq.1 k.symm⟩, Subtype.ext ?_⟩)
    _ _ (fun c n => off _ fun m => n ?_) fun 𝔭 => ?_
  · simpa [mul_assoc] using congr((g 𝔮)⁻¹ * $((e 𝔭).trans (e 𝔮).symm) * g 𝔮)
  · obtain ⟨𝔭, o, k⟩ := (iff ⟨_, m⟩).1 (isConj_iff.2 ⟨c.out⁻¹, by simp⟩)
    refine ⟨⟨𝔭, o⟩, (c.out_eq'.symm.trans (QuotientGroup.eq.2 ((h 𝔭 o).2 _ _ k ?_))).symm⟩
    simp [← e ⟨𝔭, o⟩, mul_assoc]
  obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul P.S (g 𝔭)
  simp [k, ← e 𝔭, mul_assoc, cl _ (inv_mem s.2)]

end

theorem exists_lift {f} (r : Restricts N' N f) (lie : Z'.Lie) : ∃ P' : Part div N', (∀ u, u ∈ P'.S ↔ f u ∈ P.S) ∧ ∀ 𝔭, f (P'.Fr 𝔭) = P.Fr 𝔭 := by
  obtain ⟨-, Fr₀, pos, conj, -⟩ := HasFrobenius.out N' lie
  have iff := P.isConj_iff_exists (Fr₀ := fun p => f (Fr₀ p)) (by simp [r.pos_eq, pos]) (conj.mono fun _ ⟨_, p, c⟩ => ⟨_, r.periods p, f.1.map_isConj c⟩)
  let S := P.S.comap (f : Z' →* Z)
  let φ : S →* P.S := MonoidHom.subgroupComap ..
  have (𝔭 : DegOne F) : ∃ w, f w = P.Fr 𝔭 ∧ (IsConj (f (Fr₀ (pnorm 𝔭.1))) (P.Fr 𝔭) → IsConj (Fr₀ (pnorm 𝔭.1)) w) := by
    by_cases h : IsConj (f (Fr₀ (pnorm 𝔭.1))) (P.Fr 𝔭)
    · obtain ⟨g, e⟩ := r.surjective.exists.1 (isConj_iff.1 h)
      exact ⟨g * Fr₀ (pnorm 𝔭.1) * g⁻¹, by simpa, fun _ => isConj_iff.2 ⟨g, rfl⟩⟩
    exact (r.surjective _).imp fun _ e => ⟨e, h.elim⟩
  choose w e near using this
  let Fr 𝔭 : S := ⟨w 𝔭, show f _ ∈ P.S from e 𝔭 ▸ (P.Fr 𝔭).2⟩
  have e' 𝔭 : φ (Fr 𝔭) = P.Fr 𝔭 := Subtype.ext (e 𝔭)
  have same : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : DegOne F, pnorm 𝔭.1 = p → ∀ u : S, IsConj (Fr₀ p) u → IsConj (P.Fr 𝔭) (φ u) → IsConj (Fr 𝔭) u := by
    filter_upwards [iff, eventually_degOne.2 P.mem_of_conj] with p iff mem 𝔭 o u c k
    obtain ⟨g, h⟩ := isConj_iff.1 ((near 𝔭 (o ▸ (iff _).2 ⟨𝔭, o, .refl _⟩)).symm.trans (o ▸ c))
    exact isConj_iff.2 ⟨⟨g, mem 𝔭 o _ (f g) k (show _ = f u by simp [← h, e])⟩, Subtype.ext h⟩
  refine ⟨⟨P.factors, lie, S, P.isOpen.preimage (map_continuous f), (P.S.index_comap_of_surjective r.surjective).trans P.index, Fr,
    fun 𝔭 => by rw [← r.pos_eq, e, P.pos_Fr], ?_, ?_, P.eq_of_isConj.mono fun 𝔭 h 𝔮 c => h 𝔮 (by simpa only [e'] using φ.map_isConj c),
    P.mem_of_commute.mono fun 𝔭 h g c => h (f g) (e 𝔭 ▸ c.map f)⟩, fun _ => .rfl, e⟩
  · filter_upwards [conj, P.period, period_unique N P.lie, tendsto_fst_likely.eventually same] with x ⟨u, per, c⟩ h unique same 𝔭 s
    obtain ⟨⟨y, m⟩, k, per'⟩ := h 𝔭 s
    obtain rfl := unique _ (r.periods per) y per' <| by
      rw [r.pos_eq, pos_of_isConj c, pos, ← pnorm_eq s.mem, ← P.pos_Fr]; exact pos_of_isConj (P.S.subtype.map_isConj k.symm)
    exact ⟨⟨u, m⟩, same 𝔭 (pnorm_eq s.mem) _ c k, per⟩
  filter_upwards [conj, period_unique N' lie, tendsto_fst_likely.eventually (iff.and same)] with x ⟨y, per', c⟩ unique ⟨iff, same⟩ u per p w k
  obtain rfl := unique u per y per' (by rw [p, pos_of_isConj c, pos])
  exact ((iff (φ w)).1 (f.1.map_isConj (c.trans k))).imp fun 𝔭 h => same 𝔭 h.1 w (c.trans k) h.2

omit [HasCopies L] in
theorem tendsto_induced [Fintype (Z ⧸ P.S)] {n} (euler : Zeros.EulerProducts n Fr₀) {f : Z → ℝ} (c : Continuous f) (k : HasCompactSupport f)
    (cl : ∀ s ∈ P.S, ∀ z, f (s * z) = f (z * s)) :
    Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * ∑ g : Z ⧸ P.S, f (g.out⁻¹ * (Fr₀ p * Z.real (-t)) * g.out)) atTop (𝓝 (Module.finrank ℚ F * ∫ z, f z)) := by
  have supp (g : Z) : HasCompactSupport fun z => f (g⁻¹ * z * g) := k.comp_homeomorph ((Homeomorph.mulLeft g⁻¹).trans (.mulRight g))
  have out (g z : Z) : f ((g : Z ⧸ P.S).out⁻¹ * z * (g : Z ⧸ P.S).out) = f (g⁻¹ * z * g) := by
    obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul P.S g
    simp [k, mul_assoc, cl _ (inv_mem s.2)]
  have cls (x y : Z) : ∑ g : Z ⧸ P.S, f (g.out⁻¹ * (x * y) * g.out) = ∑ g : Z ⧸ P.S, f (g.out⁻¹ * (y * x) * g.out) := by
    refine Fintype.sum_equiv (toPerm y) _ _ (QuotientGroup.forall_mk.2 fun g => ?_)
    rw [toPerm_apply, MulAction.Quotient.smul_mk, out, out]; simp [mul_assoc]
  have all := Finset.sum_induction (s := .univ) (fun (g : Z ⧸ P.S) (z : Z) => f (g.out⁻¹ * z * g.out)) HasCompactSupport (fun _ _ a b => a.add b) .zero fun g _ => supp g.out
  rw [Finset.sum_fn] at all
  have lim := euler.chebotarev (fun z => ∑ g : Z ⧸ P.S, f (g.out⁻¹ * z * g.out)) (by fun_prop) all cls
  have i (g : Z) : Integrable fun z => f (g⁻¹ * z * g) := Continuous.integrable_of_hasCompactSupport (by fun_prop) (supp g)
  rw [integral_finsetSum _ fun (g : Z ⧸ P.S) _ => i g.out] at lim
  have int (g : Z) : ∫ z, f (g⁻¹ * z * g) = ∫ z, f z := (integral_mul_left_eq_self (fun z => f (z * g)) _).trans (integral_mul_right_eq_self ..)
  simpa only [int, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, ← P.S.index_eq_card, P.index, nsmul_eq_mul] using lim

theorem chebotarev (f : Z → ℝ) (c : Continuous f) (k : HasCompactSupport f) (off : ∀ z ∉ P.S, f z = 0) (cl : ∀ s ∈ P.S, ∀ z, f (s * z) = f (z * s)) :
    Tendsto (fun t => ∑' 𝔭 : DegOne F, Real.log (pnorm 𝔭.1) / pnorm 𝔭.1 * f (P.Fr 𝔭 * Z.real (-t))) atTop (𝓝 (Module.finrank ℚ F * ∫ z, f z)) := by
  obtain ⟨_, Fr₀, pos, conj, euler⟩ := HasFrobenius.out N P.lie
  have := finiteIndex P.isOpen
  have := Fintype.ofFinite (Z ⧸ P.S)
  obtain ⟨R, b⟩ := k.bddAbove_image Z.continuous_pos.abs.continuousOn
  refine (P.tendsto_induced euler c k cl).congr' ?_
  filter_upwards [(tendsto_atTop_add_const_right _ (-R) tendsto_id).eventually (eventually_primesIn (P.sum_induced pos conj) (2 * R + 1))] with t h
  have zero {z} (p : Nat.Primes) (e : Z.pos z = Real.log p - t) (n : p ∉ primesIn (2 * R + 1) (t + -R)) : f z = 0 :=
    image_eq_zero_of_notMem_tsupport fun m => n (by have := abs_le.1 (b ⟨z, m, rfl⟩); simp; constructor <;> linarith)
  have (p : ℕ) := Fintype.ofFinite (Ones F p)
  let e : (Σ p : Nat.Primes, Ones F p) ≃ DegOne F := ⟨(·.2.1), fun 𝔭 => ⟨⟨_, 𝔭.2⟩, 𝔭, rfl⟩, fun x => Sigma.subtype_ext (Subtype.ext x.2.2) rfl, fun _ => rfl⟩
  rw [tsum_eq_sum (s := primesIn (2 * R + 1) (t + -R)) fun p n => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => zero p (by simp [pos]; ring) n),
    ← e.tsum_eq, tsum_eq_sum (s := (primesIn (2 * R + 1) (t + -R)).sigma fun _ => .univ) fun x n =>
      mul_eq_zero_of_right _ (zero x.1 (by simp [P.pos_Fr, e, x.2.2, sub_eq_add_neg]) fun m => n (Finset.mem_sigma.2 ⟨m, Finset.mem_univ _⟩)), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p m => ?_
  have := h p m (fun z => f (z * Z.real (-t))) (fun z n => off _ (mt (P.S.mul_mem_cancel_right (real_mem P.isOpen _)).1 n))
    fun s m z => by rw [mul_assoc, cl s m, mul_assoc, Z.real_comm, mul_assoc]
  simp only [finsum_eq_sum_of_fintype, mul_assoc] at this
  simp only [e, Equiv.coe_fn_mk, fun 𝔭 : Ones F p => 𝔭.2, ← Finset.mul_sum, this, mul_assoc, Z.real_comm]

theorem le_of_most {T : Subgroup Z} (o : IsOpen (T : Set Z)) (h : ∀ᶠ x in most Θ.primes, ∀ 𝔭 : DegOne F, Selects Θ.primes div x.1 x.2 𝔭 →
    ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → u ∈ T) : P.S ≤ T := by
  replace o : IsOpen ((P.S ⊓ T : Subgroup Z) : Set Z) := P.isOpen.inter o
  have := finiteIndex P.isOpen; have := finiteIndex o
  have := fixed_eq_of_most N _ _ (isOpen_ker P.isOpen) (isOpen_ker o) (exists_smul_eq Z) ?_ 1
  · exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne (by simpa only [map_one, fixed_one] using! this))
  filter_upwards [most_selects P.factors (h.and (most_le_likely P.period)), most_le_likely P.exists_prime] with x some all u per p
  refine Nat.card_le_card_of_surjective (fun c => ⟨Subgroup.quotientMapOfLE inf_le_left c.1, by
    obtain ⟨⟨g⟩, h⟩ := c; exact smul_coset.2 (smul_coset.1 h).1⟩) fun ⟨c, fix⟩ => ?_
  induction c using QuotientGroup.induction_on with | H g
  obtain ⟨𝔭, c⟩ := all u per p ⟨_, smul_coset.1 fix⟩ (isConj_iff.2 ⟨g⁻¹, by simp⟩)
  have pos : Z.pos (P.Fr 𝔭) = Real.log x.1 := by simpa [p] using pos_of_isConj (P.S.subtype.map_isConj c.symm)
  obtain ⟨v, s, mem, k⟩ := some _ (mem_primesAbove_of_eq (P.pnorm_eq_of_pos pos))
  obtain ⟨w, k, per⟩ := k 𝔭 s
  replace mem := mem 𝔭 s w per ((pos_of_isConj (P.S.subtype.map_isConj k)).trans pos)
  obtain ⟨s, e⟩ := isConj_iff.1 (c.symm.trans k)
  refine ⟨⟨(g * s.1⁻¹ : Z), smul_coset.2 ?_⟩, Subtype.ext (QuotientGroup.mk_mul_of_mem _ s⁻¹.2)⟩
  convert Subgroup.mem_inf.2 ⟨w.2, mem⟩ using 1; simp [← e, mul_assoc]

end RayClassTheory.Part
