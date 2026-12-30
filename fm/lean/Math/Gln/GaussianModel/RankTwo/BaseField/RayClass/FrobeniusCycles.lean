import Gln.GaussianModel.RankTwo.BaseField.RayClass.Existence
import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import Gln.GaussianModel.RankTwo.BaseField.RayClass.ClassField
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.FrobeniusCycles

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Filter Topology MulAction MeasureTheory NumberField Module
open GaussianFoundations.Ideles (Place pnorm DegOne primeClass Onto)
open Maass.Legs hiding Splits
open Automorphic.Tower (cycles cycles_eq bijective_cycles cycles_embPerm_le)
variable {L : Lin} [World L] [Sheaves L] [Places L] {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {Θ : Integers.Theta L} {Y Z : Flow}
  {div : Place F → L.Div} {div' : Place E → L.Div} {N : Cover Θ Z} {p : Nat.Primes} {𝔭 : Place F}

private def deg (𝔭 : Place F) : ℕ := ArithmeticFunction.cardFactors (pnorm 𝔭)

private theorem deg_spec (m : 𝔭 ∈ primesAbove F p) : 0 < deg 𝔭 ∧ pnorm 𝔭 = p.1 ^ deg 𝔭 := by
  obtain ⟨f, pos, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 m)
  rw [deg, e, ArithmeticFunction.cardFactors_apply_prime_pow p.2]; exact ⟨pos, rfl⟩

theorem pnorm_under [Algebra F E] (𝔓 : DegOne E) : pnorm (𝔓.1.under (𝓞 F)) = pnorm 𝔓.1 := ((Nat.dvd_prime 𝔓.2).1 (AddSubgroup.card_dvd_of_injective
  (Ideal.quotientMap 𝔓.1.asIdeal (algebraMap (𝓞 F) _) le_rfl).toAddMonoidHom Ideal.quotientMap_injective)).resolve_left (Ideles.one_lt_pnorm (𝔓.1.under (𝓞 F))).ne'

theorem likely_under [Algebra F E] {D} (f : Factors D div) (f' : Factors D div') {c : ℕ} (le : ∀ 𝔓, div' 𝔓 ≤ (c : ℝ) • div (𝔓.under (𝓞 F))) :
    ∀ᶠ x in likely D, ∀ 𝔓 : DegOne E, Selects D div' x.1 x.2 𝔓 → Selects D div x.1 x.2 (𝔓.1.under (𝓞 F)) :=
  have := countable_place (F := E)
  likely_of_ae <| f.ae_selects_iff.mono fun q h => ae_all_iff.2 fun 𝔓 => (placesOver_ac ..).ae_le <| by
    have n := f.nonneg (𝔓.1.under (𝓞 F))
    filter_upwards [h, order_inf (f'.nonneg 𝔓) (smul_nonneg (c.cast_nonneg (α := ℝ)) n), order_smul n c.cast_nonneg] with v h l e s
    rw [inf_of_le_left (le _), e] at l
    exact h.1 _ (mem_primesAbove_of_eq ((pnorm_under 𝔓).trans (pnorm_eq s.mem))) (pos_of_mul_pos_right (s.pos.trans_le (l.trans_le (min_le_right ..))) c.cast_nonneg)

variable (div N) in
structure Labels (S : Subgroup Z) (R : Z → Place F → Prop) : Prop where
  period : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → R u 𝔭
  eq {u 𝔭 𝔮} : R u 𝔭 → ∀ s ∈ S, R (s * u * s⁻¹) 𝔮 → 𝔭 = 𝔮
  pow_mem {u 𝔭} : R u 𝔭 → u ^ deg 𝔭 ∈ S

variable [HasCopies L]

theorem LieCode.exists_labels {q : Onto F Y} {A} (C : LieCode div q A) (f : Factors Θ.primes div) (m : ∀ y, N.field (A y)) : ∃ R, Labels div N (group N m) R := by
  have := q.isMulCommutative
  obtain ⟨a, act⟩ := exists_hom N m C.uniformContinuous.continuous C.faithful
  refine ⟨fun u 𝔭 => ∃ w, w.1 = u ^ deg 𝔭 ∧ a w = q.map (primeClass 𝔭), (C.frobenius f N m).mono fun x h 𝔭 s u per p => ?_,
    fun {u 𝔭 𝔮} ⟨w, e, k⟩ s m ⟨w', e', k'⟩ => by_contra fun ne => ?_, fun ⟨w, e, _⟩ => e ▸ w.2⟩
  · replace p : Z.pos (u ^ deg 𝔭) = Real.log (pnorm 𝔭) := by simp [(deg_spec s.mem).2, p]
    replace h := h 𝔭 s _ ((Square.periodGroup N _).pow_mem per _) p
    exact ⟨⟨_, _, by rw [p]; simp, h⟩, rfl,
      (inv_mul_eq_one.1 <| C.faithful _ (by rw [Y.pos_mul, (act _).1, p]; simp) fun y => by rw [← mul_assoc, ← (act _).2, h, inv_mul_cancel_right]).symm⟩
  have := map_eq_of_isConj a (u := w ^ deg 𝔮) (w := w' ^ deg 𝔭) (isConj_iff.2 ⟨⟨s, m⟩, Subtype.ext (by simp [e, e', pow_right_comm u (deg 𝔭)])⟩)
  exact (deg_spec (exists_mem_primesAbove 𝔮).choose_spec).1.ne' (mod_cast (q.independent C.ker ne (m := deg 𝔮) (n := deg 𝔭) (by simpa [k, k'] using this)).1)

namespace Part
variable (P : Part div N)

theorem eventually_cycles_le_card_primesAbove (fields : HasNumberFields Θ) {Fr : ℕ → Z} (pos : ∀ p, Z.pos (Fr p) = Real.log p)
    (conj : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u) :
    ∀ᶠ p : Nat.Primes in cofinite, cycles (toPermHom Z (Z ⧸ P.S) (Fr p)) ≤ Nat.card (primesAbove F p) := by
  classical
  have := finiteIndex P.isOpen
  obtain ⟨G, h⟩ := fields
  obtain ⟨⟨Z₁, M⟩, l, l'⟩ := ((eventually_le_covers N).and (eventually_le_covers G)).exists
  obtain ⟨f, r⟩ := exists_restricts M N l
  obtain ⟨f', r'⟩ := exists_restricts M G l'
  obtain ⟨g, e⟩ : ∃ g : Z₁ →ₜ* GalQ, ∀ u, Flow.snd GalQ (f' u) = g u := ⟨(Flow.snd GalQ).comp f', fun _ => rfl⟩
  have both : ∀ᶠ x in likely Θ.primes, ∀ u ∈ M.act.periods x.2, Z₁.pos u = Real.log x.1 →
      IsConj (Fr x.1) (f u) ∧ ∃ σ, IsFrobenius x.1 σ ∧ embPerm F (g u) = embPerm F σ := by
    filter_upwards [h _ ((isOpen_ker_embPerm F).mem_nhds (one_mem _)), conj, period_unique N P.lie] with x ⟨σ, frob, near⟩ ⟨w, per', k⟩ unique u per p
    obtain rfl := unique _ (r.periods per) w per' (by rw [r.pos_eq, p, pos_of_isConj k, pos])
    exact ⟨k, σ, frob, (embPerm F).eq_iff.2 (e u ▸ near _ (r'.periods per) ((r'.pos_eq u).trans p))⟩
  have eq : ∀ u, fixed (embPerm F (g u)) = fixed (toPermHom Z (Z ⧸ P.S) (f u)) := by
    refine fixed_eq_of_most M ((embPerm F).comp g.1) ((toPermHom Z (Z ⧸ P.S)).comp f.1) ((isOpen_ker_embPerm F).preimage g.2)
      ((isOpen_ker P.isOpen).preimage f.2) (fun x y => r.surjective.exists.1 (exists_smul_eq Z x y)) (most_le_likely ?_)
    filter_upwards [both, tendsto_fst_likely.eventually ((fixed_embPerm_le F).and (P.sum_induced pos conj))] with x h ⟨le, sum⟩ u per p
    obtain ⟨c, σ, frob, e⟩ := h u per p
    refine ((congrArg fixed e).trans_le (le σ frob)).trans_eq (.trans ?_ (fixed_isConj (toPermHom Z (Z ⧸ P.S)) c).symm)
    have := Fintype.ofFinite (Z ⧸ P.S); have := Fintype.ofFinite (Ones F x.1)
    have := sum (fun z => if z ∈ P.S then 1 else 0) (by simp) fun s m z => by simp only [mul_mem_cancel_left m, mul_mem_cancel_right m]
    simpa [finsum_eq_sum_of_fintype, ← smul_coset, QuotientGroup.out_eq', fixed, Fintype.card_subtype, -MulAction.Quotient.smul_mk] using this
  filter_upwards [exists_of_likely (both.and M.exists_period), cycles_embPerm_le F] with p ⟨v, h, u, per, e⟩ le
  obtain ⟨c, σ, frob, e⟩ := h u per e
  refine (cycles_eq fun j => ?_).trans_le (le σ frob)
  obtain ⟨z, c⟩ := isConj_iff.1 c
  rw [← e, ← map_zpow, ← map_zpow, ← map_zpow, eq, map_zpow f, ← c, conj_zpow]
  exact (fixed_isConj _ (isConj_iff.2 ⟨z, rfl⟩)).symm

theorem exists_label (fields : HasNumberFields Θ) {R} (l : Labels div N P.S R) {Fr : ℕ → Z} (pos : ∀ p, Z.pos (Fr p) = Real.log p)
    (conj : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u) : ∀ᶠ p : Nat.Primes in cofinite, ∀ w, IsConj (Fr p) w →
      ∃ 𝔭 ∈ primesAbove F p, ∀ u, IsConj (Fr p) u → R u 𝔭 → ∃ s ∈ P.S, s * w * s⁻¹ = u := by
  have := finiteIndex P.isOpen
  filter_upwards [P.eventually_cycles_le_card_primesAbove fields pos conj, P.factors.sum_logb, P.factors.exists_selects (conj.and l.period)] with p few sum some
  have inv {w} (h : IsConj (Fr p) w) : ∃ g, g⁻¹ * Fr p * g = w := (isConj_iff.1 h).elim fun g e => ⟨g⁻¹, by simpa⟩
  have (𝔭 : primesAbove F p) : ∃ g, R (g⁻¹ * Fr p * g) 𝔭 := by
    obtain ⟨v, -, s, ⟨u, per, c⟩, h⟩ := some _ 𝔭.2 ∅ (by simp)
    obtain ⟨g, rfl⟩ := inv c
    exact ⟨g, h _ s _ per ((pos_of_isConj c).trans (pos p))⟩
  choose g h using this
  have alike {x y : Z} {k : ℤ} (e : (toPermHom Z (Z ⧸ P.S) (Fr p) ^ k) x = y) : ∃ s ∈ P.S, s * (x⁻¹ * Fr p * x) * s⁻¹ = y⁻¹ * Fr p * y := by
    rw [← map_zpow] at e
    exact ⟨y⁻¹ * (Fr p ^ k * x), QuotientGroup.eq.1 e.symm, by group⟩
  have bij := bijective_cycles (c := fun 𝔭 => (g 𝔭 : Z ⧸ P.S)) (f := (deg ·.1)) (fun 𝔭 => (deg_spec 𝔭.2).1) (fun 𝔭 => ?_)
    (fun 𝔭 𝔮 ⟨_, e⟩ => (alike e).elim fun s k => Subtype.ext (l.eq (h 𝔭) s k.1 (k.2 ▸ h 𝔮))) few ?_
  · have all {w} (c : IsConj (Fr p) w) : ∃ 𝔭, ∃ s ∈ P.S, s * ((g 𝔭)⁻¹ * Fr p * g 𝔭) * s⁻¹ = w := by
      obtain ⟨y, rfl⟩ := inv c
      obtain ⟨⟨𝔭, k⟩, e⟩ := bij.2 y
      exact ⟨𝔭, alike (k := k.1) e⟩
    intro w c
    obtain ⟨𝔭, s, m, rfl⟩ := all c
    refine ⟨_, 𝔭.2, fun u c r => ?_⟩
    obtain ⟨𝔮, t, n, rfl⟩ := all c
    obtain rfl := Subtype.ext (l.eq (h 𝔮) t n r)
    exact ⟨t * s⁻¹, mul_mem n (inv_mem m), by group⟩
  · rw [← map_pow]; refine smul_coset.2 ?_
    simpa only [← inv_inv (g 𝔭) ▸ conj_pow (a := (g 𝔭)⁻¹) (b := Fr p) (i := deg 𝔭.1)] using l.pow_mem (h 𝔭)
  rw [← P.S.index_eq_card, P.index, ← Nat.cast_inj (R := ℝ), ← sum, Finset.sum_coe_sort, Nat.cast_sum]
  exact Finset.sum_congr rfl fun 𝔭 m => by simp [(deg_spec m).2, Real.logb, p.2.log_pos.ne']

theorem spread_of_labels (fields : HasNumberFields Θ) (P' : Part div' N) (le : P'.S ≤ P.S) {R R'} (l : Labels div N P.S R) (l' : Labels div' N P'.S R') :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : DegOne F, pnorm 𝔭.1 = p → ∀ w, IsConj (P.Fr 𝔭) w →
      .ofReal (1 / finrank ℚ E / 2) ≤ placesOver Θ.primes p {v | (∃ s ∈ P'.S, s * w * s⁻¹ ∈ N.act.periods v) ∧ Selects Θ.primes div p v 𝔭} := by
  obtain ⟨-, Fr, pos, conj, -⟩ := HasFrobenius.out N P.lie
  filter_upwards [P'.exists_label fields l' pos conj, P.isConj_iff_exists pos conj, P.factors.exists_selects (P.period.and l.period),
    P'.factors.exists_selects (conj.and (P.factors.likely_selects.and (l.period.and l'.period)))] with p label iff some some' 𝔭 e w c
  obtain ⟨𝔓, m, h⟩ := label w ((iff w).2 ⟨𝔭, e, c⟩)
  refine le_of_not_ge fun small => ?_
  obtain ⟨v, n, s', ⟨u, per, k⟩, ⟨𝔮, s⟩, r, r'⟩ := some' 𝔓 m _ small
  have o := (pos_of_isConj k).trans (pos p)
  obtain ⟨t, m, rfl⟩ := h u k (r' 𝔓 s' u per o)
  obtain ⟨v₀, -, s₀, h₀, r₀⟩ := some _ (mem_primesAbove_of_eq e) ∅ (by simp)
  obtain ⟨y, c₀, per₀⟩ := h₀ 𝔭 s₀
  obtain ⟨g, rfl⟩ := isConj_iff.1 (c₀.symm.trans c)
  obtain rfl := l.eq (r₀ _ s₀ y per₀ ((pos_of_isConj (P.S.subtype.map_isConj c₀)).trans (e ▸ P.pos_Fr 𝔭))) _ (mul_mem (le m) g.2)
    (by simpa [mul_assoc] using r 𝔮 s _ per o)
  exact n ⟨⟨t, m, per⟩, s⟩

theorem exists_labels (fields : HasNumberFields Θ) {q : Onto F Y} {A} (C : LieCode div q A) (m : ∀ y, N.field (A y)) : ∃ R, Labels div N P.S R := by
  have le (P P' : Part div N) : P.S ≤ P'.S := P.le_of_most P'.isOpen <| most_le_likely <| by
    filter_upwards [P'.period, period_unique N P.lie] with x h unique 𝔭 s u per p
    obtain ⟨w, c, per'⟩ := h 𝔭 s
    exact unique w per' u per ((pos_of_isConj (P'.S.subtype.map_isConj c)).trans (by rw [p, ← pnorm_eq s.mem]; exact P'.pos_Fr 𝔭)) ▸ w.2
  obtain ⟨P', e, -⟩ := C.exists_part P.factors fields N m P.lie
  rw [(le P P').antisymm (le P' P), e]
  exact C.exists_labels P.factors m

theorem spread {n Q} (H : HasClassField Θ div n Q) {T : Subgroup P.S} (o : IsOpen (T : Set P.S))
    (h : ∀ᶠ 𝔭 : DegOne F in cofinite, Q 𝔭 → ∀ u, IsConj (P.Fr 𝔭) u → u ∈ T) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : DegOne F, pnorm 𝔭.1 = p → ∀ z, .ofReal (1 / (finrank ℚ F * n) / 2) ≤
      placesOver Θ.primes p {v | (∃ t ∈ T, (t * z * P.Fr 𝔭 * (t * z)⁻¹).1 ∈ N.act.periods v) ∧ Selects Θ.primes div p v 𝔭} := by
  obtain ⟨E, _, _, _, div', degree, f', ⟨C'⟩, under, principal⟩ := H.out
  obtain ⟨_, _, _, C, -⟩ := H.code.some.exists_lieCode
  obtain ⟨_, _, _, C', -⟩ := C'.exists_lieCode
  obtain ⟨_, N₁, lie, l₁, m⟩ := C.exists_cover P.factors N P.lie
  obtain ⟨Z', M, lie, l, m'⟩ := C'.exists_cover f' N₁ lie
  obtain ⟨f, r⟩ := exists_restricts M N (l₁.trans l)
  obtain ⟨P₁, mem, fr⟩ := P.exists_lift r lie
  obtain ⟨P', -⟩ := C'.exists_part f' H.fields M m' lie
  obtain ⟨R, a⟩ := P₁.exists_labels H.fields C fun y => l (m y)
  obtain ⟨R', a'⟩ := P'.exists_labels H.fields C' m'
  have sub : P'.S ≤ (T.map P.S.subtype).comap f.1 := P'.le_of_most ((P.isOpen.isOpenMap_subtype_val _ o).preimage f.2) <| most_le_likely <| by
    filter_upwards [likely_under P.factors f' under, P.period, period_unique N P.lie,
      tendsto_fst_likely.eventually ((eventually_degOne.2 h).and (eventually_degOne.2 principal))] with x sel period unique ⟨h, q⟩ 𝔓 s u per p
    obtain ⟨𝔭, e⟩ : ∃ 𝔭 : DegOne F, 𝔓.1.under (𝓞 F) = 𝔭 := ⟨⟨_, (congrArg Nat.Prime (pnorm_under 𝔓)).mpr 𝔓.2⟩, rfl⟩
    replace sel := e ▸ sel 𝔓 s
    obtain ⟨w, c, per'⟩ := period 𝔭 sel
    exact ⟨w, h 𝔭 (pnorm_eq sel.mem) (e ▸ q 𝔓 (pnorm_eq s.mem)) w c, unique w per' (f u) (r.periods per)
      ((pos_of_isConj (P.S.subtype.map_isConj c)).trans (by rw [r.pos_eq, p, ← pnorm_eq sel.mem]; exact P.pos_Fr 𝔭))⟩
  filter_upwards [P₁.spread_of_labels H.fields P' (fun u m => (mem u).2 (Subgroup.map_subtype_le T (sub m))) a a'] with p h 𝔭 e z
  obtain ⟨y, k⟩ := r.surjective z
  refine le_trans ?_ ((h 𝔭 e _ (isConj_iff.2 ⟨⟨y, (mem y).2 (k ▸ z.2)⟩, rfl⟩)).trans (measure_mono fun v => .imp_left fun ⟨s, m, per⟩ => ?_))
  · have : 0 < finrank ℚ E := finrank_pos
    gcongr; rw [← finrank_mul_finrank ℚ F E]; exact mod_cast Nat.mul_le_mul_left _ degree
  obtain ⟨t, m, (e : t.1 = f s)⟩ := sub m
  exact ⟨t, m, by simpa [e, k, fr, mul_assoc] using r.periods per⟩

end Part
end RayClassTheory
