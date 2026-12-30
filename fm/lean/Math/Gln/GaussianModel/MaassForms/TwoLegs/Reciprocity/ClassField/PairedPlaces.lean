import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.ChebotarevCovers
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.KummerField
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Main

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm)
open Square (selecting)
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z Z' : Flow} {div : Place F → L.Div}
  {ι : Type} [Finite ι] {X : L.Sub ι} {M : Cover Θ Z}

variable (Θ div) in
structure Numbers where
  i : F →+* Qbar
  cover : Cover Θ (.prod GalQ)
  factors : Factors Θ.primes div
  frob : ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
    ∃ σ, FrobAt i x.1 𝔭 σ ∧ ∀ u, Frob cover x u → σ⁻¹ * Flow.snd GalQ u ∈ U

theorem mul_mem_iff {G : Type} [Group G] {H : Subgroup G} (h : H.index ∣ 2) {a b} : a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) :=
  ((Nat.dvd_prime Nat.prime_two).1 h).elim (fun e => by simp [Subgroup.index_eq_one.1 e]) (H.mul_mem_iff_of_index_two ·)

theorem conj_mem_iff {G : Type} [Group G] {H : Subgroup G} (h : H.index ∣ 2) {a b} : a * b * a⁻¹ ∈ H ↔ b ∈ H := by
  simp only [mul_mem_iff h, inv_mem_iff]; tauto

omit [Sheaves L] [Places L] in
variable (M) in
theorem isClosed_fixingSubgroupOfFlow (E) : IsClosed (fixingSubgroupOfFlow M E : Set Z) := isClosed_of_closure_subset fun _ c => mem_fixers.2 fun κ _ X e m =>
  closure_minimal (fun _ a => mem_fixers.1 a κ X e m) (isClosed_eq ((M.act.continuous m).comp Z.continuous_phase) continuous_const) c

omit [Sheaves L] [Places L] in
theorem exists_other (h : Factors Θ.primes div) (two : Module.finrank ℚ F = 2) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : Place F, pnorm 𝔭 = p → ∃ 𝔮, 𝔭 ≠ 𝔮 ∧ pnorm 𝔮 = p := (h.split_or_inert two).mono fun p split 𝔭 e => by
  obtain ⟨⟨a, b, ne, x, y⟩, -⟩ | ⟨-, a, x, y⟩ := split
  · exact (ne.ne_or_ne 𝔭).elim (fun n => ⟨a, n.symm, x⟩) fun n => ⟨b, n.symm, y⟩
  · obtain rfl := Finset.mem_singleton.1 (y ▸ mem_primesAbove_of_eq e)
    nlinarith [p.2.two_le]

namespace Numbers
variable (ν : Numbers Θ div)

def field : SubField L := fixedBy ν.cover.galExt (((fixing ν.i).comap (Flow.snd GalQ).1).subgroupOf _)

theorem field_apply : ν.field X ↔ ν.cover.field X ∧ ∀ g, (Flow.prod GalQ).pos g = 0 → Flow.snd GalQ g ∈ fixing ν.i → ν.cover.act g X = X :=
  (fixedBy_apply ..).trans (and_congr_right' Subtype.forall)

theorem le_field : Θ.field ≤ ν.field := le_fixedBy ..

theorem field_le : ν.field ≤ ν.cover.field := fun _ _ _ h => (ν.field_apply.1 h).1

variable [HasCopies L]

theorem mem_fixingSubgroupOfFlow_cover {z} : z ∈ fixingSubgroupOfFlow ν.cover ν.field ↔ Flow.snd GalQ z ∈ fixing ν.i := by
  rw [← show Flow.snd GalQ (Flow.phase _ z) = Flow.snd GalQ z by simp [Flow.phase_apply]]
  exact ⟨fun h => ν.cover.facts.subgroup (H := ((fixing ν.i).comap (Flow.snd GalQ).1).subgroupOf _) (g := ⟨_, Flow.pos_phase _ z⟩)
    ((Subgroup.isClosed_of_isOpen _ (isOpen_fixing ν.i)).preimage ((map_continuous (Flow.snd GalQ)).comp continuous_subtype_val))
    fun _ _ X m k => h _ X ((fixedBy_apply ..).2 ⟨m, k⟩) m, fun h => mem_fixers.2 fun _ _ X e _ => (ν.field_apply.1 e).2 _ (Flow.pos_phase ..) h⟩

variable (deg : Module.finrank ℚ F ∣ 2) (le : ν.field ≤ M.field)

section
include deg le

theorem exists_adjoin : ∃ (Z' : Flow) (N : Cover Θ Z') (f g : _), Restricts N M f ∧ Restricts N ν.cover g ∧
    ∀ z, f z ∈ fixingSubgroupOfFlow M ν.field ↔ Flow.snd GalQ (g z) ∈ fixing ν.i := by
  obtain ⟨⟨Z', N⟩, a, b⟩ := ((eventually_le_covers M).and (eventually_le_covers ν.cover)).exists
  obtain ⟨f, r⟩ := exists_restricts N M a
  obtain ⟨g, s⟩ := exists_restricts N _ b
  have zero {z} (p : Z'.pos z = 0) : f z ∈ fixingSubgroupOfFlow M ν.field ↔ Flow.snd GalQ (g z) ∈ fixing ν.i := by
    rw [← ν.mem_fixingSubgroupOfFlow_cover, mem_fixers, mem_fixers, phase_eq ((r.pos_eq z).trans p), phase_eq ((s.pos_eq z).trans p)]
    exact forall₄_congr fun _ _ X m => by simp [le m, ν.field_le m, r.act_eq, s.act_eq]
  have sq σ : σ * σ ∈ fixing ν.i := (mul_mem_iff (index_fixing ν.i ▸ deg)).2 .rfl
  have sq' w : w * w ∈ fixingSubgroupOfFlow M ν.field := by
    obtain ⟨z, e⟩ := r.surjective (Z.phase w)
    rw [← phase_mem_fixingSubgroupOfFlow, map_mul, ← e, ← map_mul, zero (by simp [← r.pos_eq, e]), map_mul, map_mul]; apply sq
  refine ⟨Z', N, f, g, r, s, fun z => ?_⟩
  rw [← Z'.real_mul_phase z, ← add_halves (Z'.pos z), Z'.real_add]
  simp only [map_mul, mul_mem_cancel_left (sq _), mul_mem_cancel_left (sq' _), zero (Z'.pos_phase z)]

theorem index_fixingSubgroupOfFlow : (fixingSubgroupOfFlow M ν.field).index = Module.finrank ℚ F := by
  obtain ⟨_, _, f, g, r, s, e⟩ := ν.exists_adjoin deg le
  rw [← Subgroup.index_comap_of_surjective _ (f := f.1) r.surjective, ← index_fixing ν.i,
    ← (fixing ν.i).index_comap_of_surjective (f := ((Flow.snd GalQ).comp g).1) (.comp (g := Flow.snd GalQ) (fun σ => ⟨_, Flow.snd_inr σ⟩) s.surjective)]
  exact congrArg _ (Subgroup.ext e)

theorem index_dvd : (fixingSubgroupOfFlow M ν.field).index ∣ 2 := ν.index_fixingSubgroupOfFlow deg le ▸ deg

theorem finiteIndex : (fixingSubgroupOfFlow M ν.field).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero two_ne_zero (ν.index_dvd deg le)⟩

theorem isOpen_fixingSubgroupOfFlow : IsOpen (fixingSubgroupOfFlow M ν.field : Set Z) :=
  have := ν.finiteIndex deg le; Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_fixingSubgroupOfFlow ..)

theorem frob_fixes : ∀ᶠ x in likely Θ.primes, ∀ u, Frob M x u → (u ∈ fixingSubgroupOfFlow M ν.field ↔ ∃ 𝔭, x ∈ selecting Θ.primes div 𝔭) := by
  obtain ⟨_, N, f, g, r, s, e⟩ := ν.exists_adjoin deg le
  obtain ⟨ρ, p, ball⟩ := Metric.isOpen_iff.1 (ν.isOpen_fixingSubgroupOfFlow deg le) 1 (one_mem _)
  filter_upwards [exists_frob N, Square.small_inertia M p, ν.factors.likely_selects, ν.frob _ ((isOpen_fixing ν.i).mem_nhds (one_mem _)),
    likely_large (eventually_fixing ν.i)] with x ⟨w, b⟩ small ⟨𝔭, sel⟩ fr split u a
  obtain ⟨σ, h, near⟩ := fr 𝔭 sel
  have : u⁻¹ * f w ∈ fixingSubgroupOfFlow M ν.field := ball <| by
    rw [Metric.mem_ball', ← inv_mul_cancel u, dist_mul_left]; exact small _ a.1 _ (b.map r).1 (a.2.trans (b.map r).2.symm)
  rw [← mul_mem_cancel_right this, mul_inv_cancel_left, e, ← mul_inv_cancel_left σ (Flow.snd _ _), mul_mem_cancel_right (near _ (b.map s)), split 𝔭 sel.mem σ h]
  exact ⟨fun k => ⟨𝔭, k, sel⟩, fun ⟨_, k, o⟩ => sel.unique o ▸ k⟩

omit le in
theorem exists_cover : ∃ (Z : Flow) (M : Cover Θ Z), Finite Z.ker ∧ M.field = ν.field ∧ ∀ z ∈ fixingSubgroupOfFlow M ν.field, Z.phase z = 1 := by
  have : (fixingSubgroupOfFlow ν.cover ν.field).Normal := ⟨fun _ h _ => (conj_mem_iff (ν.index_dvd deg ν.field_le)).2 h⟩
  obtain ⟨Z, M, e⟩ : ∃ (Z : Flow) (M : Cover Θ Z), M.field = ν.field := by
    obtain ⟨M, mem, -⟩ := ν.cover.exists_quotient (Flow.toQuotient _ (fixingSubgroupOfFlow ν.cover ν.field ⊓ Flow.ker _)
      ((isClosed_fixingSubgroupOfFlow ..).inter (Flow.isCompact_ker _).isClosed) inf_le_right)
    refine ⟨_, M, ?_⟩
    ext
    simp only [mem, ν.field_apply, Flow.toQuotient_eq_one, Subgroup.mem_inf, ν.mem_fixingSubgroupOfFlow_cover, Flow.mem_ker]; grind
  have one z (m : z ∈ fixingSubgroupOfFlow M ν.field) : Z.phase z = 1 := M.faithful _ (Z.pos_phase z) fun _ _ X k => m _ X (e.le k) k
  have := ν.finiteIndex deg e.ge
  refine ⟨Z, M, .of_injective (fun g => (g.1 : Z ⧸ fixingSubgroupOfFlow M ν.field)) fun g h k => Subtype.ext ?_, e, one⟩
  simpa [phase_eq g.2, phase_eq h.2, inv_mul_eq_one] using one _ (QuotientGroup.eq.1 k)

end

variable (M) in
def Swapped (p : Nat.Primes) (v w : L.Place) : Prop := ∀ ⦃𝔭 𝔮⦄, 𝔭 ≠ 𝔮 → (p, v) ∈ selecting Θ.primes div 𝔭 → (p, w) ∈ selecting Θ.primes div 𝔮 →
  ∀ ⦃u u'⦄, Frob M (p, v) u → Frob M (p, w) u' → ∃ γ ∉ fixingSubgroupOfFlow M ν.field, γ * u * γ⁻¹ = u'

variable (two : Module.finrank ℚ F = 2) (lie : Z.Lie)
include le two lie

theorem exists_exceptions (ℓ : ℝ) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∃ B, (∀ᶠ P in atTop, window Θ.primes ℓ P B ≤ ε) ∧ ∀ p v w, (p, v) ∉ B → (p, w) ∉ B → ν.Swapped M p v w := by
  classical
  obtain ⟨η, -, pos, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos e.ne')
  replace pos := ENNReal.ofReal_pos.1 pos
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt ((|ℓ| + 3) / η) one_lt_two
  obtain ⟨κ, T, near, inner, normal, oT, index, outer⟩ := exists_kummer ν.i two (fun h => by
    obtain ⟨𝔭, prime, far⟩ := Square.exists_primes F
    have large : Tendsto 𝔭 atTop (comap (fun 𝔭 => Ideles.pos (Ideles.primeClass 𝔭)) atTop) := tendsto_comap_iff.2 ((tendsto_comap (f := Ideles.pos)).comp far)
    obtain ⟨k, no⟩ := ((large.mono_right ((comap_mono atTop_le_cofinite).trans (comap_cofinite_le _))).eventually <|
      (eventually_primesAbove (Q := fun 𝔭 => ¬(pnorm 𝔭).Prime)).1 <| (h.and (exists_other ν.factors two)).mono fun p ⟨a, b⟩ 𝔭 m k => by
        have d := congrArg Subtype.val (prime_unique (mem_primesAbove_of_eq (p := ⟨_, k⟩) rfl) m)
        exact (b 𝔭 d).elim fun 𝔮 c => a ⟨𝔭, 𝔮, c.1, d, c.2⟩).exists
    exact no (prime k)) n
  obtain ⟨E, _, _, sub⟩ := GalQ.exists_field near
  have oE := E.fixingSubgroup_isOpen.mem_nhds (one_mem _)
  have same {σ τ} : σ⁻¹ * τ ∈ E.fixingSubgroup ↔ GalQ.res E σ = GalQ.res E τ := by rw [← GalQ.res_eq_one, map_mul, map_inv, inv_mul_eq_one]
  have bits {σ τ} (h : GalQ.res E σ = GalQ.res E τ) : κ τ = κ σ := by simpa using sub (same.2 h) σ
  obtain ⟨Z', N, f, g, r, s, fix⟩ := ν.exists_adjoin two.dvd le
  let gal := (Flow.snd GalQ).comp g
  have onto : Function.Surjective gal := .comp (g := Flow.snd GalQ) (fun σ => ⟨_, Flow.snd_inr σ⟩) s.surjective
  have ⟨V, oV, small⟩ := lie
  obtain ⟨Z₁, M₁, h, lie₁, t, ker, -⟩ := exists_lie_sub N (inter_mem ((map_continuous f).tendsto' 1 1 (map_one _) oV)
    ((map_continuous gal).tendsto' 1 1 (map_one _) (inter_mem oE (oT.mem_nhds T.one_mem))))
  obtain ⟨Fr, conj, share⟩ := exists_share M₁ lie₁
  have kT : h.1.1.ker ≤ T.comap gal.1 := fun z m => (ker z m).2.2
  have nT := (normal.comap gal.1).map h.1.1 h.surjective
  replace share := share _ nT (h.isOpenMap _ (oT.preimage (map_continuous gal))) _ (abs_nonneg ℓ)
  rw [Subgroup.index_map_eq _ h.surjective kT, T.index_comap_of_surjective onto, index] at share
  have good := (exists_frob N).and <| (frob_unique M lie).and <| conj.and <| (ν.frob _ oE).and <| (ν.frob_fixes two.dvd le).and <|
    likely_large (eventually_primes_iff.2 (eventually_inertia_subset oE))
  obtain ⟨G, usual, good⟩ := good.exists_mem
  refine ⟨{x | Fr x.1 ∈ (T.comap gal.1).map h.1.1} ∪ Gᶜ, ?_, fun p v w x y 𝔭 𝔮 ne sp sq u₀ w₀ a₀ b₀ => ?_⟩
  · filter_upwards [share, ((most_iff (Q := (· ∈ G))).2 (most_le_likely usual) ℓ).eventually_le_const (ENNReal.half_pos e.ne')] with P a b
    refine (measure_union_le ..).trans ((add_le_add (le_trans ?_ lt.le) b).trans (ENNReal.add_halves ε).le)
    rw [div_lt_iff₀ pos] at big
    have a := le_of_mul_le_mul_left (c := η) (a.trans (by push_cast; nlinarith [abs_nonneg ℓ])) (by positivity)
    grw [← ENNReal.ofReal_le_ofReal a, window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le, Finset.sum_filter]
    refine (Finset.sum_le_sum fun p _ => ?_).trans (Finset.sum_le_sum_of_subset fun p m => mem_primesIn.2
      ((mem_primesIn.1 m).imp_right (·.trans_le (by linarith [le_abs_self ℓ]))))
    simp only [Set.mem_ofPred_eq]; split_ifs with k <;> simp only [k] <;> simp
  obtain ⟨⟨u, a⟩, eu, cu, fu, split, inert⟩ := good _ (not_not.1 (not_or.1 x).2)
  obtain ⟨⟨u', b⟩, ew, cw, fw, -⟩ := good _ (not_not.1 (not_or.1 y).2)
  obtain rfl := eu _ _ a₀ (a.map r)
  obtain rfl := ew _ _ b₀ (b.map r)
  obtain ⟨γ, k⟩ := h.surjective.exists.1 (isConj_iff.1 ((cu (h u) (a.map t)).symm.trans (cw (h u') (b.map t))))
  replace k : h ((γ * u * γ⁻¹)⁻¹ * u') = 1 := by simp only [map_mul, map_inv, k, inv_mul_cancel]
  refine ⟨f γ, fun m => x (.inl ?_), ?_⟩
  ·
    obtain ⟨σ, fσ, nσ⟩ := fu 𝔭 sp.2
    obtain ⟨τ, fτ, nτ⟩ := fw 𝔮 sq.2
    obtain ⟨c, out, swap⟩ := fσ.exists_conj fτ sp.2.mem sq.2.mem ne
    have mu : gal u ∈ fixing ν.i := (fix u).1 ((split _ a₀).2 ⟨𝔭, sp⟩)
    have : gal u ∈ T := ((outer c out).2 _).2 ⟨mu, calc
      _ = κ (gal u') := bits (by
        simpa only [map_mul, show _ = GalQ.res E (gal u) from same.1 (nσ _ (a.map s)), show _ = GalQ.res E (gal u') from same.1 (nτ _ (b.map s))]
          using (same.1 (inert swap)).symm)
      _ = κ (gal γ * gal u * (gal γ)⁻¹) := bits (same.1 (by simpa only [map_mul, map_inv] using! (ker _ k).2.1))
      _ = _ := inner _ ((fix γ).1 m) _ mu⟩
    obtain ⟨d, eq⟩ := isConj_iff.1 (cu (h u) (a.map t)).symm
    exact show Fr _ ∈ Subgroup.map _ _ from eq ▸ nT.conj_mem _ ⟨u, this, rfl⟩ d
  · have : f _ = 1 := (small (h.1.1.ker.map f.1) fun _ ⟨z, m, e⟩ => e ▸ (ker z m).1).le ⟨_, k, rfl⟩
    simpa only [map_mul, map_inv, inv_mul_eq_one] using this

theorem most_pairs (ℓ) : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, .ofReal (Real.log p / p) *
    (placesOver Θ.primes p).prod (placesOver Θ.primes p) {y | ¬ν.Swapped M p y.1 y.2}) atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε e => by
  obtain ⟨B, small, h⟩ := ν.exists_exceptions le two lie ℓ (ENNReal.half_pos e.ne')
  refine small.mono fun P l => le_trans ?_ ((add_le_add l l).trans (ENNReal.add_halves ε).le)
  simp only [window_apply, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl <| le_trans (measure_mono fun y n => ?_)
    ((measure_union_le ({v | (p, v) ∈ B} ×ˢ Set.univ) (Set.univ ×ˢ {v | (p, v) ∈ B})).trans (by simp))
  by_contra k; simp at k; exact n (h p _ _ k.1 k.2)

theorem most_partner {Q : PrimePlace L → Prop} (q : ∀ᶠ x in most Θ.primes, Q x) : ∀ᶠ x in most Θ.primes, ∀ 𝔭, x ∈ selecting Θ.primes div 𝔭 →
    ∃ w 𝔮, 𝔭 ≠ 𝔮 ∧ (x.1, w) ∈ selecting Θ.primes div 𝔮 ∧ Q (x.1, w) ∧ ν.Swapped M x.1 x.2 w := most_iff.1 fun ℓ => ENNReal.tendsto_nhds_zero.2 fun ε e => by
  have pos := ENNReal.half_pos (ENNReal.half_pos e.ne').ne'
  obtain ⟨B, small, h⟩ := ν.exists_exceptions le two lie ℓ pos
  filter_upwards [small, (most_iff.2 q ℓ).eventually_le_const pos, eventually_primesIn ((exists_other ν.factors two).and ν.factors.placesOver_selects) ℓ] with P a b big
  have l := (measure_union_le ..).trans ((add_le_add a b).trans (ENNReal.add_halves _).le)
  refine le_trans ?_ ((add_le_add l l).trans (ENNReal.add_halves ε).le)
  simp only [window_apply, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun p m => mul_le_mul' le_rfl ?_
  by_cases! k : 1 / 2 ≤ placesOver Θ.primes p {v | (p, v) ∈ B ∪ {x | ¬Q x}}
  · exact prob_le_one.trans ((ENNReal.add_halves 1).ge.trans (add_le_add k k))
  refine le_add_right (measure_mono fun v n => .inl (by_contra fun z => n fun 𝔭 s => ?_))
  obtain ⟨𝔮, ne, d⟩ := (big p m).1 𝔭 s.1
  obtain ⟨w, sel, o⟩ := Set.not_subset.1 fun sub => k.not_ge (le_of_eq_of_le
    (by simp [(big p m).2 𝔮 (mem_primesAbove_of_eq d), d, Real.logb_self_eq_one (Nat.one_lt_cast.2 p.2.one_lt), two, ENNReal.ofReal_inv_of_pos])
    (measure_mono (s := {v | Selects Θ.primes div p v 𝔮}) sub))
  exact ⟨w, 𝔮, ne, ⟨d, sel⟩, not_not.1 (not_or.1 o).2, h p v w z (not_or.1 o).1⟩

end Numbers
end Maass.Legs.ReciprocityClassField.ClassField
