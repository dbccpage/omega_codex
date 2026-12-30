import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.Defs
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.CoverDegree
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.InertPrime
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Grand Grand.Conjugates Grand.Far Filter Topology NumberField Finset MeasureTheory
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer IsFrob)
open GaussianFoundations.Integers (Realisation constants PrimePlace)
open Real (exp log)

variable {L L' : Lin} [World L] [Arith L] {n k : ℕ} [HasField n] {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {X : L.Sub ι} {ε : ℝ} {f g : Gal(layer k/ℚ)}
  {N : Integers.Cover (thetaCode L) Z}

variable (n) in
theorem exists_layer : ∃ (k : ℕ) (j : Fld n →+* layer k), (algebraMap _ Qbar).comp j = embeddingInAlgebraicClosure₂ n := by
  obtain ⟨k, mem⟩ := (eventually_all.2 fun a => let ⟨k, m⟩ := Motives.Fields.exists_mem_layer (embeddingInAlgebraicClosure₂ n (Module.finBasis ℚ (Fld n) a))
    (eventually_ge_atTop k).mono fun k l => show embeddingInAlgebraicClosure₂ n (Module.finBasis ℚ (Fld n) a) ∈ layer k from Motives.Fields.layer_mono l m).exists
  refine ⟨k, (embeddingInAlgebraicClosure₂ n).codRestrict (layer k) fun c => ?_, rfl⟩
  rw [← (Module.finBasis ℚ (Fld n)).sum_repr c, map_sum]
  exact sum_mem fun a _ => by rw [Rat.smul_def, map_mul, map_ratCast]; exact mul_mem (by simp) (mem a)

theorem frob_root {p : Nat.Primes} {𝔭} (h : IsFrob p 𝔭 f) (odd : (p : ℕ) ≠ 2) {x : layer k} (e : x * x = -1) : f x = x ↔ (p : ℕ) % 4 = 1 := by
  obtain ⟨x, rfl⟩ : ∃ y : 𝓞 (layer k), y = x := ⟨⟨x, .of_pow two_pos (by rw [sq, e]; exact isIntegral_one.neg)⟩, rfl⟩
  replace e : x * x = -1 := RingOfIntegers.ext e
  have o := p.2.eq_two_or_odd.resolve_left odd
  have no (m : 2 * x ∈ 𝔭.asIdeal) : False := 𝔭.isPrime.one_notMem (by
    convert add_mem h.mem (𝔭.asIdeal.mul_mem_left (((p : ℕ) / 2 : ℕ) * x) m)
    linear_combination (norm := (push_cast; ring1)) congrArg (Nat.cast (R := 𝓞 (layer k))) (show 2 * ((p : ℕ) / 2) + 1 = p by omega) - 2 * (((p : ℕ) / 2 : ℕ) : 𝓞 (layer k)) * e)
  have m := h.sub_mem x
  rw [pow_eq_pow_mod _ (show x ^ 4 = 1 by grind)] at m
  rw [show f x = x ↔ f • x = x from (RingOfIntegers.ext_iff (x := f • x) (y := x)).symm]
  obtain s | s := mul_self_eq_mul_self_iff.1 (show f • x * f • x = x * x by rw [← smul_mul', e]; simp) <;>
    obtain q | q : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := (by omega) <;> rw [s, q] at m
  · simp [s, q]
  · exact (no (by convert m using 1; grind)).elim
  · exact (no (by convert neg_mem m using 1; ring)).elim
  exact iff_of_false (fun t => no (by convert zero_mem 𝔭.asIdeal; grind)) (by omega)

theorem eventually_distAt (z : Conjugates.field L k X) (pos : 0 < ε) : ∀ᶠ p : Nat.Primes in cofinite, ∀ Y, (∀ 𝔭 (f : Gal(layer k/ℚ)), IsFrob p 𝔭 f → conj L f X = Y) →
    ∃ r > (0 : ℝ), distAt (r • (matrices L).splitting.div p) Y (frob L (log (p : ℕ)) X) ≤ ε := by
  let b := Module.finBasis ℚ (layer k)
  obtain ⟨e, near⟩ : ∃ e : FarFormula L _ ι, e.gap (constants L).incl ((point 1 b).model (matrices L)) X < ε / 2 := z _ (half_pos pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (sub_pos.2 near) (4 * Fintype.card e.Slots)
  obtain ⟨h, (h0 : 0 < h), all⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun f => eventually_congruent (matrices L) 1 b f e.toLayout d)).exists
  refine (eventually_all.2 all).mono fun p all Y fix => ?_
  obtain ⟨s, above⟩ := (Ideal.finite_factors (I := .span {((p : ℕ) : 𝓞 (layer k))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at above
  have r : 0 < h * exp 0 * log (p : ℕ) := by have := Integers.log_prime_pos p; positivity
  refine ⟨_, r, le_of_mul_le_mul_left (a := ddeg ((h * exp 0 * log (p : ℕ)) • (matrices L).splitting.div p)) ?_ (by
    rwa [map_smul, (matrices L).splitting.divisorDegree_div, smul_eq_mul, mul_one])⟩
  rw [← (matrices L).splitting.sum_part s above, smul_sum,
    mul_distAt_sum _ _ (fun _ _ => smul_nonneg r.le ((matrices L).splitting.part_nonneg _ _)) fun _ _ _ _ ne => ?_, map_sum, sum_mul]
  · refine sum_le_sum fun 𝔭 mem => ?_
    obtain ⟨f, frob⟩ := exists_isFrob p.2 ((above _).1 mem)
    have c := all f frob 0
    rw [zero_add] at c
    refine mul_le_mul_of_nonneg_left ?_ c.pos.pos.le
    grw [c.distAt_le ((((sameCounts _ 1 b f).trans (FarPoint.sameCounts_scale _ _ _)).symm).trans (FarPoint.sameCounts_scale _ _ _)),
      FarPoint.gap_frob_of_invariant z, FarModel.scale_zero]
    linarith [fix _ f frob ▸ gap_conj 1 b f z e, mul_nonneg (Fintype.card e.Slots).cast_nonneg d.le]
  · beta_reduce; rw [Probe.smul_inf r.le, (matrices L).splitting.part_inf ne, smul_zero]

theorem integral_dist_le_distAt {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] (D : PrimeDivisors Ω Nat.Primes) (p) {r : ℝ} (pos : 0 < r) (X Y : Ω.Sub ι) :
    ∫ v, dist (val v X) (val v Y) ∂Integers.placesOver D p ≤ distAt (r • D.div p) X Y := by
  have := integral_dist_le (smul_div_nonneg pos.le (D.div_nonneg p)) X Y
  rw [map_smul, D.divisorDegree_div, smul_eq_mul, mul_one] at this
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ this) pos
  rw [Integers.integral_placesOver, ← integral_const_mul]
  exact integral_congr_ae ((order_smul (D.div_nonneg p) pos.le).mono fun v e => by simp only [e, mul_assoc])

theorem likely_congruent [World L'] [Sheaves L'] [Places L'] (φ : WeakExt L L') (z : Conjugates.field L k X) {Y : Nat.Primes → L.Sub ι}
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 (f : Gal(layer k/ℚ)), IsFrob p 𝔭 f → conj L f X = Y p) :
    Tendsto (fun x : PrimePlace L' => dist (val x.2 (φ (Y x.1))) (val x.2 (φ (frob L (log (x.1 : ℕ)) X)))) (Integers.likely (φ.primes (thetaCode L).primes)) (𝓝 0) := by
  refine Integers.tendsto_likely (fun p => Integers.integrable_dist_val (φ (Y p)) (φ (frob L (log (p : ℕ)) X)) _) (fun _ => dist_nonneg)
    (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (integral_nonneg fun _ => dist_nonneg), fun ε pos => ?_⟩)
  filter_upwards [eventually_distAt z (half_pos pos), h] with p a b
  obtain ⟨r, r0, l⟩ := a _ b
  refine (integral_dist_le_distAt _ p r0 (φ (Y p)) (φ (frob L (log (p : ℕ)) X))).trans_lt ?_
  rw [φ.primes_div, ← map_smul, φ.distAt_eq, Arith.primes_eq]; exact l.trans_lt (half_lt_self pos)

def Keeps (j : Fld n →+* layer k) (f : Gal(layer k/ℚ)) : Prop := ∀ c, f (j c) = j c

theorem keeps_laws [Graph.IsGauss (Fld n)] (j : Fld n →+* layer k) : (∀ f g, (Keeps j f ↔ Keeps j g) → ∀ c, f (j c) = g (j c)) ∧
    ∀ {p : Nat.Primes} {𝔭 f}, IsFrob p 𝔭 f → (p : ℕ) ≠ 2 → (Keeps j f ↔ Splits n p) := by
  obtain d | _ := Graph.IsGauss.out (Fld n)
  · have all f : Keeps j f := fun c => by
      obtain ⟨q, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Fld n) one_ne_zero).1 d c; simp
    exact ⟨fun f g _ c => (all f c).trans (all g c).symm, fun _ _ => iff_of_true (all _) (.inl d)⟩
  have z := IsCyclotomicExtension.zeta_spec 4 ℚ (Fld n)
  generalize IsCyclotomicExtension.zeta 4 ℚ (Fld n) = i at z
  have d : fdeg n = 2 := (IsCyclotomicExtension.Rat.finrank 4 _).trans (by decide)
  have e : j i * j i = -1 := by simpa [sq] using congrArg j (z.pow (a := 2) (b := 2) (by simp) rfl).eq_neg_one_of_two_right
  have ext (f g : Gal(layer k/ℚ)) (h : f (j i) = g (j i)) c : f (j c) = g (j c) :=
    AlgHom.congr_fun ((z.powerBasis ℚ).algHom_ext (f := f.toAlgHom.comp j.toRatAlgHom) (g := g.toAlgHom.comp j.toRatAlgHom) (by simpa)) c
  have iff f : Keeps j f ↔ f (j i) = j i := ⟨(· i), ext f 1⟩
  have two (f : Gal(layer k/ℚ)) : f (j i) = j i ∨ f (j i) = -j i := mul_self_eq_mul_self_iff.1 (by rw [← map_mul, e]; simp)
  simp only [iff]
  exact ⟨fun f g h => ext f g (by have := two f; have := two g; grind), fun h o => by simp [frob_root h o e, Splits, d]⟩

section
variable {j : Fld n →+* layer k} (e : (algebraMap _ Qbar).comp j = embeddingInAlgebraicClosure₂ n)
include e

theorem le_field : legField L n ≤ Conjugates.field L k := FarPoint.invariants_le_coverField _ fun _ => ⟨_, RingHom.congr_fun e _⟩

theorem keeps_iff : Keeps j f ↔ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), legField L n X → conj L f X = X := by rw [legField, ← e, fixes_iff]; rfl

theorem conj_congr [Graph.IsGauss (Fld n)] (h : Keeps j f ↔ Keeps j g) (m : legField L n X) : conj L f X = conj L g X := by
  rw [← mul_inv_cancel_left g f, conj_mul _ (le_field e m), (keeps_iff e).1 (fun c => by simp [(keeps_laws j).1 f g h]) _ X m]

variable (L) in
theorem exists_witness [Graph.IsGauss (Fld n)] : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι), legField L n X ∧ ∀ f, Keeps j f ↔ conj L f X = X := by
  by_cases! h : ∀ f, Keeps j f
  · exact ⟨Unit, inferInstance, ⊤, Class.top _, fun f => iff_of_true (h f) ((keeps_iff e).1 (h f) _ _ (Class.top _))⟩
  obtain ⟨g, h⟩ := h
  have := (keeps_iff (L := L) e).not.1 h; push Not at this
  obtain ⟨ι, _, X, m, ne⟩ := this
  exact ⟨ι, ‹_›, X, m, fun f => ⟨fun c => (keeps_iff e).1 c _ X m, not_imp_not.1 fun c => by rwa [conj_congr e (iff_of_false c h) m]⟩⟩

theorem act_conj (le : legField L n ≤ N.field) :
    (∀ u, Z.pos u = 0 → ∃ f : Gal(layer k/ℚ), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, legField L n X → N.act u X = conj L f X) ∧
    ∀ (f : Gal(layer k/ℚ)) {ι : Type} [Finite ι] {X : L.Sub ι}, legField L n X → N.field (conj L f X) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := (closedFlow L).isClosure.1
  obtain ⟨a, -, s, x⟩ := N.galExt.exists_onto E ((SitedFieldEmbedding.id L).toPartialFieldEmb N.field) (fun _ _ _ _ => .rfl) (by rintro _ _ _ ⟨X, m, rfl⟩; exact (exists_act_frob N 0).1 m)
  obtain ⟨b, -, t, y⟩ := (Conjugates.galExt L k).exists_onto E ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => .rfl) (by rintro _ _ _ ⟨X, m, rfl⟩; exact coverField_le_closure L _ m)
  have key g {ι : Type} [Finite ι] {X : L.Sub ι} (m : legField L n X) : N.act (a g) X = conj L (b g)⁻¹ X := (x g (le m)).symm.trans (y g (le_field e m))
  refine ⟨fun u z => ?_, fun f _ _ _ m => ?_⟩
  · obtain ⟨g, q⟩ := s ⟨u, Z.mem_ker.2 z⟩; exact ⟨_, fun m => by rw [← key g m, q]⟩
  obtain ⟨g, q⟩ := t f⁻¹
  rw [← inv_inv f, ← q, ← key g m]; exact N.act.mem _ (le m)
end

variable (le : legField L n ≤ N.field)
include le

def fixing : Subgroup Z where
  carrier := {u | Fixes N n u}
  one_mem' _ _ _ m := by rw [N.act.one_apply (le m), Flow.pos_one]; exact ((closedFlow L).zero (legField_le_closure L n m)).symm
  mul_mem' a b _ _ _ m := by
    rw [N.act.mul_apply _ _ (le m), a m, b (legField_frob m _), Flow.pos_mul, add_comm]; exact ((closedFlow L).add _ _ (legField_le_closure L n m)).symm
  inv_mem' {u} a _ _ X m := by
    have c := legField_le_closure L n m
    have : N.act u (frob L (Z.pos u⁻¹) X) = X := (a (legField_frob m _)).trans (((closedFlow L).add _ _ c).symm.trans (by simpa using (closedFlow L).zero c))
    conv_lhs => rw [← this, ← N.act.mul_apply _ _ (le (legField_frob m _)), mul_inv_cancel, N.act.one_apply (le (legField_frob m _))]

theorem mem_fixing {u} : u ∈ fixing le ↔ Fixes N n u := .rfl

theorem exists_fixes (t) : ∃ z ∈ fixing le, Z.pos z = t := by
  obtain ⟨-, z, rfl, h⟩ := exists_act_frob N t
  exact ⟨z, fun _ _ _ m => h (le m), rfl⟩

theorem exists_keeps {j : Fld n →+* layer k} (e : (algebraMap _ Qbar).comp j = embeddingInAlgebraicClosure₂ n) {u} (z : Z.pos u = 0) : ∃ f, (Keeps j f ↔ u ∈ fixing le) ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, legField L n X → N.act u X = conj L f X := ((act_conj e le).1 u z).imp fun f h =>
  ⟨(keeps_iff e).trans (forall₄_congr fun _ _ X m => by rw [h m, z, show frob L 0 X = X from (closedFlow L).zero (legField_le_closure L n m)]), h⟩

variable [Graph.IsGauss (Fld n)]

theorem mul_mem_fixing {u v} (a : u ∉ fixing le) (b : v ∉ fixing le) : u * v⁻¹ ∈ fixing le := by
  obtain ⟨k, j, e⟩ := exists_layer n
  obtain ⟨x, m, p⟩ := exists_fixes le (-Z.pos u); obtain ⟨y, m', q⟩ := exists_fixes le (-Z.pos v)
  obtain ⟨f, s, hf⟩ := exists_keeps le e (u := x * u) (by simp [p]); obtain ⟨g, t, hg⟩ := exists_keeps le e (u := y * v) (by simp [q])
  have : x * u * (y * v)⁻¹ ∈ fixing le := fun _ _ X z => by
    rw [N.act.mul_apply _ _ (le z), hf z, conj_congr e (g := g) (by simp [s, t, mul_mem_cancel_left m, mul_mem_cancel_left m', a, b]) z, ← hg z,
      ← N.act.mul_apply _ _ (le z), mul_inv_cancel, one_mem (fixing le) z]
    simp [p, q]
  rwa [mul_inv_rev, ← mul_assoc, mul_mem_cancel_right (inv_mem m'), mul_assoc, mul_mem_cancel_left m] at this

theorem normal_fixing : (fixing le).Normal := ⟨fun u m g => by
  by_cases h : g ∈ fixing le
  exacts [mul_mem (mul_mem h m) (inv_mem h), mul_mem_fixing le (by rwa [mul_mem_cancel_right m]) h]⟩

theorem isClopen_fixing : IsClopen (fixing le : Set Z) := by
  have c : IsClosed (fixing le : Set Z) := isClosed_of_closure_subset fun u c _ _ X m =>
    closure_minimal (s := (fixing le : Set Z)) (fun _ a => a m)
      (isClosed_eq (N.act.continuous (le m)) (((closedFlow L).continuous (legField_le_closure L n m)).comp Z.continuous_pos)) c
  refine ⟨c, ?_⟩
  by_cases! h : ∀ u, u ∈ fixing le
  · rw [Set.eq_univ_of_forall (s := (fixing le : Set Z)) h]; exact isOpen_univ
  obtain ⟨v, h⟩ := h
  convert c.isOpen_compl.preimage (continuous_mul_const v⁻¹) using 1
  exact Set.ext fun u => ⟨fun m k => h (inv_mem_iff.1 ((mul_mem_cancel_left m).1 k)), not_imp_comm.1 (mul_mem_fixing le · h)⟩

theorem exists_fixing : ∃ S : Subgroup Z, S.Normal ∧ IsClopen (S : Set Z) ∧ (∀ t, ∃ u ∈ S, Z.pos u = t) ∧ ∀ u, u ∈ S ↔ Fixes N n u :=
  ⟨_, normal_fixing le, isClopen_fixing le, exists_fixes le, fun _ => .rfl⟩

theorem likely_fixes [World L'] [Sheaves L'] [Places L'] (R : Realisation N L') : ∀ᶠ x in Integers.likely (R.ext.weak.primes (thetaCode L).primes),
    ∀ u ∈ R.curve.stab x.2, Z.pos u = log (x.1 : ℕ) → (Fixes N n u ↔ Splits n x.1) := by
  obtain ⟨k, j, e⟩ := exists_layer n
  have odd : ∀ᶠ p : Nat.Primes in cofinite, (p : ℕ) ≠ 2 := Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (eventually_cofinite_ne 2)
  have all (p : Nat.Primes) : ∃ f, (p : ℕ) ≠ 2 → (Keeps j f ↔ Splits n p) := by
    obtain ⟨𝔭, m⟩ := Maass.Legs.AutomorphicFormDictionary.exists_over (F := layer k) p.2
    obtain ⟨f, h⟩ := exists_isFrob p.2 m
    exact ⟨f, (keeps_laws j).2 h⟩
  choose F split using all
  obtain ⟨ι, _, X, m, sep⟩ := exists_witness L e
  have t : Tendsto (fun x : PrimePlace L' => dist (val x.2 (R.ext (conj L (F x.1) X))) (val x.2 (R.ext (frob L (log (x.1 : ℕ)) X)))) _ _ :=
    likely_congruent R.ext.weak (le_field e m) (Y := fun p => conj L (F p) X)
      (odd.mono fun p o _ f h => conj_congr e (((keeps_laws j).2 h o).trans (split p o).symm) m)
  have apart (f g : Gal(layer k/ℚ)) (ne : conj L f X ≠ conj L g X) :=
    t.eventually_lt (R.tendsto_dist_val ((act_conj e le).2 f m) ((act_conj e le).2 g m)) (dist_pos.2 ne)
  simp only [← eventually_all] at apart
  filter_upwards [apart, Integers.likely_of_ae (Q := fun x => (x.1 : ℕ) ≠ 2) (odd.mono fun _ o => .of_forall fun _ => o)] with x h o u stab pos
  obtain ⟨z, mem, p⟩ := exists_fixes le (log (x.1 : ℕ))
  obtain ⟨g, s, act⟩ := exists_keeps le e (u := z * u⁻¹) (by simp [p, pos])
  have eq := Motives.GaloisCurveConstruction.stab_val R stab _ _ (N.act.mem (z * u⁻¹) (le m))
  rw [← N.act.mul_apply _ _ (le m), inv_mul_cancel_right, mem m, p, act m] at eq
  have same : conj L (F x.1) X = conj L g X := by_contra fun ne => (h _ _ ne).ne (by rw [eq])
  rw [← mem_fixing le, ← inv_mem_iff, ← mul_mem_cancel_left mem, ← s, sep, ← same, ← sep]
  exact split _ o

end FormsAsCovers.Graph.Base
