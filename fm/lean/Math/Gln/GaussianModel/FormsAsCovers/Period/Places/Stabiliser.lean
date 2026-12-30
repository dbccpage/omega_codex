import Gln.GaussianModel.FormsAsCovers.Period.Places.Transfer
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main

namespace FormsAsCovers.Period.Fast
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub LanglandsGroupTheory Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (Factors Selects primesAbove eventually_primesAbove)
open LanglandsGroupTheory.Primes (placesOf)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  {Λ : Labels N F} {div : Place F → L.Div} {g : Z} (f : Factors Θ.primes div)
include f

theorem eventually_meets {Q : PrimePlace L → Prop} (q : ∀ᶠ x in likely Θ.primes, Q x) : ∀ᶠ p in cofinite, ∀ 𝔭 ∈ primesAbove F p, ∀ S,
    placesOf (order (div 𝔭)) {v | Selects Θ.primes div p v 𝔭 ∧ Q (p, v)} ≤ placesOf (order (div 𝔭)) S → ∃ v ∈ S, Selects Θ.primes div p v 𝔭 ∧ Q (p, v) := by
  have d := Module.finrank_pos (R := ℚ) (M := F)
  have t := likely_iff.1 q
  filter_upwards [f.ae_selects_iff, f.placesOver_selects, (t.add t).eventually_lt_const (u := .ofReal (1 / Module.finrank ℚ F)) (by simpa)]
    with p ae all small 𝔭 m S l
  have one := (Maass.Legs.logb_pnorm_mem m).1
  have s := Maass.Legs.measurableSet_selects (D := Θ.primes) (div := div) (p := p) (𝔭 := 𝔭)
  have e : (placesOver Θ.primes p).restrict {v | Selects Θ.primes div p v 𝔭} = ENNReal.ofReal (Real.logb p (pnorm 𝔭)) • placesOf (order (div 𝔭)) := by
    rw [placesOver, restrict_withDensity s, ← withDensity_indicator s, placesOf, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (ae.mono fun v h => ?_)
    by_cases k : Selects Θ.primes div p v 𝔭
    · simp [k, k.order_eq, ENNReal.ofReal_mul (zero_le_one.trans one)]
    · simp [k, not_lt.1 (mt (h.1 𝔭 m) k)]
  replace l := mul_le_mul_right l (.ofReal (Real.logb p (pnorm 𝔭)))
  simp only [← smul_eq_mul, ← Measure.smul_apply, ← e, Measure.restrict_apply' s] at l
  by_contra! no
  refine small.not_ge (le_trans (by rw [all 𝔭 m]; gcongr) ((measure_le_inter_add_sdiff _ {v | Selects Θ.primes div p v 𝔭} {v | Q (p, v)}).trans
    (add_le_add ((measure_mono ?_).trans (l.trans (measure_mono fun v h => no v h.1 h.2))) (measure_mono fun _ => And.right))))
  exact fun _ h => ⟨h, h.1⟩

variable [Integers.Large L] (true : Λ.IsTrue div) (normal : Λ.group.Normal) (e : Z.pos g = 0)
  (h : ∀ 𝔭, ∀ t > (0 : ℝ), ∀ ε > 0, ∃ x, Graph.Base.HasZeros ε (t • div 𝔭) x ∧ N.field x.1.graph ∧ N.act g x.1.graph = x.1.graph)
include true normal e h

theorem act_conj {X : L.Sub Unit} (x : N.field X) (fix : ∀ k : Λ.group, Z.pos k = 0 → Λ.cls k = 1 → N.act k X = X) (t : Λ.group) :
    N.act (t * g * t.1⁻¹) X = N.act g X := by
  let φ (u : Λ.group) := N.act (u * g * u.1⁻¹) X
  let γ : Λ.group →ₜ* Λ.group := ⟨(MulAut.conjNormal g).toMonoidHom, continuous_induced_rng.2 (show Continuous fun u : Λ.group => g * u * g⁻¹ by fun_prop)⟩
  have coe u : (γ u).1 = g * u * g⁻¹ := rfl
  have same {u w : Λ.group} (p : Z.pos u = Z.pos w) (c : Λ.cls u = Λ.cls w) : N.act u X = N.act w X := by
    simpa [x] using congrArg (N.act w ·) (fix (u * w⁻¹) (by simp [p]) (by simp [c]))
  have dep {u w} (c : Λ.cls u / Λ.cls (γ u) = Λ.cls w / Λ.cls (γ w)) : φ u = φ w := by
    simpa [φ, x, coe, mul_assoc] using congrArg (N.act g ·)
      (same (u := u * (γ u)⁻¹) (w := w * (γ w)⁻¹) (by simp [coe]) (by simpa only [map_mul, map_inv, div_eq_mul_inv] using c))
  by_contra ne
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt (dist_pos.2 ne) 2
  have far : ∀ᶠ p in cofinite, ∀ u : Λ.group, IsFrobenius N p u → η ≤ dist (φ u) (φ t) := by
    filter_upwards [Λ.eventually_prime, eventually_primesAbove.2 (Λ.eventually_conj (Λ.cls / Λ.cls.comp γ) lie_ideleClasses),
      eventually_meets f (N.exists_period.and (true.and ((N.unramified (N.act.mem _ x) (N.act.mem g x)).eventually_const_lt lt)))] with p prime conj meet u fr
    obtain ⟨𝔭, m, deg, w, eq, fr⟩ := prime u fr
    obtain rfl : u = w := Subtype.ext (by rw [eq, Nat.dvd_one.1 ((deg 1).1 (by simp)), pow_one])
    have per {v} (s : Selects Θ.primes div p v 𝔭) (a : ∃ θ ∈ N.act.periods v, Z.pos θ = Real.log p)
        (b : ∀ θ ∈ N.act.periods v, Z.pos θ = Real.log p → ∃ w : Λ.group, w = θ ^ primeDegree 𝔭 ∧ Λ.IsFrob 𝔭 w) :
        ∃ w : Λ.group, w.1 ∈ (Maass.Legs.CoverPoint.place N v).periods ∧ N.act u X = N.act w X ∧ φ w = φ u := by
      obtain ⟨θ, a, z⟩ := a
      obtain ⟨w, eq, fw⟩ := b θ a z
      obtain ⟨c, k⟩ := conj 𝔭 m u w fr fw
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at k
      exact ⟨w, eq ▸ pow_mem a _, same (fr.pos.trans fw.pos.symm) (fr.cls.trans fw.cls.symm), dep k⟩
    obtain ⟨v, near, s, a, b, apart⟩ := meet 𝔭 m _ <| le_trans (measure_mono fun v ⟨s, a, b, _⟩ =>
      have ⟨w, a, eq, _⟩ := per s a (b 𝔭 s); dist_le_zero.2 (eq ▸ (a _ X x).symm)) (places_le (f.nonneg 𝔭) e (h 𝔭) x (N.act.mem u.1 x) pos)
    obtain ⟨w, a, eq, k⟩ := per s a (b 𝔭 s)
    have value : val v (N.act w.1⁻¹ (N.act (w * g) X)) = val v _ := inv_mem a _ _ (N.act.mem _ x)
    rw [mem_ofPred_eq, eq, N.act.apply_apply _ _ x, ← value, N.act.apply_apply _ _ x] at near
    rw [← k]
    linarith [(val v).dist_le (φ w) (φ t), dist_triangle (val v (N.act g X)) (val v (φ w)) (val v (φ t)), dist_comm (val v (N.act g X)) (val v (φ t))]
  obtain ⟨k, y, near, l⟩ := (dense_in_subgroup Λ.isOpen far
    (Metric.tendsto_nhds.1 ((show Continuous φ from (N.act.continuous x).comp (by fun_prop)).tendsto t) η pos)).exists
  refine l.not_gt (lt_of_eq_of_lt (congrArg (fun z => dist (N.act z X) (φ t)) ?_) near)
  simp only [Subgroup.coe_mul, Subgroup.coe_pow]
  rw [mul_assoc y.1, (Commute.pow_left (Z.real_comm 1 g) k).eq]; group

theorem cls_conj (t : Λ.group) : Takes Λ.cls (g * t * g⁻¹) (Λ.cls t) := by
  obtain ⟨k, one, eq⟩ : ∃ k : Λ.group, Λ.cls k = 1 ∧ k = t * g * t.1⁻¹ * g⁻¹ := by
    have := T2Space.of_injective_continuous (injective_toClassFlow (E := F)) toClassFlow.2
    refine (N.galExt.facts (rich Θ.constants_le)).subgroup (H := (Λ.cls.ker.map Λ.group.subtype).subgroupOf Z.ker) (g := ⟨t * g * t.1⁻¹ * g⁻¹, by simp⟩)
      (((Λ.group.isClosed_of_isOpen Λ.isOpen).isClosedMap_subtype_val _ (isClosed_eq Λ.cls.2 continuous_const)).preimage continuous_subtype_val)
      fun ι _ X x fix => ?_
    cases isEmpty_or_nonempty ι
    · ext y; simp [Subsingleton.elim y 0]
    obtain ⟨S, s, a⟩ := exists_on (N.act (t * g * t.1⁻¹) X)
    obtain ⟨T, s', b⟩ := exists_on (N.act g X)
    obtain ⟨Φ, p, bdl, zero, off⟩ := exists_fresh_packing L ι (s.union s')
    have n : Neutral Φ := ⟨bdl, zero⟩
    have c := N.act.constants_le n
    have act z : N.act z (pack Φ X) = pack Φ (N.act z X) := by
      rw [pack, PHom.map_map _ _ (N.field.inf c (N.field.comap x)), PHom.map_inf _ c (N.field.comap x), PHom.map_comap _ _ x, N.act.const z n, pack]
    have := act_conj f true normal e h (X := pack Φ X) (N.field.pack c x) (fun k z one => (act k).trans (congrArg _ (fix ⟨k, z⟩ ⟨k, one, rfl⟩))) t
    rw [act, act] at this
    replace this : N.act (t * g * t.1⁻¹) X = N.act g X := by
      simpa [this, Nat.card_pos.ne'] using (p.dist_pack ⟨_, On.mono a subset_union_left, off⟩ ⟨_, On.mono b subset_union_right, off⟩).symm
    change N.act (_ * g⁻¹) X = X
    rw [N.act.mul_apply _ _ x, this, N.act.apply_apply _ _ x, mul_inv_cancel, N.act.one_apply x]
  exact ⟨k⁻¹ * t, by simp [eq, mul_assoc], by simp [one]⟩

theorem mem_group : g ∈ Λ.group :=
  (dense_in_subgroup (N := N) Λ.isOpen (Q := fun _ => g ∈ Λ.group) (Λ.eventually_good.mono fun _ good u fr =>
    have ⟨_, _, n⟩ := good.prime fr
    have ⟨t, a, b⟩ := n.takes
    (good.mem_iff fr u.2 n).2 ⟨fun k => (iff_of_true (pow_mem (normal.conj_mem _ u.2 g) k) (pow_mem u.2 k)).trans (n.mem_iff k),
      by rw [conj_pow, ← a, ← b]; exact cls_conj f true normal e h t⟩) (z := 1) univ_mem).exists.elim fun _ ⟨_, _, h⟩ => h

end FormsAsCovers.Period.Fast
