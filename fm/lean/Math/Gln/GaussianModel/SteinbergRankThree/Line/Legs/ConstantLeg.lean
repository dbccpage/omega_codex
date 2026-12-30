import Gln.GaussianModel.SteinbergRankThree.Line.Legs.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.Legs.Restriction
import Gln.GaussianModel.SteinbergRankThree.Line.Legs.Periods
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Main

noncomputable section
namespace SteinbergRankThree.Line.Frozen
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Rules Set Maass Maass.Legs Maass.Legs.Frozen

theorem dichotomy {F : Type} [Field F] [NumberField F] {v : Ideles.Place F} {L L' k : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [World L']
    [Tensor k] [Complete k] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {A : SteinbergRankThree.Artin Z F} {ι : Type} {V : ι → Cl F → L.Sub Unit}
    {𝒱 : Ultrafilter ℕ} {π : ℕ → Cl F} {ψ : PartialFieldEmb N.field L'} {hat : Point (FieldUltrapower 𝒱 L') k} {emb : PartialFieldEmb N.field k} {R : Set Site} (inert : IsInert N A v)
    (low : ∀ ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄, N.field X → (lower ψ hat fun _ => X) = emb X) (late : (𝒱 : Filter ℕ) ≤ atTop)
    (fine : Tendsto π atTop (fine F)) (count : R.Countable) (hV : ∀ i c, On R (V i c) ∧ N.field (V i c))
    (units : ∀ x : (v.adicCompletion F)ˣ, ‖x.1‖ = 1 → ∀ i c, V i (c * Ideles.atFin v x) = V i c) (two : TwoLegs N A.rel 𝒱 π V) :
    (∀ i, ∃ X, N.field X ∧ ∀ z c, (z, c) ∈ A.rel → lower ψ hat (fun m => N.act z (V i (c⁻¹ * π m))) = emb (N.act z X)) ∨
      ∃ t : Cl F, (∀ x, t ≠ Ideles.atFin v x) ∧ ∀ Φ, IsFormula Φ → Tendsto (fun c =>
        rk (Φ fun i => lower ψ hat fun m => V i (c * t * π m)) - rk (Φ fun i => lower ψ hat fun m => V i (c * π m))) (Maass.Legs.fine F) (𝓝 0) := by
  obtain ⟨ℓ, U, hℓ, normal, le, norm, split⟩ := inert
  choose lift rel using A.surjective
  have far : Tendsto lift (Maass.Legs.fine F) (far Z) := tendsto_far.2 (by simp only [A.pos_eq (rel _)]; exact tendsto_comap)
  have : (Maass.Legs.fine F).NeBot := NeBot.comap_of_surj inferInstance fun t =>
    (A.mem_group.1 (real_mem A.isOpen_group t)).imp fun _ r => A.pos_eq r ▸ Z.pos_real t
  obtain ⟨ξ, leg⟩ : ∃ ξ : CoverPoint N k, ∀ {α : Type} [Finite α] (X : L.Sub α), ξ X = lower ψ hat fun m => N.act (lift (π m)) X := ⟨leg ψ hat low _, fun _ => rfl⟩
  have const ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄ (n : Neutral X) : ξ X = emb X := by simp only [leg, N.act.const _ n, low (N.act.constants_le n)]
  have near {T} (t : Set.Countable T) I {ε} (e : 0 < ε) := two_legs two (fun _ => rel _) (far.comp (fine.mono_left late)) const (@low Unit _) leg (count.union t)
    (fun i c => On.inl (hV i c).1) (fun i c => (hV i c).2) I e
  set θ := fun c i => lower ψ hat fun m => V i (c * π m)
  have on {T} c i : On (R ∪ T) (θ c i) := on_lower (fun _ => (hV ..).2) fun _ => On.inl (hV ..).1
  have high {T} (t : Set.Countable T) (I : Finset ι) {ε} (e : 0 < ε) : ∃ K, N.field K ∧ rk K < 1 ∧ On (R ∪ T)ᶜ K ∧ ∀ i ∈ I, ∃ Y, ∀ z c, (z, c) ∈ A.rel →
      dist (Y ⊔ ξ (N.act z K)) (θ c i ⊔ ξ (N.act z K)) ≤ ε * (1 - rk K) := (near t I e).imp fun K ⟨m, l, o, _, h⟩ => ⟨m, l, o, fun i n =>
    (h i n).elim fun S h => ⟨emb (N.act 1 S), fun z c r => by
      simpa only [N.act.one_apply (hV ..).2] using h.2 1 z c fun m => by simpa using A.rel.mul_mem r (rel (π m))⟩⟩
  have rank {K : L.Sub Unit} (m : N.field K) z : rk (ξ (N.act z K)) = rk K := (moved ξ z).rk_eq m
  refine or_iff_not_imp_right.2 fun stuck i => ?_
  have fixed {u t} (p : u ∈ ξ.periods) (r : (u, t) ∈ A.rel) (Φ : (ι → k.Sub Unit) → k.Sub Unit) :
      Tendsto (fun c => rk (Φ (θ (c * t))) - rk (Φ (θ c))) (Maass.Legs.fine F) (𝓝 0) := by
    suffices h : ∀ c, θ (c * t) = θ c by simpa [h] using tendsto_const_nhds
    refine fun c => funext fun i => eq_of_forall_dist_le fun ε e => ?_
    obtain ⟨K, m, l, o, h⟩ := high countable_empty {i} (half_pos e)
    obtain ⟨Y, h⟩ := h i (by simp)
    have := (dist_triangle_left ..).trans (add_le_add (p _ _ (N.act.mem (lift c) m) ▸ N.act.mul_apply (lift c) u m ▸ h _ _ (A.rel.mul_mem (rel c) r)) (h _ _ (rel c)))
    have ind d : Indep (θ d i) (ξ (N.act (lift c) K)) := On.indep_compl (on d i) ((moved ξ _).on m o)
    have e := dist_sup_pow (ind (c * t)) (ind c)
    rw [pow_unit, rank m] at e
    rw [e] at this; nlinarith
  have atV {t : Cl F} h : ∃ x, t = Ideles.atFin v x := by_contra fun n => stuck ⟨t, not_exists.1 n, h⟩
  have dvd {t : Cl F} h : ∃ m : ℤ, Ideles.pos t = m * (A.group.relIndex U * Real.log ℓ) :=
    (atV (t := t) h).elim fun x e => by simpa [← e, norm] using exists_pos_atFin x
  have prime {t p} {n : ℕ} (q : Nat.Prime p) (z : n ≠ 0) (e : Ideles.pos t = n * Real.log p) h : p = ℓ :=
    (dvd (t := t) h).elim fun m d => prime_eq (m := m * A.group.relIndex U) q hℓ z (by simp [← e, d, mul_assoc])
  have length {u p} (q : Nat.Prime p) (m : u ∈ ξ.periods) (e : Z.pos u = Real.log p) : p = ℓ := by
    obtain ⟨n, z, g⟩ := exists_pow_mem A.isOpen_group u
    obtain ⟨t, r⟩ := A.mem_group.1 g
    exact prime q z (by simp [← A.pos_eq r, e]) fun Φ _ => fixed (pow_mem m n) r Φ
  obtain ⟨q, lt, hq⟩ := Nat.exists_infinite_primes (ℓ + 1)
  obtain free | ⟨l, len⟩ | all := length_cases ξ.isClosed_periods
  ·
    obtain ⟨t, r⟩ := A.mem_group.1 (real_mem A.isOpen_group (Real.log q))
    refine (Nat.ne_of_gt lt (prime (t := t) hq one_ne_zero (by simp [← A.pos_eq r]) fun Φ f => ?_)).elim
    suffices h : ∃ r, Tendsto (fun c => rk (Φ (θ c))) (Maass.Legs.fine F) (𝓝 r) from h.elim fun r h =>
      sub_self r ▸ (h.comp (f := (· * t)) (tendsto_comap_iff.2 ((tendsto_atTop_add_const_right _ (Ideles.pos t) tendsto_comap).congr (by simp)))).sub h
    obtain ⟨I, T, C, t, h⟩ := formula_near f (moved ξ)
    obtain ⟨oΦ, h⟩ := h (R ∪ T) subset_union_right
    refine Maass.exists_tendsto_of_near fun ε e => ?_
    obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (C + 1 : ℝ)
    obtain ⟨K, m, l, o, k⟩ := high t I p
    choose! Y k using k
    obtain ⟨Ψ, form, h⟩ := h Y K m o
    obtain ⟨r, lim⟩ := exists_limit_forms free form
    have j := sub_pos.2 l
    refine ⟨(r - rk K) / (1 - rk K), (Metric.tendsto_nhds.1 (lim.comp far) _ (mul_pos p j)).mono fun c d => ?_⟩
    have := (abs_rk_sub_le ..).trans (h (lift c) (θ c) _ (on c) fun i n => k i n _ _ (rel c))
    rw [(On.indep_compl (oΦ _ (on c)) ((moved ξ _).on m o)).rk_sup, (moved ξ _).rk_eq m, abs_le] at this
    rw [Real.dist_eq, abs_lt, Function.comp] at d
    rw [Real.dist_eq, sub_div' j.ne', abs_div, abs_of_pos j, div_lt_iff₀ j, abs_lt]
    constructor <;> linarith [mul_lt_mul_of_pos_right small j]
  swap
  · obtain ⟨u, m, e⟩ := all (Real.log q)
    exact (Nat.ne_of_gt lt (length hq m e)).elim
  obtain ⟨p, hp, rfl⟩ := ConstantOrbits.prime ξ len
  obtain rfl : p = ℓ := len.mem.elim fun u h => length hp h.1 h.2
  have inert s (a : s ∈ U) g (m : g ∈ ξ.periods) (z : Z.pos g = 0) : ∃ t, (s * g * s⁻¹, t) ∈ A.rel ∧ ∀ i c, V i (c * t) = V i c := by
    obtain ⟨a, ma, b, per, mb, z, e⟩ := conj_inertia (G := A.group) len (split ξ len) (fun z => by simpa [norm, z] using Ideles.one_lt_pnorm v)
      (fun u m g => (A.mem_group.1 g).elim fun t r => A.pos_eq r ▸ dvd fun Φ _ => fixed m r Φ) a m z
    obtain ⟨c, ra⟩ := A.mem_group.1 ma
    obtain ⟨t, r⟩ := A.mem_group.1 mb
    obtain ⟨x, rfl⟩ := atV fun Φ _ => fixed per r Φ
    exact ⟨_, by simpa [e] using mul_mem (mul_mem ra r) (inv_mem ra),
      units x (Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 x.ne_zero) (by rwa [A.pos_eq r, pos_atFin, neg_eq_zero] at z))⟩
  have approx ε (e : 0 < ε) : ∃ X, N.field X ∧ ∀ z c, (z, c) ∈ A.rel → dist (emb (N.act z X)) (lower ψ hat fun m => N.act z (V i (c⁻¹ * π m))) ≤ ε := by
    obtain ⟨K, m, l, o, inv, h⟩ := near countable_empty {i} (half_pos e)
    obtain ⟨S, s, h⟩ := h i (by simp)
    obtain ⟨Q, n, (eq : ξ Q = _)⟩ := const_of_invariant ξ len (Subgroup.isOpen_mono le A.isOpen_group) normal (fun _ m _ => split ξ len m) m
      fun s a g p z => (inert s a g p z).elim fun t h => inv _ t h.1 (by simp [z]) h.2
    refine (exists_cancelled (Ω' := k) (N.field.sup s (ξ.le n)) (R ∪ ∅) (rk K)).imp fun X x => ⟨x.1, fun z c r => le_of_mul_le_mul_right ?_ (sub_pos.2 l)⟩
    refine (x.2 (emb.comp (N.act z) fun _ _ _ => N.act.mem z) (lower ψ hat fun m => N.act z (V i (c⁻¹ * π m))) _
      (on_lower (fun _ => N.act.mem z (hV ..).2) fun _ => N.act.on z (hV ..).2 (On.inl (hV ..).1)) (ξ.on m o) (ξ.rk_eq m)).trans ?_
    specialize h z 1 c⁻¹ fun m => by simpa [mul_comm c⁻¹] using mul_mem (rel (π m)) (inv_mem r)
    rw [N.act.one_apply m] at h
    rw [PartialFieldEmb.comp_apply, (N.act z).map_sup s (ξ.le n), N.act.const z n, emb.map_sup (N.act.mem z s) (ξ.le n), ← const n, eq]; linarith
  obtain ⟨X, x, eq⟩ := (emb.range_apply (Y := lower ψ hat fun m => N.act 1 (V i (1⁻¹ * π m)))).1 <|
    (emb.range.closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε e => (approx _ (half_pos e)).elim fun X h =>
      ⟨_, ⟨_, N.act.mem 1 h.1, rfl⟩, ((dist_comm ..).trans_le (h.2 1 1 A.rel.one_mem)).trans_lt (half_lt_self e)⟩
  refine ⟨X, x, fun z c r => eq_of_forall_dist_le fun ε e => ?_⟩
  obtain ⟨Y, y, h⟩ := approx _ (half_pos e)
  have := h 1 1 A.rel.one_mem
  rw [← eq, N.act.one_apply y, emb.dist_eq y x, ← (N.act z).dist_eq y x, ← emb.dist_eq (N.act.mem z y) (N.act.mem z x)] at this
  exact (dist_triangle_left ..).trans ((add_le_add (h z c r) this).trans_eq (add_halves ε))

end SteinbergRankThree.Line.Frozen
