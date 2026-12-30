import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Reduction
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.InducedRepresentation

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Rules Set

variable {L k : Lin} [World L] [Tensor k] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {R : Set Site} {ι : Type} {Φ : (ι → k.Sub Unit) → k.Sub Unit}

theorem formula_near (h : IsFormula Φ) (e : Z → CoverPoint N k) : ∃ (I : Finset ι) (T : Set Site) (C : ℕ), T.Countable ∧ ∀ U ⊇ T,
    (∀ θ, (∀ i, On U (θ i)) → On U (Φ θ)) ∧ ∀ (Y : ι → k.Sub Unit) K, N.field K → On Uᶜ K → ∃ Ψ, forms ⊤ e Ψ ∧
      ∀ z θ d, (∀ i, On U (θ i)) → (∀ i ∈ I, dist (Y i ⊔ e z K) (θ i ⊔ e z K) ≤ d) → dist (Ψ z) (Φ θ ⊔ e z K) ≤ C * d := by
  classical
  induction h with
  | const Y =>
    obtain ⟨T, t, o⟩ := exists_on Y
    exact ⟨∅, T, 0, t, fun U l => ⟨fun _ _ => On.mono o l, fun _ K m _ => ⟨_, Families.sup _ (forms_const (Y := Y) trivial) (forms_moved m), by simp⟩⟩⟩
  | var i =>
    exact ⟨{i}, ∅, 1, countable_empty, fun U _ => ⟨fun _ o => o i, fun Y K m _ => ⟨_, Families.sup _ (forms_const (Y := Y i) trivial) (forms_moved m), by simp⟩⟩⟩
  | inf _ _ a b | sup _ _ a b =>
    obtain ⟨I, T, C, t, a⟩ := a; obtain ⟨J, S, D, s, b⟩ := b
    refine ⟨I ∪ J, T ∪ S, C + D, t.union s, fun U l => ?_⟩
    obtain ⟨o, a⟩ := a U (subset_union_left.trans l); obtain ⟨o', b⟩ := b U (subset_union_right.trans l)
    refine ⟨fun θ h => by specialize o θ h; specialize o' θ h; dsimp only; in_class, fun Y K m off => ?_⟩
    obtain ⟨Ψ, f, a⟩ := a Y K m off; obtain ⟨Ψ', f', b⟩ := b Y K m off
    have meet z θ on := inf_sup_pow (On.indep_compl (o θ on) ((e z).on m off)) (On.indep_compl (o' θ on) ((e z).on m off))
    simp only [pow_unit] at meet
    dsimp only; first
    | refine ⟨_, Families.inf _ f f', fun z θ d on h => ?_⟩
      grw [meet z θ on, dist_inf_inf]
    | refine ⟨_, Families.sup _ f f', fun z θ d on h => ?_⟩
      grw [sup_sup_distrib_right, dist_sup_sup]
    rw [Finset.forall_mem_union] at h
    grw [a z θ d on h.1, b z θ d on h.2]; simp [add_mul]

variable [HasCopies L]

theorem exists_limit_forms {ξ : CoverPoint N k} (free : ∀ u ∈ ξ.periods, Z.pos u = 0) {Ψ : Z → k.Sub Unit} (h : forms ⊤ (moved ξ) Ψ) :
    ∃ r, Tendsto (fun z => rk (Ψ z)) (far Z) (𝓝 r) := by
  obtain ⟨κ, _, Y, X, f, -, x, e⟩ := h
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  choose r t using fun Y => exists_limit (x := R.extend ξ) (by rwa [ξ.extend_periods]) (R.alg x) (udiag R.net k Y)
  simp only [translate_apply, R.tr_ext x, R.extend_apply, R.lift_ext ξ (N.act.mem _ x), Emb.excess_hom_eq] at t
  simp only [e, rk_form]
  exact ⟨_, (t _).sub (t _)⟩

instance inst : Frozen where
  out {F _ _ L Ω k _ _ _ _ Θ Z N ℓ} A ι V 𝒱 π _ _ Λ _ _ _ hat emb R low late fine count hV two := by
    choose lift rel using A.surjective
    have far : Tendsto lift (Legs.fine F) (far Z) := tendsto_far.2 (by simp only [A.pos_eq (rel _)]; exact tendsto_comap)
    have : (Legs.fine F).NeBot := NeBot.comap_of_surj inferInstance fun t =>
      (A.mem_group.1 (Frobenius.real_mem_group A t)).imp fun _ r => A.pos_eq r ▸ Z.pos_real t
    obtain ⟨ξ, const, leg⟩ := exists_leg N Λ hat low fun m => lift (π m)
    have near {T} (t : Set.Countable T) I {ε} (e : 0 < ε) := two_legs two (fun _ => rel _) (far.comp (fine.mono_left late)) const (low Unit) leg (count.union t)
      (fun i c => On.inl (hV i c).1) (fun i c => (hV i c).2) I e
    set θ := fun c i => hat (Λ.lim fun m => V i (c * π m))
    have on {T} c i : On (R ∪ T) (θ c i) := hat.on (on_lim Λ fun _ => On.inl (hV ..).1)
    have high {T} (t : Set.Countable T) (I : Finset ι) {ε} (e : 0 < ε) : ∃ K, N.field K ∧ rk K < 1 ∧ On (R ∪ T)ᶜ K ∧ ∀ i ∈ I, ∃ Y, ∀ z c, (z, c) ∈ A.rel →
        dist (Y ⊔ ξ (N.act z K)) (θ c i ⊔ ξ (N.act z K)) ≤ ε * (1 - rk K) := (near t I e).imp fun K ⟨m, l, o, _, h⟩ => ⟨m, l, o, fun i n =>
      (h i n).elim fun S h => ⟨emb (N.act 1 S), fun z c r => by
        simpa only [N.act.one_apply (hV ..).2] using h.2 1 z c fun m => by simpa using A.rel.mul_mem r (rel (π m))⟩⟩
    have rank {K : L.Sub Unit} (m : N.field K) z : rk (ξ (N.act z K)) = rk K := (moved ξ z).rk_eq m
    refine or_iff_not_imp_right.2 fun stuck i => ?_
    have fixed {u t} (p : u ∈ ξ.periods) (r : (u, t) ∈ A.rel) (Φ : (ι → k.Sub Unit) → k.Sub Unit) :
        Tendsto (fun c => rk (Φ (θ (c * t))) - rk (Φ (θ c))) (Legs.fine F) (𝓝 0) := by
      suffices h : ∀ c, θ (c * t) = θ c by simpa [h] using tendsto_const_nhds
      refine fun c => funext fun i => eq_of_forall_dist_le fun ε e => ?_
      obtain ⟨K, m, l, o, h⟩ := high countable_empty {i} (half_pos e)
      obtain ⟨Y, h⟩ := h i (by simp)
      have := (dist_triangle_left ..).trans (add_le_add (p _ _ (N.act.mem (lift c) m) ▸ N.act.mul_apply (lift c) u m ▸ h _ _ (A.rel.mul_mem (rel c) r)) (h _ _ (rel c)))
      have ind d : Indep (θ d i) (ξ (N.act (lift c) K)) := On.indep_compl (on d i) ((moved ξ _).on m o)
      have e := dist_sup_pow (ind (c * t)) (ind c)
      rw [pow_unit, rank m] at e
      rw [e] at this; nlinarith
    have prime {t p} (q : Nat.Prime p) (e : Ideles.pos t = Real.log p) h : False := stuck ⟨t, fun m => by
      have := A.pos_eq (A.ker.2 m)
      rw [Z.pos_one, e] at this; exact (log_prime_pos ⟨p, q⟩).ne this, .inr ⟨p, q, e⟩, h⟩
    have outside {u p} (q : Nat.Prime p) (m : u ∈ ξ.periods) (e : Z.pos u = Real.log p) : u ∉ A.group := fun g =>
      (A.mem_group.1 g).elim fun t r => prime q (A.pos_eq r ▸ e) fun Φ _ => fixed m r Φ
    obtain free | ⟨l, len⟩ | all := length_cases ξ.isClosed_periods
    ·
      obtain ⟨t, r⟩ := A.mem_group.1 (Frobenius.real_mem_group A (Real.log (2 : ℕ)))
      refine (prime (t := t) Nat.prime_two (A.pos_eq r ▸ Z.pos_real _) fun Φ f => ?_).elim
      suffices h : ∃ r, Tendsto (fun c => rk (Φ (θ c))) (Legs.fine F) (𝓝 r) from h.elim fun r h =>
        sub_self r ▸ (h.comp (f := (· * t)) (tendsto_comap_iff.2 ((tendsto_atTop_add_const_right _ (Ideles.pos t) tendsto_comap).congr (by simp)))).sub h
      obtain ⟨I, T, C, t, h⟩ := formula_near f (moved ξ)
      obtain ⟨oΦ, h⟩ := h (R ∪ T) subset_union_right
      refine exists_tendsto_of_near fun ε e => ?_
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
    · obtain ⟨u, m, e⟩ := all (Real.log (2 : ℕ) / 2)
      exact (outside Nat.prime_two (mul_mem m m) (by simp [e]) ((Frobenius.mul_mem_group A).2 .rfl)).elim
    obtain ⟨p, q, rfl⟩ := ConstantOrbits.prime ξ len
    have inside g (m : g ∈ ξ.periods) (z : Z.pos g = 0) : g ∈ A.group := by
      obtain ⟨u, n, e⟩ := len.mem
      simpa [Frobenius.mul_mem_group, outside q n e] using outside q (mul_mem n m) (by simp [e, z])
    have inert g (m : g ∈ ξ.periods) (z : Z.pos g = 0) : (g, 1) ∈ A.rel := by
      obtain ⟨t, r⟩ := A.mem_group.1 (inside g m z)
      simpa using div_mem r (A.ker.2 (not_not.1 fun n => stuck ⟨t, n, .inl (A.pos_eq r ▸ z), fun Φ _ => fixed m r Φ⟩))
    have approx ε (e : 0 < ε) : ∃ X, N.field X ∧ ∀ z c, (z, c) ∈ A.rel → dist (emb (N.act z X)) (hat (Λ.lim fun m => N.act z (V i (c⁻¹ * π m)))) ≤ ε := by
      obtain ⟨K, m, l, o, inv, h⟩ := near countable_empty {i} (half_pos e)
      obtain ⟨S, s, h⟩ := h i (by simp)
      obtain ⟨Q, n, (eq : ξ Q = _)⟩ := const_of_invariant ξ len (Frobenius.isClopen_group A).2 (Subgroup.normal_of_index_eq_two A.index) inside m
        fun s a g p z => inv _ (Frobenius.rel_conj A a (inert g p z))
      refine (exists_cancelled (Ω' := k) (N.field.sup s (ξ.le n)) (R ∪ ∅) (rk K)).imp fun X x => ⟨x.1, fun z c r => le_of_mul_le_mul_right ?_ (sub_pos.2 l)⟩
      refine (x.2 (emb.compPartialFieldEmb (N.act z)) _ _ (hat.on (on_lim Λ fun _ => N.act.on z (hV ..).2 (On.inl (hV ..).1))) (ξ.on m o) (ξ.rk_eq m)).trans ?_
      specialize h z 1 c⁻¹ fun m => by simpa [mul_comm c⁻¹] using mul_mem (rel (π m)) (inv_mem r)
      rw [N.act.one_apply m] at h
      rw [SitedFieldEmbedding.compPartialFieldEmb_apply, (N.act z).map_sup s (ξ.le n), N.act.const z n, Hom.map_sup, ← const n, eq]; linarith
    obtain ⟨X, x, eq⟩ : N.field.image emb (hat (Λ.lim fun m => N.act 1 (V i (1⁻¹ * π m)))) :=
      ((N.field.image emb).closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε e => (approx _ (half_pos e)).elim fun X h =>
        ⟨_, ⟨_, N.act.mem 1 h.1, rfl⟩, ((dist_comm ..).trans_le (h.2 1 1 A.rel.one_mem)).trans_lt (half_lt_self e)⟩
    refine ⟨X, x, fun z c r => eq_of_forall_dist_le fun ε e => ?_⟩
    obtain ⟨Y, y, h⟩ := approx _ (half_pos e)
    have := h 1 1 A.rel.one_mem
    rw [← eq, N.act.one_apply y, emb.dist_eq, ← (N.act z).dist_eq y x, ← emb.dist_eq] at this
    exact (dist_triangle_left ..).trans ((add_le_add (h z c r) this).trans_eq (add_halves ε))

end Maass.Legs.Frozen
