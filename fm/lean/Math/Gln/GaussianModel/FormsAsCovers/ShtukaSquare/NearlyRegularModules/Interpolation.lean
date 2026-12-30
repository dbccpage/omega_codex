import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.WildCommutators
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.AllRanks.Variety.StructureModule

universe u v

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Hall Hall.Pad Set Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open RamanujanBound (SemiLength len)
open scoped ENNReal Pointwise

variable {K F Ω J : Type} [OpField K] [OpField F] [Consts K F] [Fintype J] {U : Ultrafilter Ω} {φ : F →ₒ Power K U} {δ θ ε : ℝ}

theorem exists_knot [Serves K F] (hc : ∀ a, φ (emb K F a) = Power.diag U a) {r : F → Ω → K} (hr : ∀ f, Variety.Rep (r f) (φ f)) {s y : F} {q : Ω → K}
    (hq : Variety.Rep q (φ s)) {A B : Set F} (fA : A.Finite) (fB : B.Finite) {z c Λ : ℝ} {n : ℕ} (z0 : 0 ≤ z) (c0 : 0 ≤ c) (Λ0 : 0 < Λ) (hy : ‖y‖ < θ)
    (near : Rk (span Kᵐᵒᵖ ((s * ·) '' A)) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal z) (few : Rk (span Kᵐᵒᵖ B) (ideal K y) ≤ .ofReal c)
    (many : c + z + n * θ < n * δ) (rich : 1 - δ + (z + n * θ) / Λ ≤ excess K Λ A ∅) :
    ∃ (d : Knot (emb K F).toRingHom δ s) (ω : d.κ → Ω), (∀ i, d.α i ∈ insert 0 A ∧ d.β i ∈ insert 0 B) ∧ (∀ k, d.s₀ k = q (ω k)) ∧
      ∀ k i, d.a k i = r (d.α i) (ω k) ∧ d.b k i = r (d.β i) (ω k) := by
  have := fA.fintype; have := fB.fintype
  have θ0 := (norm_nonneg y).trans hy.le
  let a : A ⊕ B → F := Sum.elim (↑) 0
  let b : A ⊕ B → F := Sum.elim 0 (↑)
  let V i := s * a i - b i
  have hV i : Variety.Rep (fun ω => q ω * r (a i) ω - r (b i) ω) (φ (V i)) := by simpa [V] using (hq.mul (hr _)).sub (hr _)
  obtain ⟨P, l, h⟩ := exists_greedy _ (fun x => (rep_comb (r := fun ω i => q ω * r (a i) ω - r (b i) ω) hc hV x).tendsto)
    (eventually_small (fun f => ⟨_, hr f⟩) hc hV hy) δ n
  set I := P.inf fun ω => (comb K fun i => q ω * r (a i) ω - r (b i) ω).ker with hI
  have mem {x} : x ∈ I ↔ ∀ ω : P, ∑ i, (q ω * r (a i) ω - r (b i) ω) * x i = 0 := by
    simp only [hI, Submodule.mem_finsetInf, Subtype.forall]; rfl
  have fg : I.FG := saturated_iff_fg.1 (Finset.inf_induction (p := Saturated) Rk.closed_top (fun _ h _ => h.inf)
    fun _ _ => Gauge.Closed.comap (saturated_iff_fg.2 Submodule.fg_bot) _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg] at l h
  replace h := h.resolve_right fun h => many.not_ge <| by
    have : Rk ⊤ ((ideal K y).comap (comb K V)) ≤ .ofReal c + .ofReal z := by
      rw [← Rk.range_left, range_comb]
      refine (Rk.mono_left (span_le.2 ?_)).trans ((Rk.sup_left ..).trans_le (add_le_add few near))
      rintro _ ⟨i | i, rfl⟩
      exacts [Submodule.mem_sup_right (subset_span ⟨i, i.2, by simp [V, a, b]⟩), Submodule.mem_sup_left (by simpa [V, a, b] using subset_span i.2)]
    have := h.trans ((Rk.triangle ..).trans (add_le_add this l))
    rwa [← ENNReal.ofReal_add c0 z0, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine ⟨{ κ := P, α := a, β := b, s₀ := (q ·), a := fun ω i => r (a i) ω, b := fun ω i => r (b i) ω, small := ?_, large := ?_ }, (↑),
    by simp +contextual [a, b], fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K V))
    exact ⟨_, (φ.rank_map _).ge.trans (h x m), fun x e => le ⟨x, mem.2 e, rfl⟩⟩
  obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K a))
  have : Rk (span Kᵐᵒᵖ A) (((ideal K y).comap (comb K V)).map (comb K a)) ≤ .ofReal z := by
    rw [show (s * ·) = lmul K s from rfl, ← Submodule.map_span, Rk.map_left, ← Rk.self_inf] at near
    refine le_trans (Rk.anti_right ?_) near
    rintro f ⟨m, k⟩
    obtain ⟨f', m', w, hw, e⟩ := Submodule.mem_sup.1 k
    rw [← Subtype.range_coe (s := A), ← range_comb] at m
    rw [← Subtype.range_coe (s := B), ← range_comb] at m'
    obtain ⟨⟨x, rfl⟩, x', rfl⟩ := And.intro m m'
    refine ⟨Sum.elim x x', mem_of_eq_of_mem (s := (ideal K y : Set F)) ?_ hw, by simp [a]⟩
    rw [eq_sub_of_add_eq' e]; simp [V, a, b, mul_assoc, Finset.mul_sum, sub_eq_add_neg]
  have := excess_le (K := K) (S := A) (T := ∅) (y := comb K a x) (Λ := Λ) (r := (z + n * θ) / Λ) (by positivity) (by
    rw [mul_div_cancel₀ _ Λ0.ne', ENNReal.ofReal_add z0 (by positivity)]
    exact (Rk.anti_right (le.trans le_sup_right)).trans ((Rk.triangle ..).trans (add_le_add this ((Rk.map_le ..).trans l))))
  exact ⟨x, mem.1 m, show _ ≤ ‖comb K a x‖ by linarith⟩

theorem Rk_corner (e : K) {A B : Set F} {y : F} {z : ℝ} (h : Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal z) :
    Rk (span Kᵐᵒᵖ (tens A {emb K F e})) (span Kᵐᵒᵖ (tens B {emb K F e}) ⊔ ideal K (ev y * od (emb K F e))) ≤ .ofReal (‖e‖ * z) := by
  refine (Rk_tens_le (Z := ⊥) (Y := span Kᵐᵒᵖ B ⊔ ideal K y) (r := ‖e‖) (fun x m v n => ?_) (by simp) ?_).trans (by grw [h, ENNReal.ofReal_mul (by simp)])
  · obtain ⟨s, i, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, add_mul, map_mul]
    exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => subset_span (mul_mem_tens m n)) i) ⟨ev t, by rw [← mem_singleton_iff.1 n, (commute_evenEmbedding_oddEmbedding t v).right_comm]⟩
  obtain ⟨f, w⟩ := OpField.regular e
  exact (Rk_span_le_norm (a := f * e) (by rw [smul_eq, MulOpposite.unop_op, ← map_mul, ← mul_assoc, w]; simp)).trans (by grw [rank_mul_le_right])

theorem decides_of_knot [DecidableEq J] {g : J → F} {E : Option J → Option J → K} (units : IsUnits E)
    (d : Knot (emb K F).toRingHom δ (∑ l, g l * emb K F (E none l))) {q : d.κ → J → K} (e : ∀ k, d.s₀ k = ∑ l, q k l * E none l)
    (apart : (g, q) ⫫ (E, d.α, d.β, d.a, d.b)) (p : 0 ≤ δ) {η : ℝ}
    (le : Fintype.card (Option J) * (Fintype.card d.κ * (Fintype.card J * η) + 2 * δ) ≤ ε) : Decides.{u, v} (range q.uncurry) η ε g := by
  intro C _ _ _ Z Y Y' ρ ρ' Q μ ψ cQ wild size near u
  obtain ⟨T, cT, off, on⟩ := apart.symm.exists_countable
  obtain ⟨π, fix, new⟩ : ∃ π : Sym, (∀ t ∈ T, π t = t) ∧ Lies (Q \ T)ᶜ (π • (E, d.α, d.β, d.a, d.b)) := by
    have : Lies (Q \ T)ᶜ (Subtype.val : T → GaussianFoundations.Site) := ⟨T, fun _ m k => k.2 m, cT, fun _ h => funext fun t => h t t.2⟩
    exact (this.exists_copy (cQ.mono Set.sdiff_subset) off).imp fun _ h => ⟨fun t m => congrFun h.1 ⟨t, m⟩, h.2⟩
  replace new := (new.inter (off.image π)).mono (T := Qᶜ) fun t ⟨a, t', b, e⟩ m => a ⟨m, fun m => b (π.injective ((fix t m).trans e.symm) ▸ m)⟩
  simp only [Prod.smul_mk, lies_prod, lies_pi, Pi.smul_apply] at new on off
  obtain ⟨τ, τ', same⟩ : ∃ τ τ', ∀ x : F, bracket τ τ' ψ x = bracket ρ ρ' ψ (π • x) :=
    ⟨ρ.comp (MulSemiringAction.toRingHom Sym F π), ρ'.comp (MulSemiringAction.toRingHom Sym F π), fun _ => rfl⟩
  have zero {x : F} (h : Lies Qᶜ (π • x)) : bracket τ τ' ψ x = 0 := (same x).trans (sub_eq_zero.2 (wild _ h).symm)
  have zero' {x : K} (h : Lies Qᶜ (π • x)) : bracket τ τ' ψ (emb K F x) = 0 := zero (map_smul (emb K F) π x ▸ (emb K F).lies_iff.2 h)
  have bound := d.defect_le τ τ' ψ (fun i => sub_eq_zero.1 (zero (new.2.1 i))) (fun i => sub_eq_zero.1 (zero (new.2.2.1 i)))
    (fun k i => sub_eq_zero.1 (zero' (new.2.2.2.1 k i))) fun k i => sub_eq_zero.1 (zero' (new.2.2.2.2 k i))
  have point k : defect τ τ' ψ ((emb K F).toRingHom (d.s₀ k)) ≤ Fintype.card J • (η * μ) := by
    rw [defect_eq, e, map_sum, map_sum]
    refine (RamanujanBound.rank_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => le_trans ?_ (near _ ⟨(k, l), rfl⟩))
    change RamanujanBound.rank (bracket τ τ' ψ (emb K F _)) ≤ _
    rw [map_mul, bracket_mul, zero' (new.1 ..), Limits.zero_comp, add_zero, same, ((emb K F).lies_iff.2 (on.2 k l)).fixed fix]
    exact RamanujanBound.rank_comp_le_right ..
  have unpack (l : J) : g l = ∑ j, emb K F (E j none) * ((∑ l, g l * emb K F (E none l)) * emb K F (E l j)) := by
    have c l i j : Commute (emb K F (E i j)) (g l) := (Apart.commute ⟨T, on.1 l, (emb K F).lies_iff.2 (off.1 i j)⟩).symm
    simp only [Finset.sum_mul, mul_assoc, ← map_mul, units.mul, apply_ite (emb K F)]
    simp [(c ..).left_comm, ← map_mul, units.mul, ← Finset.mul_sum, ← map_sum, units.sum]
  grw [Finset.sum_le_card_nsmul _ _ _ fun k _ => point k, size, defect_eq] at bound
  have : ∑ l, u l ≫ bracket ρ ρ' ψ (g l) = ∑ j, (∑ l, u l ≫ acting τ (emb K F (E l j))) ≫ bracket τ τ' ψ (∑ l, g l * emb K F (E none l)) ≫
      acting τ' (emb K F (E j none)) := by
    simp only [Preadditive.sum_comp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← (on.1 l).fixed fix, ← same, unpack l, map_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [bracket_mul, bracket_mul, zero' (new.1 ..), zero' (new.1 ..)]; simp [-map_sum]
  grw [this, RamanujanBound.rank_sum_le, Finset.sum_le_card_nsmul _ _ _ fun _ _ => (RamanujanBound.rank_comp_comp_le ..).trans bound]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right le ((add_nonneg (by simp) (by simp)).trans size))
  simp only [nsmul_eq_mul, Finset.card_univ]; ring

variable [HasPoints K F]

theorem exists_decides {g : J → F} {y : F} {A B : Set F} (fA : A.Finite) (fB : B.Finite) {z c Λ : ℝ} {n : ℕ} (z0 : 0 ≤ z) (c0 : 0 ≤ c) (Λ0 : 0 < Λ)
    (δ0 : 0 < δ) (hy : ‖y‖ < θ) (near : Rk (span Kᵐᵒᵖ (tens (range g) A)) (span Kᵐᵒᵖ (od '' B) ⊔ ideal K y) ≤ .ofReal z)
    (few : Rk (span Kᵐᵒᵖ (od '' B)) (span Kᵐᵒᵖ ∅ ⊔ ideal K y) ≤ .ofReal c) (many : c + z + n * θ < n * δ)
    (rich : 1 - (δ - (z + n * θ) / Λ) / Fintype.card (Option J) ≤ excess K Λ A ∅) : ∃ q : Set K, q.Finite ∧ ∃ η > 0, Decides.{u, v} q η (3 * δ) g := by
  classical
  obtain ⟨Ω, U, p, hp⟩ := HasPoints.points (K := K) (F := F)
  obtain ⟨φ, hφ, hc⟩ := hp.exists_hom (.id K)
  have rep {T : Set GaussianFoundations.Site} (cT : T.Countable) (f : F) : ∃ x, Variety.Rep x (φ f) ∧ (Lies Tᶜ f → Lies Tᶜ x) := by
    by_cases o : Lies Tᶜ f
    · obtain ⟨g, e, l⟩ := o.exists_copy cT (hφ f).fst
      exact ⟨_, by simpa only [← map_smul, e] using! (hφ f).smul g, fun _ => l⟩
    exact ⟨_, hφ f, o.elim⟩
  obtain ⟨E, -, units, -⟩ := exists_units (R := K) (ι := Option J) countable_empty
  have e1 : Fintype.card (Option J) * ‖E none none‖ = 1 := by simpa using units.norm_corner (x := 1) (by simp) none
  have e0 : 0 < ‖E none none‖ := pos_of_mul_pos_right (e1 ▸ one_pos) (by positivity)
  let g' l := ev (ev (g l))
  let P := insert 0 (ev '' (od '' A)) ∪ insert 0 (tens (od '' B) {emb K F (E none none)})
  have fB' := finite_tens (fB.image od) (finite_singleton (emb K F (E none none)))
  have : Finite P := ((((fA.image _).image _).insert 0).union (fB'.insert 0)).to_subtype
  have ap {L L' : Type} [OpField L] [OpField L'] (x : L) (y : L') : ev x ⫫ od y := (lies_ev x).apart (lies_range_odd_oddEmbedding y) disjoint_halves
  have ap' (x y : F) : ev (od y) ⫫ ev (ev x) := by
    obtain ⟨π, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even (to_countable {ev x, od y})
    exact congr($(e _ (.inr rfl)) ⫫ $(e _ (.inl rfl))).mpr ((ap x y).symm.smul π)
  obtain ⟨W, cW, off, on⟩ := Apart.exists_countable (x := g') (y := (fun i j => od (E i j), (Subtype.val : P → F))) <| pi_apart.2 fun l =>
    Apart.symm <| .prod (pi_apart.2 fun _ => pi_apart.2 fun _ => (ap ..).symm) <| pi_apart.2 <| by
      rintro ⟨_, (rfl | ⟨_, ⟨_, _, rfl⟩, rfl⟩) | rfl | ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, _, ⟨_, _, rfl⟩, rfl⟩⟩
      exacts [.of_fixed smul_zero, ap' .., .of_fixed smul_zero, (ap' ..).mul (ap ..).symm]
  choose q hq oq using fun l => rep cW (g' l)
  obtain ⟨T, sub, cT, o⟩ := (lies_prod.2 ⟨off, lies_pi.2 fun l => oq l (off.apply l)⟩).exists_countable
  replace on := lies_prod.1 (on.mono (subset_compl_comm.1 sub))
  choose r hr or using rep cT
  obtain ⟨d, ω, mem, es, ea⟩ := exists_knot (θ := ‖E none none‖ * θ) (δ := ‖E none none‖ * δ) (n := n) (y := ev y * od (emb K F (E none none)))
    (s := ∑ l, g' l * emb K F (od (E none l))) hc hr (rep_comb (r := fun ω l => q l ω) hc hq fun l => od (E none l)) ((fA.image od).image ev) fB'
    (mul_nonneg e0.le z0) (mul_nonneg e0.le c0) Λ0 (by rw [(ap ..).rank_mul, mul_comm]; simpa [e0] using hy)
    (le_trans (Rk.mono_left (span_le.2 (by
      rintro _ ⟨_, ⟨_, ⟨a, m, rfl⟩, rfl⟩, rfl⟩
      refine (Finset.sum_mul ..).symm.subst (motive := (· ∈ span _ _)) (sum_mem fun l _ => ?_)
      convert Submodule.smul_mem _ (op (od (E none l))) (subset_span (mul_mem_tens (mul_mem_tens (mem_range_self (f := g) l) m)
        (mem_singleton (emb K F (E none none))))) using 1
      rw [smul_eq, MulOpposite.unop_op, map_oddEmbedding, mul_assoc _ (od _) (od _), ← map_mul, ← map_mul, units.mul, map_mul]
      simpa using ((commute_evenEmbedding_oddEmbedding ..).right_comm _).symm))) (Rk_corner _ near))
    (by simpa using Rk_corner (E none none) few) (by nlinarith) (by
      have a := excess_ev (K := K) (Λ := Λ) (fA.image od) finite_empty
      have b := excess_image_oddEmbedding (K := K) (Λ := Λ) fA finite_empty
      rw [image_empty] at a b
      rw [a, b, eq_inv_of_mul_eq_one_right e1]; exact le_of_eq_of_le (by ring) rich)
  obtain ⟨η, η0, l⟩ := exists_pos_mul_lt δ0 (Fintype.card (Option J) * (Fintype.card d.κ * Fintype.card J))
  have α i : Lies Tᶜ (d.α i) := on.2.apply ⟨_, .inl (mem i).1⟩
  have β i : Lies Tᶜ (d.β i) := on.2.apply ⟨_, .inr (mem i).2⟩
  have dec := decides_of_knot.{u, v} (η := η) (ε := 3 * δ) (units.map od) d (q := fun k l => q l (ω k)) es
    ⟨T, o.of fun π e => by simp only [Prod.smul_mk, Prod.mk.injEq] at e ⊢; exact ⟨e.1, funext₂ fun k l => congr($(e.2) l (ω k))⟩, by
      simp only [lies_prod, on.1, true_and]
      simp [lies_pi, α, β, ea, (or _ (α _)).apply, (or _ (β _)).apply]⟩ (by positivity) (by nlinarith)
  obtain ⟨π, e⟩ := exists_move_on (GaussianFoundations.TestsBoundedBy.even.trans GaussianFoundations.TestsBoundedBy.even) (countable_range g)
  have : π⁻¹ • g' = g := funext fun l => inv_smul_eq_iff.2 ((move_move' ..).trans (e _ ⟨l, rfl⟩))
  exact ⟨_, (finite_range _).image _, η, η0, this ▸ dec.smul π⁻¹⟩

omit [HasPoints K F]
variable {E : Type} [AddCommGroup E] [Module ℚ E] {X : Pads K E}

theorem eventually_decides (h : X.Axioms) (D) (pos : 0 < ε) : ∀ᶠ N in X.sections D, ∀ (J : Type) [Fintype J] (g : J → X.F), range g ⊆ N →
    ∃ q : Set K, q.Finite ∧ ∃ δ > 0, Decides.{u, v} q δ ε g := by
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ > 0, ε = 3 * δ := ⟨ε / 3, by positivity, by ring⟩
  obtain ⟨w, w0, rich⟩ := h.stable 1 one_pos
  obtain ⟨k, k0, sub⟩ := X.exists_pad_subset (D + (2 * 1 : ℝ) • X.H)
  obtain ⟨C, C0, few⟩ := h.stable k (by simpa)
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, m * δ = 2 * (2 * C + 1) := ⟨2 * (2 * C + 1) / δ, by positivity, by field_simp⟩
  obtain ⟨θ, θ0, lt⟩ := exists_between (show 0 < min (min 1 (δ / 4)) (δ / 2 * w / (2 * m + 3)) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ (c := 2 * m + 3) (by positivity)] at lt
  filter_upwards [(X.tendsto_sections.1 tendsto_id).2 1 one_pos _ (half_pos θ0)] with N near J _ g mem
  obtain ⟨i, near, rich, few⟩ := (near.and <| ((rich w w0).eventually_const_le (u := 1 - δ / 2 / Fintype.card (Option J)) (by
    rw [div_self w0.ne', min_self, sub_lt_self_iff]; positivity)).and <|
    (few (2 * C / θ) (by positivity)).eventually_lt_const (u := θ) (min_lt_of_right_lt (by field_simp; simp))).exists
  have Λ1 : (1 : ℝ) ≤ X.κ i := Nat.one_le_cast.2 (X.κ_pos i)
  have Λ0 : (0 : ℝ) < X.κ i := by linarith
  obtain ⟨y₁, r₁, p₁, near, l₁⟩ := exists_of_excess_lt (((excess_mono le_rfl (tens_mono mem le_rfl) le_rfl).trans near).trans_lt (half_lt_self θ0))
  obtain ⟨y₂, r₂, p₂, few, l₂⟩ := exists_of_excess_lt ((excess_image_oddEmbedding (K := K) (X.finite_pad (D + (2 * 1 : ℝ) • X.H) i) finite_empty).trans_lt
    ((excess_mono le_rfl (by simpa using sub i) le_rfl).trans_lt few))
  obtain ⟨y, i₁, i₂, l⟩ := exists_ideal_sup K y₁ y₂
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, m * X.κ i < n ∧ n ≤ m * X.κ i + X.κ i :=
    ⟨⌊m * X.κ i⌋₊ + 1, mod_cast Nat.lt_floor_add_one _, by push_cast; exact add_le_add (Nat.floor_le (by positivity)) Λ1⟩
  have := norm_nonneg y₁; have := norm_nonneg y₂
  rw [image_empty] at few; rw [Rat.cast_one] at rich
  refine exists_decides (θ := 2 * θ) (y := y) (z := X.κ i * θ) (c := X.κ i * (2 * C)) (Λ := X.κ i * w) (n := n) (X.finite_pad ..) (X.finite_pad ..)
    (by positivity) (by positivity) (by positivity) δ0 (by linarith) ((Rk.anti_right (sup_le_sup_left i₁ _)).trans (near.trans (by gcongr; linarith)))
    ((Rk.anti_right (sup_le_sup_left i₂ _)).trans (few.trans (ENNReal.ofReal_le_ofReal ?_))) ?_ (le_trans ?_ rich)
  · grw [show r₂ ≤ θ by linarith]; exact le_of_eq (by field_simp)
  · nlinarith [mul_lt_mul_of_pos_right lo δ0, mul_le_mul_of_nonneg_left lt.1.2.le n.cast_nonneg, lt.1.1]
  have : (X.κ i * θ + n * (2 * θ)) / (X.κ i * w) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_lt_mul_of_pos_left lt.2 Λ0]
  gcongr; linarith

theorem decides_of_ratio (h : X.Axioms) {g : X.F} {D D'} {σ β : X.Lim} (mσ : σ ∈ X.𝒜 D) (mβ : β ∈ X.𝒜 D') (large : 1 - ε < ‖σ‖)
    (near : ‖σ * UltraPower.diag late g - β‖ < ε) : ∃ q : Set K, q.Finite ∧ ∃ δ > 0, Decides.{u, v} q δ (4 * ε) fun _ : Unit => g := by
  have pos := (norm_nonneg _).trans_lt near
  obtain ⟨σ, rfl⟩ := UltraPower.mk_surjective late σ
  obtain ⟨β, rfl⟩ := UltraPower.mk_surjective late β
  rw [← UltraPower.mk_const, ← map_mul, ← map_sub] at near
  obtain ⟨n, a, b, large, near : ‖σ n * g - β n‖ < ε⟩ := (((h.mk_mem_iff.1 mσ).eventually (eventually_decides.{u, v} h D pos)).and <|
    ((h.mk_mem_iff.1 mβ).eventually (eventually_decides.{u, v} h D' pos)).and <| ((UltraPower.tendsto_rank late σ).eventually_const_lt large).and <|
    (UltraPower.tendsto_rank late _).eventually_lt_const near).exists
  obtain ⟨q, f, δ, p, a⟩ := a Unit (fun _ => σ n) (by simp)
  obtain ⟨q', f', δ', p', b⟩ := b Unit (fun _ => β n) (by simp)
  refine ⟨_, f.union f', _, lt_min p p', fun C _ _ _ Z Y Y' ρ ρ' T μ φ cT wild size l u => ?_⟩
  have μ0 := (add_nonneg (RamanujanBound.len_nonneg Y) (RamanujanBound.len_nonneg Y')).trans size
  replace a := a ρ ρ' φ cT wild size (fun a m => (l a (.inl m)).trans (by gcongr; simp)) fun _ => 𝟙 Y
  replace b := b ρ ρ' φ cT wild size (fun a m => (l a (.inr m)).trans (by gcongr; simp)) fun _ => 𝟙 Y
  simp only [Finset.univ_unique, Finset.sum_singleton, Category.id_comp, ← defect_eq] at a b ⊢
  refine (RamanujanBound.rank_comp_le_right ..).trans ((defect_cancel ρ ρ' φ (σ n) g).trans ?_)
  nlinarith [defect_le ρ ρ' φ (σ n * g) (β n), RamanujanBound.len_nonneg Y, RamanujanBound.len_nonneg Y']

end FormsAsCovers.Blur.Letters
