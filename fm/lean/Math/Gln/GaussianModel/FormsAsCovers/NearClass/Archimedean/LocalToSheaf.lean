import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Defs
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.ClassAtPoint
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Slope
import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Main

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X aeval rename)

noncomputable section

variable {P ι κ : Type} [Fintype κ] {Y : Space P} (F : Setup Y) {τ G Z v : P → ℝ} {u : κ → P → ℝ} {ζ ξ : Poly P} {a b c K : ℝ}

def fee : ℝ := (Near.exists_bound F.C).choose
theorem local_to_sheaf_const_pos : 0 < fee F := (Near.exists_bound F.C).choose_spec.1
theorem price_eventually_theory_constants_eq : ∀ᶠ T in F.theories, T.price 1 = fee F ∧ T.cost 1 = 2 ^ F.C :=
  F.fits.mono fun T f => ⟨(Near.exists_bound F.C).choose_spec.2 T f.dim, by simp [Objects.cost, f.dim]⟩

structure Bounded (ζ : Poly P) (a : ℝ) : Prop where
  mem : ζ ∈ F.polys
  nonneg : 0 ≤ a
  norm : ∀ᶠ T in F.theories, T.NormLE (aeval T.log ζ) a

def IsFinite (τ : P → ℝ) (U : Ultrafilter P) : Prop := (∀ᶠ p in U, 0 < F.z p) ∧ ∃ l : ℕ, ∀ᶠ p in U, τ p < l * F.z p

def Based (U : Ultrafilter P) (u : κ → P → ℝ) (ζ : Poly P) (a b : ℝ) : Prop := ∃ Q : κ → Poly P,
  (∀ k, Q k ∈ F.polys ∧ ‖F.cls (F.near F.z U) (Q k)‖ ≤ a) ∧ ‖F.cls (F.near F.z U) (ζ - ∑ k, X (u k) * Q k)‖ ≤ b

def slopeBoundConstant₂ : ℝ := 8 * fee F * (1 + 2 ^ F.C) * 2 ^ F.C
theorem slopeBoundConstant_pos₂ : 0 < slopeBoundConstant₂ F := by have := local_to_sheaf_const_pos F; unfold slopeBoundConstant₂; positivity

def Sloped (K : ℝ) (Z : P → ℝ) (ζ : Poly P) (b : ℝ) : Prop := ∀ᶠ T in F.theories, Rules T F.C K → T.Dom 1 Z →
  ∀ᶠ δ in 𝓝[>] 0, ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op ζ χ M| ≤ b * (slopeBoundConstant₂ F * slope T δ M Z)

variable {F}

theorem eventually_dom (h : F.Dom a v) (p : 0 ≤ a) : ∀ᶠ T in F.theories, T.Dom (a * F.R) v :=
  ((F.rich h.eventually).and F.fits).mono fun T ⟨h, f⟩ => h _ (by simpa [smul_sub, mul_smul] using T.Nef.smul_mem p f.nef)

theorem bounded_X (h : F.Dom a v) (p : 0 < a) : Bounded F (X v) (a * (F.R * fee F)) := by
  have := local_to_sheaf_const_pos F; have := F.one_le
  refine ⟨X_mem ⟨a, p.le, h⟩, by positivity, ?_⟩
  filter_upwards [eventually_dom h p.le, price_eventually_theory_constants_eq F] with T d e Q c χ q t
  simpa only [e.1, op_apply, mul_assoc] using isTest_of_dom q t (by positivity) d

theorem bounded_C (c : ℝ) : Bounded F (.C c) |c| := ⟨F.polys.algebraMap_mem c, abs_nonneg c, .of_forall fun T => by rw [MvPolynomial.aeval_C]; exact normLE_const c⟩

namespace Bounded
variable (h : Bounded F ζ a)
include h

theorem mono (l : a ≤ b) : Bounded F ζ b := ⟨h.1, h.2.trans l, h.3.mono fun _ x => x.mono l⟩
theorem add (k : Bounded F ξ b) : Bounded F (ζ + ξ) (a + b) :=
  ⟨add_mem h.1 k.1, add_nonneg h.2 k.2, (h.3.and k.3).mono fun _ x => by rw [map_add]; exact x.1.add x.2⟩
theorem mul (k : Bounded F ξ b) : Bounded F (ζ * ξ) (a * b) :=
  ⟨mul_mem h.1 k.1, mul_nonneg h.2 k.2, (h.3.and k.3).mono fun _ x => by rw [map_mul]; exact x.1.mul x.2⟩

theorem cls (l) : ‖F.cls l ζ‖ ≤ a := norm_cls_le h.1 univ_mem ⟨h.2, fun D _ _ => h.3.mono fun _ x _ _ t => x (thick_liesOn D) t⟩

theorem sloped (n : 0 ≤ Z) (d : v ∈ Y.Div) (p : 0 < c) (l : ∀ p, |v p| ≤ c * Z p) : Sloped F K Z (X v * ζ) (c * a) := by
  filter_upwards [h.3, price_eventually_theory_constants_eq F, F.rich (eventually_div d)] with T norm e d r dom
  filter_upwards [r.abs_op_le n dom d p l] with δ x χ M t
  have := local_to_sheaf_const_pos F; have := h.2; have := slope_nonneg (δ := δ) (M := M) (z := Z)
  grw [op_mul, op_apply (ζ := ζ), x _ _ M (norm thick_top t), e.1, e.2]
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := F.C) one_le_two)).trans_eq (by unfold slopeBoundConstant₂; ring)

end Bounded

theorem exists_bounded (γ : MvPolynomial ι ℝ) : ∃ A ≥ 0, ∃ n : ℕ, ∀ f, ∀ r ≥ 1, (∀ i, F.Dom r (f i)) → Bounded F (rename f γ) (A * r ^ n) := by
  induction γ using MvPolynomial.induction_on with
  | C c => exact ⟨|c|, abs_nonneg c, 0, fun _ _ _ _ => by simpa using bounded_C c⟩
  | add _ _ x y =>
    obtain ⟨⟨A, p, m, x⟩, B, q, n, y⟩ := And.intro x y
    refine ⟨A + B, by positivity, m + n, fun f r o d => ?_⟩
    rw [map_add, add_mul]; exact ((x f r o d).add (y f r o d)).mono (by gcongr <;> first | assumption | omega)
  | mul_X _ i x =>
    obtain ⟨A, p, m, x⟩ := x
    have := local_to_sheaf_const_pos F; have := F.one_le
    refine ⟨A * (F.R * fee F), by positivity, m + 1, fun f r o d => ?_⟩
    rw [map_mul, MvPolynomial.rename_X]; exact ((x f r o d).mul (bounded_X (d i) (by positivity))).mono (le_of_eq (by ring))

theorem bounded_of_mem (h : ζ ∈ F.polys) : ∃ a, Bounded F ζ a := by
  refine Algebra.adjoin_induction ?_ (fun c => ⟨_, bounded_C c⟩) (fun _ _ _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, x.add y⟩) (fun _ _ _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, x.mul y⟩) h
  rintro _ ⟨u, ⟨R, p, d⟩, rfl⟩
  exact ⟨_, bounded_X (d.mono (lt_add_one R).le) (by positivity)⟩

namespace Sloped

theorem mono (h : Sloped F K Z ζ a) (l : a ≤ b) : Sloped F K Z ζ b := Eventually.mono h fun _ h r d => (h r d).mono fun _ h χ M t =>
  (h χ M t).trans (mul_le_mul_of_nonneg_right l (mul_nonneg (slopeBoundConstant_pos₂ F).le slope_nonneg))

theorem add (h : Sloped F K Z ζ a) (k : Sloped F K Z ξ b) : Sloped F K Z (ζ + ξ) (a + b) := by
  filter_upwards [h, k] with T h k r d
  filter_upwards [h r d, k r d] with δ h k χ M t
  grw [map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h χ M t, k χ M t, add_mul]

theorem smul (h : Sloped F K Z ζ a) (c : ℝ) : Sloped F K Z (c • ζ) (|c| * a) := Eventually.mono h fun _ h r d => (h r d).mono fun _ h χ M t => by
  grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, h χ M t, mul_assoc]

theorem sum {ζ : ι → Poly P} {a : ι → ℝ} (h : ∀ i, Sloped F K Z (ζ i) (a i)) (s : Finset ι) : Sloped F K Z (∑ i ∈ s, ζ i) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Sloped]
  | cons i s _ x => simpa only [sum_cons] using (h i).add x

end Sloped

theorem exists_finite {S : P → Prop} {Q : (P → ℝ) → Prop} (h : ∀ U : Ultrafilter P, (∀ᶠ p in U, S p) → ∃ E, Q E ∧ F.z ≤ᶠ[U] E) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → P → ℝ), (∀ i, Q (E i)) ∧ ∀ p, S p → F.z p ≤ ∑ i, max (E i p) 0 := by
  obtain ⟨s, cov⟩ : ∃ s : Finset (Subtype Q), ∀ p, S p → ∃ i ∈ s, F.z p ≤ i.1 p := by
    by_contra! no
    choose p pos lt using no
    obtain ⟨E, q, l⟩ := h ((Ultrafilter.of atTop).map p) (univ_mem' (f := (Ultrafilter.of _).1) pos)
    obtain ⟨s, a, b⟩ := ((eventually_map.1 l).and (Ultrafilter.of_le _ (eventually_ge_atTop {⟨E, q⟩}))).exists
    exact (lt s _ (singleton_subset_iff.1 b)).not_ge a
  exact ⟨s, inferInstance, (·.1.1), (·.1.2), fun p m => let ⟨i, a, b⟩ := cov p m
    (le_max_of_le_left b).trans (single_le_sum (f := fun i : s => max (i.1.1 p) 0) (fun _ _ => le_max_right ..) (mem_univ ⟨i, a⟩))⟩

theorem normOn_of_based {V : P → ℝ} (m : ζ ∈ F.polys) (tame : ∀ k, u k ∈ F.Tame) (cV : -V ∈ Y.Convex) (dG : G ∈ Y.Div) (dτ : τ ∈ Y.Div) (pa : 0 ≤ a) (pb : 0 < b)
    (h : ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < G p) → Based F U u ζ a b) : ∀ᶠ T in F.theories, Shallow T (τ ⊔ 0) K → ∀ s > 0, (∀ k, T.Dom s (u k)) →
      NormOn T (fun M => T.LiesOn F.z M ∧ T.LiesOn V M ∧ ∀ N, Inherits T M N → T.LiesOn V N → T.LiesOn G N) ζ
        (K * (Fintype.card κ * (s * fee F * (a + 1)) + 2 * b)) := by
  have dz := F.dom.div
  have cover (l : ℕ) := exists_finite (F := F) (S := fun p => 0 < (F.z ⊓ G ⊓ ((l : ℝ) • F.z - τ)) p) (Q := fun E => E ∈ Y.Div ∧ ∀ᶠ T in F.theories, ∀ s > 0,
      (∀ k, T.Dom s (u k)) → NormOn T (T.LiesOn (F.z ⊓ E)) ζ (Fintype.card κ * (s * fee F * (a + 1)) + 2 * b)) fun U on => by
    simp only [Pi.inf_apply, lt_min_iff, eventually_and] at on
    obtain ⟨Q, q, le⟩ := h U ⟨on.1.1, l, on.2.mono fun _ => sub_pos.1⟩ on.1.2
    choose S mem bound using fun k => exists_of_norm (q k).1 ((q k).2.trans_lt (lt_add_one a))
    obtain ⟨S', mem', rest⟩ := exists_of_norm (sub_mem m (sum_mem fun k _ => mul_mem (X_mem (tame k)) (q k).1)) (le.trans_lt (lt_two_mul_self pb))
    obtain ⟨E, d, le, sub⟩ := inter_mem mem' (iInter_mem.2 mem)
    replace sub p (x : 0 < (F.z ⊓ E) p) := sub p (lt_min_iff.1 x).1 (lt_min_iff.1 x).1 (lt_min_iff.1 x).2
    refine ⟨E, ⟨d, ?_⟩, le⟩
    filter_upwards [rest.2 _ (inf_div dz d) fun p x => ⟨min_le_left .., (sub p x).1⟩, price_eventually_theory_constants_eq F,
      eventually_all.2 fun k => (bound k).2 _ (inf_div dz d) fun p x => ⟨min_le_left .., Set.mem_iInter.1 (sub p x).2 k⟩] with T rest e bound s ps dom c χ t M on
    replace t : T.IsTest (T.LiesOn (F.z ⊓ E)) c χ := t.mono (by simp)
    convert ((isTest_sum univ fun k => isTest_of_dom (thick_liesOn _) (bound k c χ t) ps (dom k)).add (rest c χ t)).le on using 1
    · simp
    · rw [sum_const, card_univ, e.1]; ring
  choose ι _ E good cover using cover
  obtain ⟨A, cA, cA', eA⟩ := F.unit
  have dA := Space.mem_div cA; have dV : V ∈ Y.Div := by simpa using Space.mem_div cV
  have concavity : -(A ⊓ V) ∈ Y.Convex := neg_inf A V ▸ Y.sup_mem cA' cV
  have low p : A p ≤ F.z p := eA ▸ le_max_left ..
  have parts (l : ℕ) := exists_parts (Y := Y) (D := (A ⊓ V - (l + 1 : ℝ)⁻¹ • (τ ⊔ 0)) ⊔ 0)
    (F := fun i : Option (ι (l + 1)) => i.elim (F.z - ∑ i, E (l + 1) i ⊔ 0) (E _) ⊔ 0) univ (by have d i := (good (l + 1) i).1; rintro (_ | i) <;> dsimp <;> divisor)
    (fun _ => le_sup_right) (by divisor) le_sup_right <| le_trans (b := F.z)
      (sup_le (fun p => (sub_le_self _ (by dsimp; positivity)).trans ((min_le_left ..).trans (low p))) F.nonneg)
      (by rw [Fintype.sum_option, ← sub_le_iff_le_add]; exact le_sup_left)
  choose D hD sum using parts
  choose dD pD le using hD
  have on {l i p} (q : 0 < D l i p) : (D l i p ≤ F.z p ∧ D l i p ≤ V p) ∧ τ p < (l + 1 : ℕ) * F.z p ∧ D l i p ≤ i.elim (F.z - ∑ i, E (l + 1) i ⊔ 0) (E _) p := by
    obtain ⟨x, y⟩ := le_min_iff.1 (le l i p)
    replace x : D l i p ≤ min (A p) (V p) - (l + 1 : ℝ)⁻¹ * max (τ p) 0 := (le_max_iff.1 x).resolve_right q.not_ge
    refine ⟨(le_min_iff.1 (x.trans (sub_le_self _ (by positivity)))).imp_left (·.trans (low p)), (le_max_left _ 0).trans_lt ?_, (le_max_iff.1 y).resolve_right q.not_ge⟩
    rw [Nat.cast_succ, ← inv_mul_lt_iff₀ (by positivity)]; linarith [low p, min_le_left (A p) (V p)]
  filter_upwards [eventually_countable_forall.2 fun l => eventually_all.2 fun i => (good l i).2, F.rich (eventually_nef concavity),
    F.rich (eventually_nef (Y.sup_mem concavity (zero_mem _))), F.rich (eventually_inf dA dV),
    eventually_countable_forall.2 fun l => eventually_all.2 fun i => F.rich ((eventually_div (dD l i)).and (eventually_inf (dD l i) dG))]
    with T good n n' inf x shallow s ps dom c χ t M lies
  have := local_to_sheaf_const_pos F; have := t.nonneg
  refine (shallow (a := (Fintype.card κ * (s * fee F * (a + 1)) + 2 * b) * c) n n' (inf M (by rw [← liesOn_sup_zero, eA]; exact lies.1) lies.2.1)
    (thick_top.exists_op t ζ).choose_spec (by positivity) fun l =>
    ⟨_, inferInstance, D l, fun i => ⟨(x l i).1, pD l i⟩, ?_, fun p => ?_, fun i N e keep => ?_⟩).trans_eq (by ring)
  · rw [sum]; exact sup_le_sup_right (sub_le_self _ (smul_nonneg (by positivity) le_sup_right)) _
  · have : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ p) 0 := by positivity
    rw [sum]
    calc _ ≤ l * ((l + 1 : ℝ)⁻¹ * max (τ p) 0) := mul_le_mul_of_nonneg_left (by dsimp; generalize _ * max (τ p) 0 = y at this; clear * - this; grind) l.cast_nonneg
      _ ≤ max (τ p) 0 := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by simp) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  obtain _ | i := i
  · have z := ((x l _).2 N e (lies.2.2 N keep (e.mono fun p q => (on q).1.2))).mass_eq fun p => not_lt.1 fun q =>
      have ⟨q, g⟩ := lt_min_iff.1 q
      (cover (l + 1) p (lt_min (lt_min (q.trans_le (on q).1.1) g) (sub_pos.2 (on q).2.1))).not_gt (by simpa using q.trans_le (on q).2.2)
    simp [(thick_top.additive_op t.additive ζ).zero trivial z, z]
  · exact good _ i s ps dom t (e.mono fun p q => le_min (on q).1.1 (on q).2.2)

theorem sloped_of_frozen {g : F.coords} (pg : 0 ≤ F.z * g.1) (le : F.z * g.1 ≤ Z) (dZ : Z ∈ Y.Div) (f : κ → F.coords) {Q : κ → Poly P} (m : ∀ k, Q k ∈ F.polys)
    (pa : 0 ≤ a) (h : ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < F.z p ∧ 0 < g.1 p) → ‖F.cls (F.near F.z U) (∑ k, value U (f k) • Q k)‖ ≤ a) :
    Sloped F K Z (∑ k, X (F.z * (g * f k).1) * Q k) (a + 2) := by
  choose A norm using fun k => bounded_of_mem (m k)
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt one_pos (∑ k, A k)
  obtain ⟨ι, _, E, good, cover⟩ := exists_finite (F := F) (S := fun p => 0 < F.z p ∧ 0 < g.1 p) (Q := fun E => E ∈ Y.Div ∧ ∃ t : κ → ℝ,
      F.Bound {p | 0 < F.z p ∧ 0 < E p} (∑ k, t k • Q k) (a + 1) ∧ ∀ p, 0 < F.z p ∧ 0 < E p → ∀ k, |(f k).1 p - t k| ≤ ε) fun U on => by
    obtain ⟨S, mem, bound⟩ := exists_of_norm (sum_mem fun k _ => F.polys.smul_mem (m k) _) ((h U on).trans_lt (lt_add_one a))
    obtain ⟨E, d, le, sub⟩ := inter_mem mem (eventually_all.2 fun k => tendsto_value U (f k) (Metric.closedBall_mem_nhds _ pε))
    exact ⟨E, ⟨d, _, bound.mono (fun p x => (sub p x.1 x.1 x.2).1) le_rfl, fun p x => (sub p x.1 x.1 x.2).2⟩, le⟩
  choose dE t bound close using good
  obtain ⟨B, pB, bdd⟩ := g.2.bdd
  have dz := F.dom.div
  obtain ⟨v, hv, sum⟩ := exists_parts (F := fun i => B • (E i ⊔ 0)) univ (fun _ => by divisor) (fun _ => smul_nonneg pB le_sup_right) (tame_div g.2.one) pg fun p => by
    have z : 0 ≤ F.z p := F.nonneg p
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, ← mul_sum]
    refine (le_or_gt _ 0).elim (·.trans (by positivity)) fun q => ?_
    have x := pos_of_mul_pos_right q z
    grw [← cover p ⟨pos_of_mul_pos_left q x.le, x⟩, le_of_abs_le (bdd p), mul_comm]
  choose dv pv lv using hv
  replace lv i p : v i p ≤ B * min (F.z p) (max (E i p) 0) := by
    grw [lv i p, mul_min_of_nonneg _ _ pB, mul_comm B]; exact min_le_min_right _ (mul_le_mul_of_nonneg_left (le_of_abs_le (bdd p)) (F.nonneg p))
  have pos {i p} (q : 0 < v i p) : 0 < F.z p ∧ 0 < E i p := by simpa using pos_of_mul_pos_right (q.trans_le (lv i p)) pB
  obtain ⟨r, hr⟩ : ∃ r : κ → P → ℝ, ∀ k, r k = F.z * (g * f k).1 - ∑ i, t i k • v i := ⟨_, fun _ => rfl⟩
  have dr k : r k ∈ Y.Div := by have := tame_div (g * f k).2.one; rw [hr]; divisor
  have error := (Sloped.sum (K := K) (fun k => (norm k).sloped (pg.trans le) (dr k) pε fun p => by
    have e : r k p = ∑ i, ((f k).1 p - t i k) * v i p := by
      simp only [hr, sub_mul, sum_sub_distrib, ← mul_sum]; rw [← Finset.sum_apply p _ v, sum]; simp; ring
    grw [e, abs_sum_le_sum_abs, ← le p, ← sum, Finset.sum_apply, mul_sum]
    refine sum_le_sum fun i _ => (show 0 ≤ v i p from pv i p).eq_or_lt.elim (fun z => by simp [← z]) fun q => ?_
    grw [abs_mul, close i p (pos q), abs_of_pos q]) univ).mono (b := 1) (by rw [← mul_sum]; linarith)
  filter_upwards [error, F.rich (sum_abs_op_le (C := F.C) (K := K) dZ dv pv (sum ▸ le)), price_eventually_theory_constants_eq F, F.rich (eventually_all.2 fun i => eventually_div (dv i)),
    F.rich (eventually_all.2 fun k => eventually_div (dr k)), eventually_all.2 fun i => (bound i).2 _ (inf_div dz (dE i)) fun p x => ⟨min_le_left .., lt_min_iff.1 x⟩]
    with T error main e dv dr bound rules dom
  filter_upwards [error rules dom, main rules] with δ error main χ M test
  replace main := main (fun i => T.op (∑ k, t i k • Q k) χ) ((a + 1) * 1) M (by positivity) (fun _ => thick_top.exists_op test _) fun i =>
    (bound i 1 χ (test.mono (by simp))).mono fun N on => on.of_le B fun p q => by simpa [(pos q).2.le] using lv i p
  have split k : T.op (X (F.z * (g * f k).1) * Q k) χ M = T.op (X (r k) * Q k) χ M + ∑ i, t i k * T.op (X (v i)) (T.op (Q k) χ) M := by
    obtain ⟨c, x⟩ := thick_top.exists_op test (Q k)
    rw [← eq_sub_iff_add_eq.1 (hr k), op_mul, op_mul, thick_top.op_X_add x.additive trivial (dr k) (by divisor), op_X_sum x _ (fun _ => by divisor)]
    simp only [thick_top.op_X_smul x trivial (dv _)]
  rw [show T.op (∑ k, X (F.z * (g * f k).1) * Q k) χ M = T.op (∑ k, X (r k) * Q k) χ M + ∑ i, T.op (X (v i)) (T.op (∑ k, t i k • Q k) χ) M by
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, split, sum_add_distrib]; rw [sum_comm]; simp]
  have := local_to_sheaf_const_pos F; have := slope_nonneg (δ := δ) (M := M) (z := Z)
  grw [abs_add_le, error χ M test, abs_sum_le_sum_abs, main, e.1, e.2, show (6 : ℝ) ≤ 8 by norm_num]
  apply le_of_eq; unfold slopeBoundConstant₂; ring

end
end FormsAsCovers.Near.Arch
