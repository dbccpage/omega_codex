import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NestedConvexDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open GaussianFoundations.Laurent Grand Grand.Variety RamanujanBound Tests.Filtration Finset Filter Topology Transport
open Grand.Limit (Divisors IsConvex majorant)
open Products.Lat (Divides conv sec_of unit)

variable {P κ : Type} [Divisors P] [Fintype κ] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {δ v U : P → ℝ}

theorem of_total {g : Deg H} {s : κ → Y.Ring} (m : ∀ i, s i ∈ Y.all.sec g) : Y.all.of g (∑ i, s i) = ∑ i, Y.all.of g (s i) := by
  classical
  induction (univ : Finset κ) using Finset.induction with
  | empty => simpa using of_add (F := Y.all) (g := g) (zero_mem _) (zero_mem _)
  | insert i I n ih => rw [sum_insert n, sum_insert n, of_add (m i) (sum_mem fun i _ => m i), ih]

theorem generates {z : κ → _} (h : Divides Y z v ((d + 1 : ℝ)⁻¹ • v)) (c : IsConvex v) {g : Deg H} (le : v ≤ g) :
    Generates (Y.all.deg H) d g ((d + 1 : ℝ)⁻¹ • g) (Y.all.of g '' Y.all.sec v) (Y.all.of g <| z ·) := by
  have pos := d.cast_add_one_pos (α := ℝ)
  have low : (d + 1 : ℝ)⁻¹ • v ≤ ((d + 1 : ℝ)⁻¹ • g).1 := smul_le_smul_of_nonneg_left le (inv_pos.2 pos).le
  have rest : d • (d + 1 : ℝ)⁻¹ • v ≤ (g - (d + 1 : ℝ)⁻¹ • g).1 := (nsmul_le_nsmul_right low d).trans_eq (by push_cast; match_scalars; field_simp; ring)
  have eq : v = 0 + d • (d + 1 : ℝ)⁻¹ • v + (d + 1 : ℝ)⁻¹ • v := by match_scalars; field_simp
  obtain ⟨y, k⟩ := Products.Lat.exists_divides (Y := Y) (Divisors.smul_mem (inv_pos.2 pos).le c)
  generalize (d + 1 : ℝ)⁻¹ • g = e, (d + 1 : ℝ)⁻¹ • v = δ at *
  have a := Y.sec_le le; have b := Y.sec_le low
  refine ⟨fun _ => of_mem .., Y.all.of e '' Y.all.sec δ, fun i => ⟨_, _, k.mem i, rfl⟩, fun i s => (Subring.mem_center_iff.1 (Y.all.cen e (y i)).2 s).symm,
    fun t => ⟨t.2.choose_spec.2 ▸ of_mem .., fun j => (Subring.mem_center_iff.1 (Y.all.cen g (z j)).2 t).symm⟩, ?_⟩
  rintro _ ⟨s, m, rfl⟩
  obtain ⟨u, n, sum⟩ := k.out convex_zero s (eq ▸ m)
  refine ⟨⟨(Y.all.of (g - e) <| u ·), fun _ => of_mem .., ?_⟩, ?_⟩
  · rw [← sum, of_total fun i => a (sec_of (Y.all.mul (k.mem i) (n i)) (eq.trans (by abel)))]
    exact sum_congr rfl fun i _ => Subring.mem_center_iff.1 (y i).2 (u i) ▸ (of_mul (Y.sec_le rest (sec_of (n i))) (b (k.mem i)) (sub_add_cancel ..)).symm
  have key {s} (m : s ∈ Y.all.sec (0 + δ + v)) : ∃ t : κ → Y.all.of e '' Y.all.sec δ, ∑ k, Y.all.of g (z k) * t k = Y.all.of (g + e) s := by
    obtain ⟨u, n, rfl⟩ := h.out convex_zero s m
    exact ⟨fun i => ⟨_, _, sec_of (n i), rfl⟩, ((of_total fun i => Y.all.mul (a (h.mem i)) (b (sec_of (n i)))).trans
      (sum_congr rfl fun i _ => of_mul (a (h.mem i)) (b (sec_of (n i))) rfl)).symm⟩
  rintro ⟨_, t, n, rfl⟩
  exact ⟨of_mul (a m) (b n) rfl ▸ key (sec_of (Y.all.mul m n)), of_mul (b n) (a m) (add_comm ..) ▸ key (sec_of (Y.all.mul n m))⟩

theorem divides_words {φ : κ → X.E n} (h : Divides Y (unit Y <| φ ·) v δ) (c : IsConvex v) : ∀ N, Divides Y (fun j : Fin N → κ => unit Y (∑ i, φ (j i))) (N • v) δ
  | 0 => by
    have k := Products.Lat.divides_one (Y := Y) δ
    have e : unit Y (0 : X.E n) = 1 := Subtype.ext (funext fun _ => by simp [unit, fixed])
    exact ⟨by simpa [e] using k.1 (), fun D _ s m => ⟨fun _ => s, fun _ => sec_of m, by simp [e]⟩⟩
  | N + 1 => by
    have k := (divides_words h c N).mul h c
    simp only [← Products.Lat.unit_add, ← succ_nsmul] at k
    refine ⟨fun j => by simpa [Fin.sum_univ_succ, add_comm] using k.1 ((j ·.succ), j 0), fun D c s m => ?_⟩
    obtain ⟨b, n, rfl⟩ := k.2 c s m
    exact ⟨fun j => b (Fin.tail j, j 0), fun _ => n _, (Fintype.sum_equiv ((Equiv.prodComm ..).trans (Fin.consEquiv fun _ => κ)) _ _ (by simp [Fin.sum_univ_succ, add_comm, Fin.consEquiv])).symm⟩

theorem words_divide {E : Type} [AddCommGroup E] [Module ℚ E] [Nonempty κ] (f : E →+ X.E n) {ψ : κ → E} (c : IsConvex v) (h : ∀ p, IsGreatest (.range fun j => X.val n p (f (ψ j))) (v p)) :
    ∀ t > (0 : ℚ), ∃ φ : (Fin ((d + 1) ^ (Fintype.card κ + 1)) → κ) → E, (∀ j, φ j = ∑ i, (t / ((d + 1) ^ (Fintype.card κ + 1) : ℕ)) • ψ (j i)) ∧
      (∀ (G : Val E) x, (∀ k, G (ψ k) ≤ x) → ∀ j, G (φ j) ≤ t * x) ∧
      ∀ Y : X.Over, Divides Y (fun j => unit Y (f (φ j))) ((t : ℝ) • v) ((d + 1 : ℝ)⁻¹ • (t : ℝ) • v) := by
  obtain ⟨N, pos, e⟩ : ∃ N > 0, N = (d + 1) ^ (Fintype.card κ + 1) := ⟨_, by positivity, rfl⟩
  rw [← e]
  refine fun t z => ⟨fun j => ∑ i, (t / N) • ψ (j i), fun _ => rfl, fun G x l j => ?_, fun Y => ?_⟩
  · simp only [map_sum, map_rat_smul, Rat.smul_def]; grw [l]; simp; exact le_of_eq (by field_simp)
  have p : (0 : ℝ) ≤ (t / N : ℚ) := by positivity
  have k := divides_words (Products.Lat.divides_units (Y := Y) (φ := fun j => f ((t / N) • ψ j)) (v := ((t / N : ℚ) : ℝ) • v) fun x => by
    simpa only [map_rat_smul, Rat.smul_def, ← Set.range_comp] using! (monotone_mul_left_of_nonneg p).map_isGreatest (h x)) (Divisors.smul_mem p c) N
  simp only [map_sum]
  convert k using 1 <;> match_scalars
  · field_simp
  · rw [e]; push_cast; field_simp; ring

theorem exists_words {E : Type} [AddCommGroup E] [Module ℚ E] [Nonempty κ] (f : E →+ X.E n) {ψ : κ → E} (c : IsConvex v) (h : ∀ p, IsGreatest (.range fun j => X.val n p (f (ψ j))) (v p)) :
    ∃ (J : Type) (_ : Fintype J), ∀ t > (0 : ℚ), ∃ φ : J → E, (∀ (G : Val E) x, (∀ k, G (ψ k) ≤ x) → ∀ j, G (φ j) ≤ t * x) ∧
      ∀ Y : X.Over, Divides Y (fun j => unit Y (f (φ j))) ((t : ℝ) • v) ((d + 1 : ℝ)⁻¹ • (t : ℝ) • v) := ⟨_, _, fun t z => (words_divide f c h t z).imp fun _ => And.right⟩

theorem exists_inner (ins : X.NearlyContainsPolytopes) (convex : IsConvex U) (large : ∃ c > (0 : ℝ), majorant ≤ c • U) :
    ∃ b : ℝ, ∀ k : ℕ, ∃ n Q, IsPolytope Q ∧ Q ∘ X.val n ≤ U ∧ ∀ p, U p - Q (X.val n p) ≤ 1 / (k + 1) * (b * X.weak p) := by
  obtain ⟨c, c0, large⟩ := large
  obtain ⟨b, bound⟩ : ∃ b, ∀ p, U p ≤ b * X.weak p := let ⟨b, h⟩ := Divisors.exists_le convex
    ⟨|b|, fun p => (le_of_abs_le (h p)).trans (mul_le_mul (le_abs_self b) (X.le_weak p) (Divisors.majorant_pos p).le (abs_nonneg b))⟩
  refine ⟨b + c⁻¹, fun k => ?_⟩
  obtain ⟨ε, p, l, e⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ε = 1 / (k + 1) := ⟨_, Nat.one_div_pos_of_nat, div_le_one_of_le₀ (by simp) (by positivity), rfl⟩
  obtain ⟨n, Q, poly, h⟩ := ins (Divisors.smul_mem (sub_nonneg.2 l) convex) (ε * c⁻¹) (by positivity)
  simp only [← e, Pi.smul_apply, smul_eq_mul] at h ⊢
  exact ⟨n, Q, poly, fun x => by dsimp; linarith [(h x).1, mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ c0).2 (large x)) p.le],
    fun x => by linarith [(h x).2, mul_le_mul_of_nonneg_left (bound x) p.le]⟩

theorem exists_inscribed (ins : X.NearlyContainsPolytopes) (big : X.IsBig U) (large : ∃ c > (0 : ℝ), majorant ≤ c • U) {I : Type} (s : Finset I) {t u : I → ℝ} (pos : ∀ i ∈ s, 0 < t i ∧ 0 < u i) :
    ∃ n Q, IsPolytope Q ∧ IsConvex (Q ∘ X.val n) ∧ Q ∘ X.val n ≤ U ∧ ∀ i ∈ s, Hodge.AreClose X (u i • Q ∘ X.val n) (t i • Q ∘ X.val n) (t i • U) := by
  obtain ⟨b, key⟩ := exists_inner ins big.convex large
  choose n Q poly le near using key
  have cv k : IsConvex (Q k ∘ X.val (n k)) := X.isConvex (poly k)
  have lim {x y : ℝ} (p : 0 ≤ x) (q : 0 < y) : Tendsto (fun k => X.vol (x • U + y • Q k ∘ X.val (n k))) atTop (𝓝 (X.vol ((x + y) • U))) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z => by
      obtain ⟨δ, z, h⟩ := X.vol_near (Divisors.smul_mem (add_nonneg p q.le) big.convex) ε z
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (y * b)).eventually_le_const (u := δ) (by simpa)).mono fun k l =>
        h _ (Divisors.add_mem (Divisors.smul_mem p big.convex) (Divisors.smul_mem q.le (cv k))) fun a => ?_
      have w := (Divisors.majorant_pos a).le.trans (X.le_weak a)
      have := mul_le_mul_of_nonneg_left (le k a) q.le
      dsimp at this ⊢; rw [abs_of_nonpos (by linarith)]
      linarith [mul_le_mul_of_nonneg_left (near k a) q.le, mul_le_mul_of_nonneg_right l w]
  obtain ⟨k, h⟩ := (s.eventually_all.2 fun i m => (((((lim (pos i m).1.le (pos i m).2).sub (lim le_rfl (add_pos (pos i m).1 (pos i m).2))).const_mul (d + 1 : ℝ)).const_mul 2).eventually_lt
    (lim le_rfl (pos i m).2) (by simpa using (big.smul (pos i m).2).pos)).and ((lim le_rfl (pos i m).2).eventually_const_lt (big.smul (by simpa using (pos i m).2)).pos)).exists
  exact ⟨_, _, poly k, cv k, le k, fun i m => ⟨Divisors.smul_mem (pos i m).2.le (cv k), Divisors.smul_mem (pos i m).1.le (cv k), Divisors.smul_mem (pos i m).1.le big.convex,
    smul_le_smul_of_nonneg_left (le k) (pos i m).1.le, by simpa using (h i m).2, by simpa [add_smul] using (h i m).1⟩⟩

end FormsAsCovers.Summit.Robustness.Exact
