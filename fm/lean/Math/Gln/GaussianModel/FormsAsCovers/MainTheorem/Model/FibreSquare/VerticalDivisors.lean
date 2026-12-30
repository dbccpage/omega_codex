import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Closure

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph Filter Topology GaussianTensorProducts.Product.Transfer Finset
open Chow (of)
open Twin (π)

variable {E E₀ : Type} [AddCommGroup E] [AddCommGroup E₀] {a N m d : ℕ} {Z : Numbers E a} {Y : Numbers (Fin 2 → E) N} {β : E₀ →+ E} {A K : Chow E}

def HasPowers (Y : Numbers (Fin 2 → E) N) (Z : Numbers E a) (m : ℕ) (β : E₀ →+ E) (A : Chow E) : Prop :=
  ∀ u : ℕ, ∃ (E' : Type) (_ : AddCommGroup E') (M : ℕ) (X : Numbers E' M) (f : Fin (u + 1) → E →+ E'), IsProduct X Z m β f ∧ (∀ i, (f i).comp β = (f 0).comp β) ∧
    (∃ b, IsFree b ∧ ∀ i, 0 < X.num (Chow.map (f i) (Chow.map β b) ^ 2 * ∏ j, Chow.map (f j) A ^ m)) ∧
    ∀ i j, i < j → ∃ g, Covers X Y g ∧ g.comp (side 0) = f i ∧ g.comp (side 1) = f j

@[elab_as_elim] theorem forall_pair_of_symm_of_lt {I : Type} [LinearOrder I] {Q : I → I → Prop} (i j) (same : ∀ i, Q i i) (swap : ∀ i j, Q j i → Q i j)
    (lt : ∀ i j, i < j → Q i j) : Q i j := by grind

theorem HasPowers.exists_le (h : HasPowers Y Z m β A) (dim : N = 2 + 2 * m) (fr : IsFree K) (un : Under A K) {V z} (v : IsToric V) (free : IsFree z) (u : ℕ) :
    ∃ C, ∀ D, IsToric D → 0 ≤ D → (∀ G, D G ≤ V (G.comp β)) → (u + 1) * Z.num (of D * (Chow.map β z * K ^ m)) ≤ Z.num (Chow.map β (of V) * (Chow.map β z * K ^ m)) +
      C * Y.num (of (fun G => min (D (G.comp (side 0))) (D (G.comp (side 1)))) * (Chow.map (side 0) (Chow.map β z * K ^ m) * Chow.map (side 1) K ^ m)) := by
  obtain zero | ne := eq_or_ne (Z.num (Chow.map β (of V) * (Chow.map β z * K ^ m))) 0
  · refine ⟨0, fun D t _ l => ?_⟩
    grw [num_mono Z t (v.comp β) l (mul_mem (free.map β).nef (pow_mem fr.nef m)), ← Chow.map_of β v, zero]; simp
  obtain ⟨E', _, M, X, f, h, same, ⟨b, p, pos⟩, pair⟩ := h u
  obtain ⟨x, hx⟩ : ∃ x, ∀ i, x = Chow.map (f i) (Chow.map β z) * ∏ j, Chow.map (f j) K ^ m := ⟨_, fun i => by rw [map_map, same]⟩
  have n : x ∈ nef E' := hx 0 ▸ mul_mem ((free.map β).map _).nef (prod_mem fun _ _ => pow_mem (fr.map _).nef m)
  choose c o e using fun i => (h.degree_pos p (pos i) fr un).2
  replace e (i y) : X.num (Chow.map (f i) y * x) = c i * Z.num (y * (Chow.map β z * K ^ m)) := by
    rw [← e, hx i, ← mul_prod_erase _ _ (mem_univ i)]; simp only [map_mul, map_pow, mul_assoc]
  have equal (i) : c i = c 0 := mul_right_cancel₀ ne (by simp only [← e, map_map, same i])
  have two (i j) : ∃ C, i ≠ j → ∀ D, IsToric D → X.num (of (fun G => min (D (G.comp (f i))) (D (G.comp (f j)))) * x) =
      C * Y.num (of (fun G => min (D (G.comp (side 0))) (D (G.comp (side 1)))) * (Chow.map (side 0) (Chow.map β z * K ^ m) * Chow.map (side 1) K ^ m)) := by
    induction i, j using forall_pair_of_symm_of_lt with
    | same i => simp
    | swap i j k => exact k.imp fun _ k ne D t => by simpa only [min_comm (D (AddMonoidHom.comp _ (f j)))] using k ne.symm D t
    | lt i j l =>
      obtain ⟨g, covers, r, s⟩ := pair i j l
      have mem := mem_erase.2 ⟨l.ne', mem_univ j⟩
      refine (covers.exists_eq (prod_mem_degree (s := (univ.erase i).erase j) fun j => pow_mem_degree (fr.map (f j)) m) ?_).imp fun C k _ D t => ?_
      · rw [h.total, dim, Fintype.card, ← card_erase_add_one (mem_univ i), ← card_erase_add_one mem]; ring
      rw [← k, hx i, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ mem]
      simp only [map_mul, map_pow, map_map g, mul_assoc, Chow.map_of g ((t.comp (side 0)).min (t.comp (side 1))), AddMonoidHom.comp_assoc, r, s]
  choose C k using two
  refine ⟨(∑ i, ∑ j ∈ univ.erase i, C i j) / c 0, fun D t z l => le_of_mul_le_mul_left ?_ (o 0)⟩
  have r (i j) := (t.comp (f i)).min (t.comp (f j))
  have s (i) := IsToric.sum (s := univ.erase i) fun j _ => r i j
  have := num_mono X (.sum (s := univ) fun i _ => t.comp (f i)) (((v.comp β).comp (f 0)).add (.sum (s := univ) fun i _ => s i)) (fun G => by
    obtain ⟨i, top⟩ := Finite.exists_max fun i => D (G.comp (f i))
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [← add_sum_erase _ _ (mem_univ i)]
    exact add_le_add ((l _).trans_eq (congrArg (V <| G.comp ·) (same i))) ((sum_le_sum fun j _ => le_min (top j) le_rfl).trans
      (single_le_sum (f := fun i => ∑ j ∈ univ.erase i, min (D (G.comp (f i))) (D (G.comp (f j)))) (fun _ _ => sum_nonneg fun _ _ => le_min (z _) (z _)) (mem_univ i)))) n
  rw [Chow.of_sum fun i _ => t.comp (f i), Chow.of_add ((v.comp β).comp (f 0)) (.sum fun i _ => s i), Chow.of_sum fun i _ => s i, ← Chow.map_of _ (v.comp β), ← Chow.map_of _ v] at this
  simp only [Chow.of_sum fun j _ => r _ j, ← Chow.map_of _ t, add_mul, sum_mul, map_add, map_sum, e, equal _, sum_const, card_fin, nsmul_eq_mul, Nat.cast_succ] at this
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j m => k i j (ne_of_mem_erase m).symm D t] at this
  simp only [← sum_mul] at this
  rw [mul_add, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ (o 0).ne']; linarith

variable {P B : Type} [Meets d P] {b : P → B} {val : P → Val E}

theorem exists_detect (β : E₀ →+ E) (h : ∃ s : Set E, s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ p, |val p χ - val p ψ| ≤ ε * majorant p) :
    ∃ χ : ℕ → E₀, ∀ p, (∀ k, val p (β (χ k)) = 0) → ∀ ψ, val p (β ψ) = 0 := by
  obtain ⟨s, count, near⟩ := h
  choose! g l using fun χ (j : ℕ) (k : ∃ ψ, ∀ p, |val p χ - val p (β ψ)| ≤ 1 / (j + 1) * majorant p) => k
  refine (Set.countable_iff_exists_subset_range.1 (count.image2 Set.countable_univ g)).imp fun χ sub p z ψ => abs_nonpos_iff.1 <|
    ge_of_tendsto' (by simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * majorant p)) fun j => ?_
  obtain ⟨φ, m, k⟩ := near (β ψ) (1 / (j + 1)) (by positivity)
  obtain ⟨i, e⟩ := sub (Set.mem_image2_of_mem m (Set.mem_univ j))
  have := l φ j ⟨ψ, k⟩ p; have := k p; have := z i; grind

variable [Module ℝ E]

namespace Dense
variable (W : Dense (d + m) b val Z Y) {e : P → ℝ} (div : IsDivisor e) (pos : 0 ≤ e)

variable (b) in
abbrev meet (e : P → ℝ) : Twin b → ℝ := e ∘ π 0 ⊓ e ∘ π 1

include div in
theorem isDivisor_meet : IsDivisor (meet b e) := (Twin.divisor div 0).min (Twin.divisor div 1)

include div pos

theorem down_mono {x y} (u : Under x y) : deg (cl e * W.down x) ≤ deg (cl e * W.down y) := by
  rw [← sub_nonneg, ← map_sub, ← mul_sub, ← map_sub]
  refine AddSubmonoid.closure_induction (fun x m => ?_) (by simp) (fun _ _ _ _ a b => by simpa [mul_add] using add_nonneg a b) (Subsemiring.mem_closure_iff.1 u.2)
  obtain ⟨k, Δ, p, rfl⟩ := exists_prod_of_mem_closure m
  simpa [W.down_of (IsPolytope.toric (p _))] using (Made.prod (s := univ) fun i => (isPoly_iff W.mem_units).2 ⟨_, p i, rfl⟩).nef.nonneg div pos

theorem exists_polytope (dim : d = m + 1) (fr : IsFree A) {z x} (free : IsFree z) (big : deg (cl e * W.down z * x) ≠ 0) :
    ∃ K, IsFree K ∧ Under A K ∧ 0 < deg (cl e * W.down (z * K ^ m)) := by
  by_contra! no
  refine big (null_of_toric W.mem_units W.down_of (LinearMap.congr_fun (Chow.linearMap_ext (f := deg ∘ₗ .mulLeft ℝ _ ∘ₗ W.down.toLinearMap) (g := 0) fun k Δ p => ?_)) _)
  obtain ne | rfl := ne_or_eq k m
  · obtain ⟨z, q, -, rfl⟩ := free
    simpa [Fin.prod_univ_succ, W.down_of (p _).toric, W.down_of q.toric, mul_assoc] using Meets.graded (Fin.cons e (Fin.cons (z <| val ·) fun i p => Δ i (val p))) (by omega)
  have s : IsFree (∑ i, of (Δ i)) := .sum (free_of <| p ·)
  have u := (Under.refl free.nef).mul (Under.prod (s := univ) fun i => under_trans (under_sum (of_mem_nef <| p ·) (mem_univ i)) (free_under fr s).2)
  change deg (cl e * W.down z * W.down _) = 0
  rw [mul_assoc, ← map_mul]; rw [card_fin] at u
  exact ((W.down_mono div pos u).trans (no _ (fr.add s) (free_under fr s).1)).antisymm (by simpa only [map_zero, mul_zero, zero_add] using W.down_mono div pos (.left (zero_mem _) u.1))

include W in
theorem exists_vertical {χ : ℕ → E₀} (on : ∀ p, (∀ k, val p (β (χ k)) = 0) → e p = 0) {x} (made : Made Graph.IsPoly x) (big : 0 < deg (cl e * x)) :
    ∃ V, IsToric V ∧ 0 ≤ V ∧ 0 < deg (cl (fun p => min (e p) (V ((val p).comp β))) * x) := by
  have t (k : ℕ) := ((isPolytope_partialSum χ k).nsmul k).toric
  have o (k : ℕ) : 0 ≤ k • partialSum χ k := fun _ => by simp only [Pi.smul_apply, partialSum, Pi.zero_apply]; positivity
  obtain ⟨k, l⟩ := ((tendsto_deg (fun k => div.sub (div.min (isDivisor_toric W.mem_units ((t k).comp β)))) (by simp)
    (fun i j l p => by simp only [Pi.smul_apply, partialSum]; gcongr) (.of_forall fun p => tendsto_const_nhds.congr' <| by
      refine Eventually.mono ?_ fun k l => (sub_eq_zero.2 (min_eq_left l).symm).symm
      by_cases! z : ∀ k, val p (β (χ k)) = 0
      · exact .of_forall fun k => (on p z).trans_le (o k _)
      obtain ⟨j, ne⟩ := z
      filter_upwards [eventually_gt_atTop j, (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 ne)).eventually_ge_atTop (e p)] with k l big
      simp only [Pi.smul_apply, partialSum]
      grw [nsmul_eq_mul, ← single_le_sum (by simp) (mem_range.2 l)]; exact big) made).eventually_lt_const big).exists
  exact ⟨_, t k, o k, by rwa [cl_sub, sub_mul, map_sub, sub_lt_self_iff] at l⟩

theorem le_of_toric {V} (v : IsToric V) (le : ∀ p, e p ≤ V (val p)) (o : 0 ≤ V) {u c C : ℝ} {x y} (u0 : 0 ≤ u) (zero : deg (W.closure.cl (meet b e) * W.up y) = 0)
    (h : ∀ D, IsToric D → 0 ≤ D → D ≤ V → u * Z.num (of D * x) ≤ c + C * Y.num (of (fun G => min (D (G.comp (side 0))) (D (G.comp (side 1)))) * y)) :
    u * deg (cl e * W.down x) ≤ c := by
  obtain ⟨⟨C₁, first⟩, C₂, second⟩ := And.intro (isSteady (W.down x)) (W.exists_bound (W.up y))
  refine sub_nonpos.1 (le_zero_of_small (C := u * C₁ + |C| * C₂) fun ε small _ => ?_)
  obtain ⟨D, t, z, l, near⟩ : ∃ D, IsToric D ∧ 0 ≤ D ∧ D ≤ V ∧ ∀ p, |D (val p) - e p| ≤ ε * weak p := by
    obtain ⟨D, t, near⟩ := exists_near W.mem_units small div
    exact ⟨_, (t.max .fun_zero).min v, fun _ => le_min (by simp) (o _), fun _ => min_le_right .., fun p => by have := near p; have := le p; have : 0 ≤ e p := pos p; grind⟩
  have g := isDivisor_toric W.mem_units t
  replace first := neg_le_of_abs_le (first small (g.sub div) near)
  replace second := second (v := meet b (D <| val ·) - meet b e) small ((isDivisor_meet g).sub (isDivisor_meet div)) fun x => (abs_min_sub_min_le_max ..).trans <|
    max_le ((near _).trans (by gcongr; exact x.le_weak 0)) ((near _).trans (by gcongr; exact x.le_weak 1))
  rw [map_sub, sub_mul, map_sub, zero, sub_zero] at second
  replace h := h D t z l
  simp only [← W.deg_up, ← W.deg_down, map_mul, W.up_of ((t.comp (side 0)).min (t.comp (side 1))), paired_side, W.down_of t] at h
  replace h := h.trans (add_le_add_right ((le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left second (abs_nonneg C)))) _)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, cl_sub, map_sub] at first
  linear_combination h + u * first

omit div pos in
theorem independent {S : Square b m} (eq : S.toClosure = W.closure) (h : HasPowers Y Z m β A) (fr : IsFree A)
    (sep : ∃ s : Set E, s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ p, |val p χ - val p ψ| ≤ ε * majorant p) : S.Independent (.range fun χ p => val p (β χ)) := by
  rintro e _ H div pos on ⟨ζ, rfl⟩ - big
  have dim := S.dim
  rw [eq]
  have seg : IsPolytope fun G : Val E₀ => max (G ζ) 0 := by fun_prop
  have poly {Δ} (p : IsPolytope Δ) := (isPoly_iff W.mem_units).2 ⟨Δ, p, rfl⟩
  have z := seg.comp β
  obtain ⟨_, ⟨Δ, p, -, rfl⟩, un, big⟩ := W.exists_polytope div pos dim fr (free_of z) (by rw [W.down_of z.toric]; exact big.ne')
  obtain ⟨χ, sees⟩ := exists_detect β sep
  obtain ⟨V, v, o, big⟩ := W.exists_vertical div pos (fun p k => on p (Set.forall_mem_range.2 (sees p k)))
    (by rw [map_mul, map_pow, W.down_of z.toric, W.down_of p.toric]; exact (Made.pow (poly p) m).cons (poly z)) big
  refine ⟨_, poly p, not_le.1 fun no => (exists_lt_nsmul big (Z.num (Chow.map β (of V) * (of (fun G => max (G.comp β ζ) 0) * of Δ ^ m)))).elim fun u large => ?_⟩
  obtain ⟨C, le⟩ := h.exists_le (by linarith [W.dim]) (free_of p) un v (free_of seg) u
  rw [Chow.map_of β seg.toric] at le
  have f := div.min (isDivisor_toric W.mem_units (v.comp β))
  have f0 (p) : 0 ≤ min (e p) (V ((val p).comp β)) := le_min (pos p) (o _)
  refine large.not_ge (le_trans (by rw [nsmul_eq_mul]; linarith) (W.le_of_toric f f0 (v.comp β) (fun _ => min_le_right ..) (fun _ => o _) (by positivity) ?_ le))
  simp only [map_mul, map_pow, W.up_side _ z.toric, W.up_side _ p.toric, mul_assoc] at no ⊢
  have c {Δ} (p : IsPolytope Δ) (i) := W.closure.convex (Twin.convex (poly p).convex i)
  have n := ((Made.pow (c p 0) m).mul (.pow (c p 1) m)).cons (c z 0)
  replace f := isDivisor_meet (b := b) f
  exact ((n.mono (W.closure.divisor f) (W.closure.divisor (isDivisor_meet div)) (W.closure.mono f (isDivisor_meet div)
    fun _ => min_le_min (min_le_left ..) (min_le_left ..))).trans no).antisymm (n.nonneg (W.closure.divisor f) (W.closure.nonneg f fun _ => le_min (f0 _) (f0 _)))

end Dense
end FormsAsCovers.Summit.Square
