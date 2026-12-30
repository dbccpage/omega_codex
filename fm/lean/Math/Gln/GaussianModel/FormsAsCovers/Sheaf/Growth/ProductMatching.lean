import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.RayPowers
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Growth
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Main
import Gln.GaussianModel.FormsAsCovers.Sheaf.GenericFibre.Defs

noncomputable section
namespace FormsAsCovers.Sheaf.Growth

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Pigeon
open Submodule (span subset_span span_le)
open UltraPower (diag)
open scoped Pointwise Grand.Volume

section

variable {K F G E β : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype β] {S N P W M W' M' : Set F} {Λ δ δ' : ℝ}
  {Y : Pads K E} {D : Val E → ℝ}

theorem exists_both (a b : F) : ∃ y, y ∣ a ∧ y ∣ b ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ := (exists_gcd a b).imp fun _ h => ⟨Dvd.intro _ h.1, Dvd.intro _ h.2.1, h.2.2⟩

theorem excess_copy_tens (g : 𝔖) (S V : Set F) : excess K Λ (tens ((g • ·) '' S) V) ∅ = excess K Λ (tens S V) ∅ := by simpa only [image_empty] using excess_tens_copy (K := K) (Λ := Λ) g S V ∅

theorem excess_factors [Serves K F] (fS : S.Finite) (fN : N.Finite) (fP : P.Finite) {r : ℕ} {z : Fin r → F} {y y' σ : F} {g : 𝔖} {c : ℝ} (pos : 0 < c)
    (h : ∀ s ∈ S, ∃ β : Fin r → F, (∀ t, β t ∈ N) ∧ y ∣ s - ∑ t, z t * β t) (k : ∀ s ∈ N, (∀ p ∈ insert σ P, g • s ⫫ p) ∧ g • s * σ ∈ span Kᵐᵒᵖ P ⊔ ideal K y') (V) :
    excess K (c * Λ) (tens S V) ∅ ≤ ‖y‖ + r * ‖y'‖ + (1 - ‖σ‖) + (excess K Λ (tens P V) ∅ + r * c⁻¹) := by
  lift S to Finset F using fS
  lift N to Finset F using fN
  lift P to Finset F using fP
  obtain ⟨γ, fix, sep⟩ := Volume.Sep.exists_copy (S := g • N) (T := {σ} ∪ P) (Finset.forall_mem_image.2 fun s m p o => (k s m).1 p (by simpa using o)) (g • (S ∪ .image z .univ))
  replace fix s (m : s ∈ N) : (γ * g) • s = g • s := (mul_smul ..).trans (fix _ (Finset.smul_mem_smul_finset m))
  simp only [smul_smul, Finset.smul_finset_union, Volume.sep_union, Volume.sep_union'] at sep
  generalize γ * g = γ at *
  obtain ⟨g₁, a, b⟩ := sep.1.1.exists_halves
  obtain ⟨g₂, a', b'⟩ := sep.2.2.exists_halves
  obtain ⟨e, small, unit⟩ := exists_isUnit_add K σ
  obtain ⟨w, dvd, n₁⟩ := exists_dvd_all .univ fun t => γ • z t * y'
  obtain ⟨w₂, d₁, d₂, n₂⟩ := exists_both (γ • y) w
  obtain ⟨w₃, d₃, d₄, n₃⟩ := exists_both (g₁ • w₂) (od (emb K F e))
  rw [← excess_copy_tens γ]
  refine (excess_le_of_denominator (A := (range (γ • z ·)) * (P : Set F)) (g := g₁) (y := w₃) (toFinite _) unit (forall_mem_image.2 fun s m => ?_) V).trans
    (add_le_add (by simp at n₂ n₃; grw [Finset.sum_le_sum fun t _ => rank_mul_le_right (γ • z t) y'] at n₁; simp at n₁; linarith) ?_)
  · obtain ⟨β, mem, v, eq⟩ := h s m
    have : γ • s * σ ∈ span Kᵐᵒᵖ (range (γ • z ·) * (P : Set F)) ⊔ ideal K w₂ := by
      simp only [eq_add_of_sub_eq eq, smul_add, Finset.smul_sum, smul_mul', add_mul, Finset.sum_mul, mul_assoc, fix _ (mem _)]
      refine add_mem (Submodule.mem_sup_right (d₁.mul_right _)) (sum_mem fun t o => ?_)
      obtain ⟨x, i, _, j, e⟩ := Submodule.mem_sup.1 (k _ (mem t)).2
      rw [← e, mul_add]
      exact Submodule.add_mem_sup ((span_le (p := (span Kᵐᵒᵖ (range (γ • z ·) * (P : Set F))).comap (lmul K (γ • z t)))).2
        (fun p m => subset_span (Set.mul_mem_mul (mem_range_self t) m)) i) (d₂.trans ((dvd t o).trans (mul_dvd_mul_left _ j)))
    obtain ⟨x, i, _, ⟨v, rfl⟩, eq⟩ := Submodule.mem_sup.1 this
    rw [map_add, mul_add, (commute_evenEmbedding_oddEmbedding _ (emb K F e)).eq]
    refine add_mem ?_ (Submodule.mem_sup_right (d₄.mul_right _))
    rw [← a _ (Finset.smul_mem_smul_finset m), ← b σ (by simp), ← smul_mul', ← eq, smul_add, smul_mul']
    exact Submodule.add_mem_sup (copy_mem_span g₁ i) (d₃.mul_right _)
  rw [← excess_copy_tens g₂]
  refine (excess_mono le_rfl (tens_mono (S' := tens (⋃ t, {γ • z t}) P) ?_ le_rfl) (T' := tens (tens ∅ ∅) ∅) (by simp)).trans ?_
  · rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, p, m, rfl⟩, rfl⟩
    exact mem_tens.2 ⟨_, mem_iUnion.2 ⟨t, rfl⟩, p, m, by rw [← a' _ (by simp), ← b' p m, ← smul_mul']⟩
  have := excess_tens_le' (K := K) (Λ := Λ) pos.le (tens (P : Set F) V) ∅ (⋃ t, {γ • z t})
  grw [tens_empty, excess_iUnion (S := fun t => {γ • z t}), Finset.sum_le_sum fun t _ => excess_le (K := K) (Λ := c) (S := {γ • z t}) (T := ∅) (y := 0) (inv_nonneg.2 pos.le)
    ((Rk_span_le_norm (a := 1) (by simp)).trans (by simp [pos.ne']))] at this
  rw [excess_assoc]; simpa using this

theorem eventually_apart (h : Y.Axioms) (D) (q : 0 < δ) : ∀ᶠ N in Y.sections D, ∀ᶠ i in late, ∃ (g : 𝔖) (σ y : Y.F), 1 - ‖σ‖ ≤ δ ∧ ‖y‖ ≤ δ ∧
    ∀ s ∈ N, (∀ p ∈ insert σ (od '' Y.pad (D + (2 : ℝ) • Y.H) i), g • s ⫫ p) ∧ g • s * σ ∈ span Kᵐᵒᵖ (od '' Y.pad (D + (2 : ℝ) • Y.H) i) ⊔ ideal K y := by
  obtain ⟨v, v0, st⟩ := h.stable 1 one_pos
  obtain ⟨m, small⟩ := exists_nat_one_div_lt (half_pos q)
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (half_pos q) (m + 1)
  have u := lt_min one_pos v0
  filter_upwards [Y.eventually_finite D, (Y.tendsto_sections.1 tendsto_id).2 1 one_pos (min 1 v * (θ / 2)) (by positivity)] with N f e
  filter_upwards [e, (st _ u).eventually_const_le (u := 1 - δ / 2) (by rw [min_eq_left ((one_le_div u).2 (by simp))]; simpa)] with i e big
  have apart {A : Set Y.F} (s : Y.F) : ∀ t ∈ od '' A, ev s ⫫ t := forall_mem_image.2 fun _ _ => evenEmbedding_apart_oddEmbedding ..
  obtain ⟨σ, -, rank, g, y, n, fix, k⟩ := Variety.exists_denominator (K := K) (Λ := Y.κ i * min 1 v) (θ := θ) (f.image ev) ((Y.finite_pad ((1 : ℝ) • Y.H) i).image od)
    ((Y.finite_pad (D + (2 : ℝ) • Y.H) i).image od) (forall_mem_image.2 fun s _ => image_union (od (F := Y.F)) .. ▸ apart s) (mul_pos (by simpa using Y.κ_pos i) u) (by
      refine lt_of_le_of_lt ?_ (half_lt_self θ0)
      grw [excess_le_mul ((one_le_inv₀ u).2 (by simp)), mul_inv_cancel_right₀ u.ne', inv_mul_le_iff₀ u, ← e, Pads.defect, mul_one]; rfl) m.succ_pos
  obtain ⟨γ, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even f.countable
  rw [← excess_image_oddEmbedding (Y.finite_pad ..) finite_empty, image_empty] at big
  push_cast [one_div] at big rank n small
  refine ⟨g * γ, σ, y, by linarith, by nlinarith, fun s o => ?_⟩
  rw [mul_smul, ← eq s o]
  exact (k _ ⟨s, o, rfl⟩).imp_left fun a => forall_mem_insert.2 ⟨a, fun p m => fix p (.inr m) ▸ (apart s p m).smul g⟩

def Moved (g : 𝔖) (δ : ℝ) (W M : Set F) : Prop := ∃ τ y : F, 1 - ‖τ‖ ≤ δ ∧ ‖y‖ ≤ δ ∧ ∀ s ∈ W, ∃ β ∈ M, y ∣ ev s * od τ - g • β

theorem exists_moved (h : Y.Axioms) {W U} (narrow : Narrow Y D δ W) (f : W.Finite) (u : U ∈ Y.sections D) (p : δ < δ') : ∃ M ∈ U, Moved 1 δ' W M := by
  obtain ⟨τ, y, unit, small, k⟩ := narrow
  have z := ((norm_nonneg y).trans small).trans_lt p
  obtain ⟨τ, rfl⟩ := UltraPower.mk_surjective late τ
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
  choose! b mem c e using k
  choose c' lift using fun s => UltraPower.mk_surjective late (c s)
  have := tendsto_terms (D := D) h (f.image fun s => (fun _ => ev s) * (fun n => od (τ n)) - y * c' s) (forall_mem_image.2 fun s m => by
    rw [map_sub, map_mul, map_mul, lift, ← e s m, ← ev_mk, ← oddEmbedding_mk]; exact (sub_sub_cancel _ (b s)).symm ▸ mem s m)
  obtain ⟨n, good, a, b⟩ := ((this.eventually_mem u).and <| (((UltraPower.tendsto_rank late τ).const_sub 1).eventually_le_const (u := δ') (by simpa [isUnit_iff_rank.1 unit])).and
    ((UltraPower.tendsto_rank late y).eventually_le_const (small.trans_lt p))).exists
  exact ⟨_, good, τ n, y n, a, b, fun s m => ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, by simp⟩⟩

theorem Moved.image (φ : F →ₒ G) : Moved 1 δ W M → Moved 1 δ (φ '' W) (φ '' M)
  | ⟨τ, y, a, b, h⟩ => ⟨φ τ, φ y, by rwa [φ.rank_map], by simpa, forall_mem_image.2 fun s m => have ⟨β, m, k⟩ := h s m; ⟨_, ⟨β, m, rfl⟩, by simpa using map_dvd φ k⟩⟩

theorem Moved.tens : Moved 1 δ W M → Moved 1 δ W' M' → ∃ g, Moved g (2 * δ) (tens W W') (tens M M') := by
  rintro ⟨σ, y, u, n, a⟩ ⟨σ', y', u', n', b⟩
  obtain ⟨g, e⟩ := exists_middle F
  obtain ⟨w, i, j, l⟩ := exists_both (ev y) (od y')
  refine ⟨g, ev σ * od σ', g • w, by rw [(evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_hom, norm_hom]; nlinarith [rank_le_one σ, rank_le_one σ'], by simp at l ⊢; linarith,
    tens_subset.2 fun s m s' m' => ?_⟩
  obtain ⟨⟨β, m, a⟩, β', m', b⟩ := And.intro (a s m) (b s' m')
  refine ⟨_, mul_mem_tens m m', ?_⟩
  rw [← e, ← smul_sub]
  refine map_dvd (MulSemiringAction.toRingHom 𝔖 F g) ?_
  generalize ev s * od σ = x, ev s' * od σ' = x' at *
  convert dvd_add ((i.trans (map_dvd ev a)).mul_right (od x')) ((j.trans (map_dvd od b)).mul_right (ev β)) using 1
  simp [sub_mul, (commute_evenEmbedding_oddEmbedding ..).eq]

theorem Moved.near [Serves K F] {γ g R Z ε ε' η T z₀ m σ} {d : β → Polynomial F} {Λ : Bool → K} (h : Moved γ δ W M) (f : W.Finite)
    (near : Near (.id _) R Z ε η T z₀ (fun i => (d i).map (moveHom g)) (emb K F ∘ Λ) σ) (ok : ∀ b, (σ b).natDegree ≤ m ∧ ∀ k, (σ b).coeff k ∈ span Kᵐᵒᵖ (od '' W))
    (l : ε + 2 * ((Fintype.card β + 1) * δ) ≤ ε') : ∃ (Λ : Bool → K) (θ : K) (c : Bool × Fin (m + 1) → F), (∀ j, c j ∈ span Kᵐᵒᵖ M) ∧
      Near (.id _) R Z ε' η T z₀ d (emb K F ∘ Λ) fun b => poly fun k => emb K F θ * c (b, k) := by
  obtain ⟨τ, y, a, b, k⟩ := h
  obtain ⟨g₀, e₀⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd f.countable
  obtain ⟨g₁, e₁⟩ := exists_move_on g (countable_range fun p : β × ℕ => (d p.1).coeff p.2)
  obtain ⟨g₂, e₂⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even (countable_range fun p : β × ℕ => g₀⁻¹ • g₁ • (d p.1).coeff p.2)
  let act := MulSemiringAction.toRingHom 𝔖 F
  have this (j : Bool × ℕ) : ∃ c ∈ span Kᵐᵒᵖ M, y ∣ ev (g₀⁻¹ • (σ j.1).coeff j.2) * od τ - γ • c := by
    obtain ⟨v, m, w, k, e⟩ := Submodule.mem_sup.1 <| ev_mul_mem (v := τ) (Y := span _ ((γ • ·) '' M) ⊔ ideal K y) (by
      rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
      obtain ⟨β, o, k⟩ := k s m
      exact Submodule.mem_sup.2 ⟨_, subset_span ⟨β, o, rfl⟩, _, k, by simp [show od s = _ from e₀ s m]⟩) (copy_mem_span g₀⁻¹ ((ok j.1).2 j.2))
    exact ⟨γ⁻¹ • v, by simpa [-image_smul, image_image] using copy_mem_span γ⁻¹ m, by simpa [← e] using k⟩
  choose c mem dvd using this
  obtain ⟨π, onto⟩ := exists_surjective_nat (Bool × ℕ)
  obtain ⟨_, ⟨θ, rfl⟩, -, conj⟩ := Serves.out (K := K) ((g₂ * g₀⁻¹ * g₁)⁻¹ * γ) ∅ (c ∘ π) countable_empty nofun
  refine ⟨fun b => (g₂ * g₀⁻¹ * g₁)⁻¹ • ev (g₀⁻¹ • Λ b), θ, _, fun j => Submodule.smul_mem _ (MulOpposite.op θ⁻¹.1) (mem (j.1, j.2)), ?_⟩
  convert (((near.map (act g₀⁻¹)).map ev).move (τ := od τ) (σ' := fun b => poly fun j : Fin (m + 1) => γ • c (b, j)) (by rwa [norm_hom]) b (fun b j => ?_) l).map
    (act (g₂ * g₀⁻¹ * g₁)⁻¹) using 2 with i b
  · ext j
    simp [act, show moveHom g _ = _ from e₁ _ ⟨(i, j), rfl⟩, show ev _ = _ from e₂ _ ⟨(i, j), rfl⟩, mul_smul]
  · simp [act]
  · rename_i b
    rw [map_poly]; congr 1; funext k
    obtain ⟨n, e⟩ := onto (b, k)
    have : emb K F θ * c (π n) = _ • c (π n) * emb K F θ := conj n
    rw [e] at this
    rw [smul_eq, ← mul_assoc, this, mul_assoc, ← map_mul]; simp [act, mul_smul]
  rw [coeff_poly, Polynomial.coeff_map, Polynomial.coeff_map]
  split_ifs
  exacts [dvd (b, j), by simp [Polynomial.coeff_eq_zero_of_natDegree_lt ((ok b).1.trans_lt (show m < j by omega))]]

theorem tendsto_move (J : GaussianFoundations.Site ↪ GaussianFoundations.Site) : Tendsto (move J '' ·) (Y.sections D) (Y.sections D) := fun _ u =>
  ((Y.eventually_finite D).and (Y.eventually_span u)).mono fun _ ⟨f, h⟩ => have ⟨g, e⟩ := exists_move_on J f.countable
    h g⁻¹ _ (f.image _) (by rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact subset_span (by simpa [e s m]))

end

variable {K k EB EY EX : Type} [OpField K] [OpField k] [Consts K k] [AddCommGroup EB] [Module ℚ EB] [AddCommGroup EY] [Module ℚ EY]
  [AddCommGroup EX] [Module ℚ EX] {dB dY dX : ℕ} {B : Variety K EB dB} {Y : Variety k EY dY} {X : Variety K EX dX} (T : Same.TotalSpaceStructure B Y X) {Λ δ ε : ℝ}

def sums (V : Set Y.F) (D : Val EB → ℝ) : AddSubgroup X.Lim := .closure (image2 (T.onX · * T.up ·) V (B.𝒜 D))

structure Fixed where
  j : k →ₒ B.F
  i : Y.F →ₒ X.F
  u : B.F →ₒ X.F
  onX (s) : T.onX s = diag late (i s)
  up : T.up = UltraPower.map late u
  square (c) : i (emb k _ c) = u (j c)
  const (a) : u (emb K _ a) = emb K _ a
  left (C : Finset k) {θ : ℝ} : 0 < θ → ∃ D, IsPolytope D ∧ ∃ σ, ∀ c ∈ C, ∃ β ∈ B.𝒜 D, ‖diag late (j c) - σ * β‖ ≤ θ

namespace Fixed

variable {T} (𝔉 : Fixed T)

theorem exists_factors {A : Set Y.F} (f : A.Finite) (p : 0 < Λ) (h : excess k Λ A ∅ < δ) (one : δ ≤ 1) : ∃ D, IsPolytope D ∧ ∀ U ∈ B.sections D, ∃ M ∈ U,
    ∃ (z : Fin ⌈Λ⌉₊ → X.F) (y : X.F), ‖y‖ ≤ δ ∧ ∀ a ∈ A, ∃ β : _ → B.F, (∀ t, β t ∈ M) ∧ y ∣ 𝔉.i a - ∑ t, z t * 𝔉.u (β t) := by
  have := f.fintype
  obtain ⟨y, ρ, ρ0, few, lt⟩ := exists_of_excess_lt h
  rw [Submodule.span_empty, bot_sup_eq] at few
  obtain ⟨z, -, zero⟩ := exists_generators (n := ⌈Λ⌉₊) (Submodule.fg_span f) (by positivity) (few.trans (ENNReal.ofReal_le_natCast.2 (by nlinarith [Nat.le_ceil Λ, norm_nonneg y])))
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Fintype.card A * (1 + ⌈Λ⌉₊ * 2))
  have this (a : A) : ∃ (c : _ → k) (w : Y.F), ‖a.1 - (∑ t, z t * emb k _ (c t) + y * w)‖ ≤ θ := by
    obtain ⟨e, l, m⟩ := exists_of_Rk_lt (((Rk.mono_left (Submodule.span_mono (singleton_subset_iff.2 a.2))).trans_eq zero).trans_lt (ENNReal.ofReal_pos.2 θ0))
    obtain ⟨_, m, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
    exact ⟨(c · |>.unop), w, by simp only [smul_eq] at e; rw [e, sub_sub_cancel]; exact (rank_mul_le_right ..).trans (by simpa using l.le)⟩
  choose c w near using this
  obtain ⟨D, poly, σ, all⟩ := 𝔉.left (.image₂ c .univ .univ) θ0
  obtain ⟨σ, rfl⟩ := UltraPower.mk_surjective late σ
  choose β mem close using fun j : A × _ => (UltraPower.mk_surjective late).exists.1 (all (c j.1 j.2) (Finset.mem_image₂_of_mem (by simp) (by simp)))
  refine ⟨D, poly, fun U u => ?_⟩
  obtain ⟨n, u, close⟩ := (((tendsto_terms B.axioms (finite_range β) (forall_mem_range.2 mem)).eventually_mem u).and <| eventually_all.2 fun j : A × _ =>
    (UltraPower.tendsto_rank late ((fun _ => 𝔉.j (c j.1 j.2)) - σ * β j)).eventually_le_const (u := 2 * θ) (by rw [map_sub, map_mul]; exact (close j).trans_lt (by linarith))).exists
  let err (a : A) := 𝔉.i (a.1 - (∑ t, z t * emb k _ (c a t) + y * w a)) + ∑ t, 𝔉.i (z t) * 𝔉.u (𝔉.j (c a t) - σ n * β (a, t) n)
  have tiny a : ‖err a‖ ≤ θ + ∑ _ : Fin ⌈Λ⌉₊, 2 * θ := norm_add_le_of_le ((𝔉.i.rank_map _).trans_le (near a))
    (norm_sum_le_of_le _ fun t _ => (rank_mul_le_right ..).trans ((𝔉.u.rank_map _).trans_le (close (a, t))))
  obtain ⟨v, dvd, l⟩ := exists_dvd_all .univ err
  obtain ⟨x, d₁, d₂, l'⟩ := exists_both (𝔉.i y) v
  grw [Finset.sum_le_sum fun a _ => tiny a] at l
  refine ⟨_, u, fun t => 𝔉.i (z t) * 𝔉.u (σ n), x, by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, 𝔉.i.rank_map] at l l'; linarith,
    fun a m => ⟨_, fun t => ⟨_, ⟨(⟨a, m⟩, t), rfl⟩, rfl⟩, ?_⟩⟩
  convert dvd_add (d₁.mul_right (𝔉.i (w ⟨a, m⟩))) (d₂.trans (dvd ⟨a, m⟩ (by simp))) using 1
  simp [err, 𝔉.square, mul_sub, mul_assoc]; abel

theorem exists_ray (e : ℝ → ℕ) (pos : 0 < δ) (one : δ ≤ 1) : ∃ e', ∀ n : ℕ, ∀ᶠ V in Y.sections (n • Y.H), ∃ P, Set.Finite P ∧ Narrow Y.toPads ((δ / 3) • Y.H) (δ / 3) P ∧
    ∃ D, IsPolytope D ∧ ∀ {H}, D ≤ H → Grows B.toPads H e → ∀ᶠ M in B.sections (n • H), ∃ Q, Set.Finite Q ∧ Narrow B.toPads ((δ / 3) • H) (δ / 3) Q ∧
      ∃ μ ≥ 1, ∃ R : Ray K X.F e' μ δ, R.prod ⊆ tens (𝔉.i '' P) (𝔉.u '' Q) ∧ excess K ((n + 2) ^ e' * μ) (tens (𝔉.i '' V * 𝔉.u '' M) R.prod) ∅ ≤ 5 * δ := by
  obtain ⟨e₀, fibre⟩ := exists_grows Y.axioms Y.polytope one_pos (one_smul ..).le
  obtain ⟨c, big⟩ := pow_unbounded_of_one_lt (4 / δ) one_lt_two
  have third : 0 < δ / 3 := by positivity
  refine ⟨c + e (δ / 3) + (e₀ (δ / 3) + e (δ / 3)), fun n => ?_⟩
  filter_upwards [Y.eventually_finite _, fibre _ third n] with V fV ⟨μ, μ1, P, narrow, few⟩
  have n0 := n.cast_nonneg (α := ℝ)
  have Λ1 : 1 ≤ (n + 2 : ℝ) ^ e₀ (δ / 3) * μ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) μ1
  generalize eΛ : (n + 2 : ℝ) ^ e₀ (δ / 3) * μ = Λ at Λ1 few
  obtain ⟨D, poly, factors⟩ := 𝔉.exists_factors (finite_tens fV (finite_prod P)) (by positivity) (few.trans_lt (by linarith)) one
  refine ⟨_, finite_prod P, narrow, _, poly.add (B.polytope.natCast_smul 2), fun {H} le grows => ?_⟩
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt pos (⌈Λ⌉₊ + 1)
  obtain ⟨C, late, z, y, norm, all⟩ := factors _ (B.eventually_mul ((B.eventually_finite _).and (eventually_apart B.axioms (D + n • H) θ0)))
  filter_upwards [B.eventually_finite _, (tendsto_move GaussianFoundations.TestsBoundedBy.even).eventually late] with M fM ⟨fin, apart⟩
  obtain ⟨t, ⟨g, σ, y', rank, norm', frac⟩, ν, ν1, Q, narrow', few'⟩ := (apart.and <| (((tendsto_move GaussianFoundations.TestsBoundedBy.odd).comp (B.tendsto_pad (D + n • H + (2 : ℝ) • B.H))).mono_right
    (B.sections_mono fun G => by have := le G; simp at this ⊢; linarith)).eventually (grows _ third (n + 1))).exists
  obtain ⟨R, sub⟩ := P.exists_tens (K := K) Q 𝔉.i 𝔉.u (by positivity) (by positivity) pos fun {V _ Λ _ _} a b u v o => by
    let _ : Consts B.F X.F := ⟨𝔉.u⟩
    refine ((T.disjoint a u).trans ?_).trans (le_excess_tens 𝔉.const (a.image 𝔉.i) b u v o)
    simpa [𝔉.onX, image_image] using @excess_image_le B.F X.F _ _ _ Λ B.Lim X.Lim _ _ ⟨T.up⟩ (diag _).toRingHom (diag _).toRingHom
      (fun a => show _ = T.up _ by rw [𝔉.up]; exact (UltraPower.map_diag ..).symm) (𝔉.i '' V) ∅
  refine ⟨_, finite_prod Q, narrow', _, le_max_left .., raise R (by positivity) le_add_self, sub, ?_⟩
  have count := excess_factors (K := K) (Λ := ((n + 1 : ℕ) + 2) ^ e (δ / 3) * ν) (c := 2 * Λ / δ) (z := z) (y := y) (y' := 𝔉.u y') (σ := 𝔉.u σ) (g := g)
    (finite_tens ((fV.image 𝔉.i).mul (fM.image 𝔉.u)) ((finite_prod P).image 𝔉.i)) (fin.image 𝔉.u) (((B.finite_pad (D + n • H + (2 : ℝ) • B.H) t).image od).image 𝔉.u) (by positivity)
    (fun s m => by
      obtain ⟨_, ⟨_, ⟨v, a, rfl⟩, _, ⟨w, b, rfl⟩, rfl⟩, _, ⟨r, o, rfl⟩, rfl⟩ := mem_tens.1 m
      obtain ⟨β, mem, dvd⟩ := all _ (mul_mem_tens a o)
      exact ⟨fun t => 𝔉.u (β t * ev w), fun t => ⟨_, mul_mem_mul (mem t) ⟨w, b, rfl⟩, rfl⟩, by
        simpa [sub_mul, Finset.sum_mul, mul_assoc, (commute_evenEmbedding_oddEmbedding (𝔉.u w) _).eq] using dvd.mul_right (ev (𝔉.u w))⟩)
    (forall_mem_image.2 fun s m => by
      obtain ⟨x, k, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (frac s m).2
      rw [← image_insert_eq, ← map_smul, ← map_mul, ← e, map_add]
      exact ⟨forall_mem_image.2 fun p o => 𝔉.u.apart (𝔉.u.apart ((frac s m).1 p o).symm).symm,
        Submodule.add_mem_sup (map_mem_span (.id K) 𝔉.u.toRingHom.toAddMonoidHom (by simp [𝔉.const]) k) (by simp)⟩) (𝔉.u '' Q.prod)
  replace few' := (excess_image_le (.id K) 𝔉.u.toRingHom 𝔉.const _ _).trans few'
  erw [image_tens 𝔉.u, image_empty] at few'
  have last : ⌈Λ⌉₊ * (2 * Λ / δ)⁻¹ ≤ δ := by grw [Nat.ceil_le_two_mul (by linarith)]; field_simp; rfl
  grw [𝔉.u.rank_map, 𝔉.u.rank_map, norm, norm', rank, last] at count
  refine (excess_mono ?_ (tens_mono le_rfl sub) (T' := tens ∅ (tens ∅ ∅)) (by simp)).trans <| (excess_assoc ..).ge.trans <|
    (excess_mono le_rfl le_rfl (empty_subset _)).trans (count.trans ((add_le_add le_rfl (add_le_add few' le_rfl)).trans (by linarith)))
  calc _ = 4 / δ * (n + 3) ^ e (δ / 3) * (n + 2) ^ e₀ (δ / 3) * (μ * ν / 2) := by rw [← eΛ]; push_cast; ring
    _ ≤ (n + 2) ^ c * ((n + 2) ^ 2) ^ e (δ / 3) * (n + 2) ^ e₀ (δ / 3) * max 1 (μ * ν / 2) := by grw [big.le, ← le_max_right]; gcongr <;> nlinarith
    _ = _ := by generalize (n + 2 : ℝ) = x; ring

theorem exists_terms {V D x} (m : x ∈ sums T V D) : ∃ s, UltraPower.mk late s = x ∧ ∃ S : Set (ℕ → B.F), S.Finite ∧ (∀ b ∈ S, UltraPower.mk late b ∈ B.𝒜 D) ∧
    ∀ n, s n ∈ span Kᵐᵒᵖ (𝔉.i '' V * 𝔉.u '' ((· n) '' S)) := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨s, m, b, o, rfl⟩ := m
    obtain ⟨b, rfl⟩ := UltraPower.mk_surjective late b
    exact ⟨(fun _ => 𝔉.i s) * (𝔉.u <| b ·), by rw [map_mul]; simp [𝔉.onX, 𝔉.up], {b}, by simp, by simpa, fun n => subset_span ⟨_, ⟨s, m, rfl⟩, _, ⟨_, ⟨b, rfl, rfl⟩, rfl⟩, rfl⟩⟩
  | zero => exact ⟨0, map_zero _, ∅, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨s, rfl, S, f, a, m⟩, t, rfl, S', f', b, m'⟩ := And.intro a b
    exact ⟨s + t, map_add .., _, f.union f', fun x => Or.rec (a x) (b x), fun n => add_mem (Submodule.span_mono (by gcongr; simp) (m n)) (Submodule.span_mono (by gcongr; simp) (m' n))⟩
  | neg _ _ a => obtain ⟨s, rfl, h⟩ := a; exact ⟨-s, map_neg .., by simpa using h⟩

include 𝔉 in
theorem exists_matching [Algebra ℚ K] {c} (hard : RamanujanBound.HardWith (lin K) c) (e : ℝ → ℕ) (β : Type) [Fintype β] (a Z : ℕ) (hε : 0 < ε) : ∃ R : ℕ, ∀ᶠ V in Y.sections (a • Y.H), 1 ∈ V →
    ∀ U ∈ Y.sections (ε • Y.H), ∃ W ∈ U, ∃ D, IsPolytope D ∧ ∀ {H} {J : ℕ} (d : β → Polynomial X.Lim), 0 ≤ H → D ≤ H → Grows B.toPads H e → R ≤ J →
      (∀ i j, (d i).coeff j ∈ sums T V (a • H)) → ∃ M : Matching R ε (Z * J) d, ∃ θ ∈ B.𝒜 0, ∀ b,
        M.Λ b ∈ T.up '' B.𝒜 0 ∧ (M.σ b).natDegree ≤ ε * J ∧ ∀ j, ∃ x ∈ sums T W (ε • H), (M.σ b).coeff j = T.up θ * x := by
  obtain ⟨θ, hθ, θ₁, θ₂⟩ : ∃ θ > (0 : ℝ), θ ≤ 1 ∧ θ ≤ ε / 2 := ⟨min 1 (ε / 2), by positivity, by simp⟩
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hθ (40 * (Fintype.card β + 1))
  have pos := mul_nonneg (Fintype.card β).cast_nonneg hδ.le
  obtain ⟨e', rays⟩ := 𝔉.exists_ray e hδ (by linarith)
  obtain ⟨l, R, near⟩ := exists_near c e' a Z β hθ θ₁
  refine ⟨R, ?_⟩
  filter_upwards [Y.eventually_finite _, (tendsto_power Y.axioms _ l).eventually (mul_smul l a Y.H ▸ rays (l * a))] with V fV ⟨P, fP, narrow, D, poly, rays⟩ one U u
  obtain ⟨W, ⟨fW, u⟩, first⟩ := exists_moved (δ' := δ) Y.axioms narrow fP
    ((Y.eventually_finite _).and (tendsto_move GaussianFoundations.TestsBoundedBy.even (Y.sections_mono (smul_le_smul_of_nonneg_right (by linarith) Y.H_nonneg) u))) (by linarith)
  have := fW.fintype
  refine ⟨ev '' W, u, D, poly, fun {H J} d hH le grows big mem => ?_⟩
  obtain ⟨z, long, near⟩ := near J big
  choose d' eq _ terms using fun i => Pigeon.exists_lift (UltraPower.mk late) (d i) (by exact ⟨∅, by simp⟩) fun j => 𝔉.exists_terms (mem i j)
  obtain rfl := funext eq
  choose S fin sec terms using terms
  let M n := (· n) '' insert 1 (⋃ i, ⋃ j ∈ (d' i).support, S i j)
  replace rays := ((tendsto_power B.axioms _ l).comp (tendsto_terms (D := a • H) B.axioms
    ((finite_iUnion fun i => (d' i).support.finite_toSet.biUnion fun j _ => fin i j).insert 1) (forall_mem_insert.2
      ⟨by simpa only [map_one] using B.𝒜_mono (nsmul_nonneg hH a) (B.const_mem 1), by simp only [mem_iUnion]; exact fun b ⟨i, j, _, m⟩ => sec i j b m⟩))).eventually
    (mul_smul l a H ▸ rays le grows)
  obtain ⟨b, sec, lim⟩ := Pads.exists_limit (X := B.toPads) (D := fun j : Option Bool ⊕ (Bool × Fin (⌊θ * J⌋₊ + 1)) × W => j.elim 0 fun _ => ε • H)
    (P := fun η n c => ∃ i : _ × _, Near (.id _) R z ε η i.1 i.2 (fun i => (d' i).map (Pi.evalRingHom (fun _ => X.F) n)) (fun b => 𝔉.u (c (.inl b)))
      fun b => Pigeon.poly fun k => 𝔉.u (c (.inl none)) * ∑ w : W, 𝔉.i (ev w.1) * 𝔉.u (c (.inr ((b, k), w)))) (fun l => .imp fun _ h => h.mono l) fun U u η hη => by
      filter_upwards [rays] with n ⟨Q, fQ, narrow, μ, hμ, r, sub, few⟩
      have fM : (M n).Finite := ((finite_iUnion fun i => (d' i).support.finite_toSet.biUnion fun j _ => fin i j).insert 1).image _
      let N := ⋃ i : Option β, range (i.elim 1 fun i => (d' i).map (Pi.evalRingHom (fun _ => X.F) n)).coeff
      have inside : N ⊆ span Kᵐᵒᵖ (𝔉.i '' V * 𝔉.u '' M n) := iUnion_subset fun i => range_subset_iff.2 fun j => by
        obtain _ | i := i
        · rw [Option.elim, Polynomial.coeff_one]
          split; exacts [subset_span ⟨_, ⟨1, one, rfl⟩, _, ⟨_, ⟨1, .inl rfl, rfl⟩, rfl⟩, by simp⟩, zero_mem _]
        by_cases o : j ∈ (d' i).support
        · exact mem_of_eq_of_mem (Polynomial.coeff_map ..) (Submodule.span_mono (mul_subset_mul_left (image_mono (image_mono fun b m =>
            .inr (mem_iUnion.2 ⟨i, mem_biUnion o m⟩)))) (terms i j n))
        · simp [Polynomial.notMem_support_iff.1 o]
      have pow l : power N l ⊆ span Kᵐᵒᵖ (𝔉.i '' power V l * 𝔉.u '' power (M n) l) := by
        induction l with
        | zero => exact subset_span.trans' (by simp [power])
        | succ l ih => simpa only [power_succ, image_tens, tens_mul] using tens_subset_span inside ih
      obtain ⟨g, O, z₀, Λ, σ, near, -, ok⟩ := near (N := N) (r.weaken (δ := 5 * δ) (by linarith)) hard hμ (by linarith) (finite_iUnion fun _ => Polynomial.finite_range_coeff _)
        (fun i k => mem_iUnion.2 ⟨i, k, rfl⟩) ((excess_le_of_span (tens_subset_span (pow l) subset_span) (empty_subset _)).trans few) hη
      obtain ⟨C, good, second⟩ := exists_moved (δ' := δ) B.axioms narrow fQ (tendsto_move GaussianFoundations.TestsBoundedBy.odd (B.eventually_span
        (B.sections_mono (smul_le_smul_of_nonneg_right (by linarith) hH) (iInter_mem.2 fun j => u (.inr j) : _ ∈ B.sections (ε • H))))) (by linarith)
      obtain ⟨γ, moved⟩ := (first.image 𝔉.i).tens (second.image 𝔉.u)
      obtain ⟨Λ, t, c, mem, near⟩ := moved.near (ε' := ε) (finite_tens (fP.image _) (fQ.image _)) near
        (fun b => ⟨(ok b).1, fun k => Submodule.span_mono (image_mono sub) ((ok b).2 k)⟩) (by linarith)
      let Φ : (W → B.F) →ₗ[Kᵐᵒᵖ] X.F := ⟨⟨fun b => ∑ w : W, 𝔉.i (ev w.1) * 𝔉.u (b w), by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Finset.sum_mul, mul_assoc, 𝔉.const]⟩
      choose b o e using fun j => span_le (p := (Submodule.pi univ fun _ => span Kᵐᵒᵖ (od '' C)).map Φ).2 (tens_subset.2 <| forall_mem_image.2 fun w m => forall_mem_image.2 fun b o =>
        ⟨Pi.single ⟨w, m⟩ (od b), fun v _ => by rw [Pi.single_apply]; split; exacts [subset_span ⟨b, o, rfl⟩, zero_mem _],
          (Fintype.sum_eq_single (⟨w, m⟩ : W) fun _ n => by simp [n]).trans (by simp)⟩) (mem j)
      obtain rfl := funext e
      refine ⟨Sum.elim (fun o => emb K _ (o.elim t Λ)) fun j => b j.1 j.2, Sum.forall.2 ⟨fun o => B.one_mem_sections (B.eventually_span (u (.inl o))) 1 _ (by simp) ?_,
        fun j => mem_iInter.1 (good 1 _ (by simp) (by simpa using! o j.1 j.2 trivial)) j⟩, (O, z₀), by simpa only [Sum.elim_inl, 𝔉.const] using! near⟩
      simpa using Submodule.smul_mem (span Kᵐᵒᵖ (1 : Set B.F)) (MulOpposite.op (o.elim t Λ)) (subset_span Set.one_mem_one)
  obtain ⟨O, z₀, near⟩ := exists_index (R := R) (Z := z) (ε := ε) (d := d') (Λ := fun t n => 𝔉.u (b (.inl t) n))
    (σ := fun t => Pigeon.poly fun k => (𝔉.u <| b (.inl none) ·) * ∑ w : W, (fun _ => 𝔉.i (ev w.1)) * (𝔉.u <| b (.inr ((t, k), w)) ·)) fun η p =>
      (lim η p).mono fun n h => h.imp fun _ h => near_map.1 (by simp only [map_poly, map_mul, map_sum]; exact h)
  have up (s : ℕ → B.F) : UltraPower.mk late (𝔉.u <| s ·) = T.up (.mk late s) := by rw [𝔉.up, UltraPower.map_mk]
  refine ⟨(near_map.2 near).matching long, _, sec (.inl none), fun t => ⟨⟨_, sec (.inl t), (up _).symm⟩, ?_, fun j => ?_⟩⟩
  · exact ((Nat.le_floor_iff (by positivity)).1 (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_monomial_le _).trans k.is_le))).trans (by gcongr; linarith)
  simp only [Near.matching, map_poly, coeff_poly, map_mul, map_sum, up, UltraPower.mk_const, ← 𝔉.onX]
  split; exacts [⟨_, sum_mem fun w _ => AddSubgroup.subset_closure (mem_image2_of_mem ⟨_, w.2, rfl⟩ (sec (.inr _))), rfl⟩, ⟨0, by simp⟩]

end Fixed
end FormsAsCovers.Sheaf.Growth
