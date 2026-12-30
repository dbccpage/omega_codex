import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes
import Gln.GaussianModel.AllRanks.Variety.Rays

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter
open scoped Pointwise

variable {K F E : Type} [OpField K] [OpField F] [AddCommGroup E] [Module ℚ E] {Y : Pads K E} {D D' H : Val E → ℝ} {δ δ' t μ Λ : ℝ} {N : Set Y.F} {e e' : ℕ}

theorem Narrow.mono (h : Narrow Y D δ N) (p : D ≤ D') (q : δ ≤ δ') : Narrow Y D' δ' N :=
  let ⟨σ, y, u, l, h⟩ := h; ⟨σ, y, u, l.trans q, fun s m => (h s m).imp fun _ => And.imp_left (Y.𝒜_mono p ·)⟩

theorem Narrow.of_moves (h : Y.Moves D t δ N) : Narrow Y (D + t • Y.H) δ N := let ⟨σ, _, u, y, h⟩ := h; ⟨σ, y, u, h⟩

namespace Pigeon

def raise [Consts K F] (r : Ray K F e μ δ) (p : 0 ≤ μ) (l : e ≤ e') : Ray K F e' μ δ :=
  { r with rich := fun h => (r.rich h).trans (excess_mono (by gcongr; simp) le_rfl le_rfl) }

theorem exists_corner {s : Finset E} (ne : s.Nonempty) (pos : ∀ G : Val E, 0 ≤ s.sup' ne G) {n : ℕ} {ψ : E} (h : ∀ G : Val E, G ψ ≤ (n + 1) * s.sup' ne G) :
    ∃ m : s → Fin (n + 2), ∀ G : Val E, G (ψ - ∑ i, (m i).1 • i.1) ≤ s.card * s.sup' ne G := by
  obtain ⟨c, p, e, one⟩ := Toric.exists_mean (s := s) (a := id) (ψ := (n + 1 : ℚ)⁻¹ • ψ) fun G => (Finset.le_sup'_iff ne).1 <| by
    rw [map_rat_smul, Rat.smul_def]; push_cast; exact (inv_mul_le_iff₀ (by positivity)).2 (h G)
  have z i : 0 ≤ (n + 1) * c i := mul_nonneg (by positivity) (p i)
  refine ⟨fun i => ⟨⌊(n + 1) * c i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)⟩, fun G => ?_⟩
  · push_cast; exact mul_le_of_le_one_right (by positivity) (one ▸ Finset.single_le_sum (fun i _ => p i) i.2)
  rw [← (eq_inv_smul_iff₀ (by positivity)).1 e, Finset.smul_sum, Finset.sum_coe_sort s fun i => ⌊(n + 1) * c i⌋₊ • i, ← Finset.sum_sub_distrib, map_sum, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i m => ?_
  rw [smul_smul, id, ← Nat.cast_smul_eq_nsmul ℚ, ← sub_smul, map_rat_smul, Rat.smul_def]
  exact (mul_le_mul_of_nonneg_left (s.le_sup' G m) (Rat.cast_nonneg.2 (sub_nonneg.2 (Nat.floor_le (z i))))).trans
    (mul_le_of_le_one_left (pos G) (mod_cast (Nat.self_sub_floor_lt_one ((n + 1) * c i)).le))

theorem excess_units {α : Type} [Fintype α] (φ : α → E) {S : Set Y.F} (f : S.Finite) (h : ∀ s ∈ S, ∃ a, ∃ t ∈ N, Y.x (φ a) * t = s) {c : ℝ} (p : 0 < c) :
    excess K (c * Λ) S ∅ ≤ excess K Λ N ∅ + Fintype.card α * c⁻¹ := by
  refine (excess_image_oddEmbedding f finite_empty).ge.trans ((excess_mono le_rfl (image_subset_iff.2 fun s m => ?_) (by simp)).trans
    ((excess_tens_le' p.le N ∅ (⋃ a, {Y.x (φ a)})).trans (add_le_add le_rfl ((excess_iUnion ..).trans ?_))))
  · obtain ⟨a, t, k, rfl⟩ := h s m
    exact mem_tens.2 ⟨_, mem_iUnion.2 ⟨a, rfl⟩, t, k, by simp⟩
  refine (Finset.sum_le_sum fun a _ => excess_le (y := 0) (inv_nonneg.2 p.le) ((Rk_span_le_norm (a := 1) (by simp)).trans (by simp [p.ne']))).trans (by simp)

end Pigeon
open Pigeon

theorem exists_bounds (r : ℕ) (e : ℝ → ℕ) : ∃ e' : ℝ → ℕ, ∀ {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {Y : Pads K E} {H : Val E → ℝ} {t : ℝ}
    {s : Finset E} (ne : s.Nonempty), Y.Axioms → s.card ≤ r → (H = fun G : Val E => s.sup' ne G) → 0 < t → t • Y.H ≤ H →
    (∀ δ > 0, ∀ᶠ i in late, ∃ μ ≥ 1, ∃ R : Ray K Y.F (e δ) μ δ, Narrow Y (δ • H) δ R.prod ∧ excess K (2 ^ e δ * μ) (tens (Y.pad (r • H) i) R.prod) ∅ ≤ δ) →
    Grows Y H e' := by
  refine ⟨fun δ => r + ⌈3 / δ⌉₊ + e (δ / 3), fun {K E} _ _ _ Y H t s ne h card eH ht le rays δ hδ n => ?_⟩
  have pos : 0 ≤ H := fun G => (mul_nonneg ht.le (Y.H_nonneg G)).trans (le G)
  filter_upwards [Y.eventually_finite _, h.eventually_denominator _ ht (show 0 < δ / 3 by positivity)] with N f d
  obtain ⟨i, ⟨μ, l, R, narrow, few⟩, grid, _, -, ⟨σ, rfl⟩, g, y, small, k⟩ :=
    ((rays (δ / 3) (by positivity)).and ((s.eventually_all.2 fun φ _ => Y.mem_grid φ).and d)).exists
  have δ3 : δ / 3 ≤ δ := by linarith
  refine ⟨μ, l, raise (R.weaken δ3) (by linarith) le_add_self, narrow.mono (smul_le_smul_of_nonneg_right δ3 pos) δ3, ?_⟩
  classical
  have fin : R.prod.Finite := (List.prod_induction Set.Finite (fun _ _ => .mul) finite_one (List.forall_mem_map.2 fun k _ => R.finite k)).subset
    (R.prod_subset (L := R.trivial.toFinset.toList) (by simp))
  have := excess_units (fun m : s → Fin (n + 2) => ∑ i, (m i).1 • i.1) (N := tens (Y.pad (r • H) i) R.prod) (Λ := 2 ^ e (δ / 3) * μ) (c := (n + 2) ^ r * (3 / δ))
    (finite_tens (Y.finite_pad (n • H + t • Y.H) i) fin) (fun x m => by
      obtain ⟨_, ⟨_, ⟨ψ, ⟨a, b⟩, rfl⟩, u, hu, rfl⟩, v, hv, rfl⟩ := mem_tens.1 m
      subst eH
      obtain ⟨m, c⟩ := exists_corner ne pos (n := n) (ψ := ψ) fun G => (b G).trans ((add_le_add le_rfl (le G)).trans (by simp [add_mul]))
      exact ⟨m, _, mul_mem_tens ⟨_, ⟨_, ⟨sub_mem a (sum_mem fun j _ => nsmul_mem (grid _ j.2) _), fun G => (c G).trans
        (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) (pos G))⟩, rfl⟩, u, hu, rfl⟩ hv,
        by simp only [map_mul, Y.ev_x, ← mul_assoc, ← Y.x.map_add_eq_mul, add_sub_cancel]⟩) (by positivity)
  have two : (2 : ℝ) ≤ n + 2 := by simp
  have last : Fintype.card (s → Fin (n + 2)) * ((n + 2) ^ r * (3 / δ))⁻¹ ≤ δ / 3 := calc
    _ ≤ (n + 2) ^ r * ((n + 2) ^ r * (3 / δ))⁻¹ := by gcongr; simpa using pow_le_pow_right₀ (one_le_two.trans two) card
    _ = _ := by field_simp
  refine (excess_le_of_denominator f σ.isUnit k R.prod).trans ((add_le_add small ((excess_mono ?_ le_rfl le_rfl).trans this)).trans (by linarith))
  rw [pow_add, pow_add, ← mul_assoc]; gcongr
  exact (Nat.le_ceil _).trans (mod_cast (Nat.lt_pow_self (by omega)).le)

theorem exists_grows (h : Y.Axioms) (p : IsPolytope H) (ht : 0 < t) (le : t • Y.H ≤ H) : ∃ e, Grows Y H e := by
  obtain ⟨s, ne, eH⟩ := p
  have this δ (hδ : 0 < δ) : ∃ e, ∀ᶠ i in late, ∃ μ ≥ 1, ∃ R : Ray K Y.F e μ δ, Narrow Y (δ • H) δ R.prod ∧
      excess K (2 ^ e * μ) (tens (Y.pad (s.card • H) i) R.prod) ∅ ≤ δ := by
    obtain ⟨e, C, k⟩ := h.exists_ray (s.card • H) (h.eventually_move 0 (mul_pos hδ ht) hδ) hδ
    obtain ⟨c, l⟩ := pow_unbounded_of_one_lt C one_lt_two
    exact ⟨e + c, ((h.tendsto_pad _).eventually k).mono fun i ⟨μ, m, R, u, few⟩ => ⟨μ, m, raise R (by linarith) le_self_add,
      (Narrow.of_moves u).mono (by simpa [mul_smul] using smul_le_smul_of_nonneg_left le hδ.le) le_rfl,
      (excess_mono (by gcongr; exact l.le.trans (by gcongr <;> simp)) le_rfl le_rfl).trans few⟩⟩
  choose! e k using this
  exact (exists_bounds s.card e).imp fun _ g => g ne h le_rfl eH ht le k

end FormsAsCovers.Sheaf
