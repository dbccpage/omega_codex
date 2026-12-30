import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Defs

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
variable {K E F F' : Type} [OpField K] [OpField E] [OpField F] [OpField F'] {x : E →ₒ F} {δ δ' r r' : ℝ} {ω ω' : ℕ → ℝ}

theorem apart_even_odd₂ (a : E) (b : F) : ev a ⫫ od b := (lies_move _ (Nominal.lies _)).apart (lies_move _ (Nominal.lies _)) (by simpa using disjoint_halves)

theorem norm_even_mul_odd (a b : F) : ‖ev a * od b‖ = ‖a‖ * ‖b‖ := by rw [(apart_even_odd₂ a b).rank_mul, norm_hom, norm_hom]

theorem eventually_rank_le {c : ℕ → E} (h : UltraPower.mk late c = 0) (p : 0 < r) : ∀ᶠ m in late, ‖c m‖ ≤ r :=
  (UltraPower.tendsto_rank late c).eventually_le_const (by simpa [h])

def Small (x : E →ₒ F) (δ r : ℝ) (z : F) : Prop := ∃ c : E, ‖c‖ ≤ r ∧ ‖z - z * x c‖ ≤ δ

namespace Small
variable {z z' : F}

theorem weaken (h : Small x δ r z) (a : δ ≤ δ') (b : r ≤ r') : Small x δ' r' z := h.imp fun _ h => ⟨h.1.trans b, h.2.trans a⟩

theorem of_eq {w b : F} {c : E} (e : z = w + b * x c) (l : ‖w‖ ≤ δ) (k : ‖c‖ ≤ r) : Small x δ r z := by
  obtain ⟨q, reg⟩ := OpField.regular c
  refine ⟨q * c, (rank_mul_le_right ..).trans k, le_trans (le_of_eq (congrArg _ ?_)) ((rank_mul_le_left w (1 - x (q * c))).trans l)⟩
  have := congrArg (b * x ·) reg
  simp only [e, map_mul] at this ⊢; linear_combination (norm := noncomm_ring) -this

theorem of_rank (l : ‖z‖ ≤ δ) (p : 0 ≤ r) : Small x δ r z := ⟨0, by simpa, by simpa⟩

theorem add : Small x δ r z → Small x δ' r' z' → Small x (δ + δ') (r + r') (z + z') := by
  rintro ⟨c, a, b⟩ ⟨c', a', b'⟩
  obtain ⟨g, e, e', l⟩ := exists_gcd_left c c'
  exact of_eq (b := z * x c + z' * x c') (c := g) (by simp only [add_mul, mul_assoc, ← map_mul, e, e']; abel) ((norm_add_le _ _).trans (add_le_add b b')) (by linarith)

theorem sum {ι : Type} (S : Finset ι) {z : ι → F} (h : ∀ i, Small x δ r (z i)) : Small x (S.card * δ) (S.card * r) (∑ i ∈ S, z i) := by
  induction S using Finset.cons_induction with
  | empty => exact of_rank (by simp) (by simp)
  | cons i S n k => rw [Finset.sum_cons]; exact ((h i).add k).weaken (by simp; linarith) (by simp; linarith)

theorem mul_left (s : F) : Small x δ r z → Small x δ r (s * z) := .imp fun _ h => ⟨h.1, by rw [mul_assoc, ← mul_sub]; exact (rank_mul_le_right ..).trans h.2⟩

theorem mul_right (s : E) : Small x δ r z → Small x δ r (z * x s)
  | ⟨c, a, b⟩ => of_eq (b := z) (c := c * s) (by rw [map_mul]; noncomm_ring) ((rank_mul_le_left _ (x s)).trans b) ((rank_mul_le_left ..).trans a)

theorem copy (g : 𝔖) : Small x δ r z → Small x δ r (g • z)
  | ⟨c, a, b⟩ => ⟨g • c, by simpa, by rwa [map_smul, ← smul_mul', ← smul_sub, rank_smul]⟩

theorem move_iff (J) : Small x δ r (move J z) ↔ Small x δ r z := by
  obtain ⟨g, e⟩ := exists_move_eq J z
  rw [e]; exact ⟨fun h => by simpa using h.copy g⁻¹, copy g⟩

theorem map {x' : K →ₒ F'} (φ : F →ₒ F') (ψ : E →ₒ K) (e : ∀ c, φ (x c) = x' (ψ c)) : Small x δ r z → Small x' δ r (φ z)
  | ⟨c, a, b⟩ => ⟨ψ c, by simpa, by rwa [← e, ← map_mul, ← map_sub, φ.rank_map]⟩

theorem tensor {u : F} (h : Small x δ r z) (a : z ⫫ u) : Small x (‖u‖ * δ) r (u * z) := by
  obtain ⟨c, k, l⟩ := h
  obtain ⟨g, e, b⟩ := a.exists_copy c
  refine ⟨g • c, by simpa, ?_⟩
  rw [mul_assoc, ← mul_sub, (a.sub (a.mul (x.apart b))).symm.rank_mul]; gcongr
  rwa [← e, map_smul, ← smul_mul', ← smul_sub, rank_smul]

theorem const (q : E) : Small x δ r z → Small x (δ * ‖q‖) (r * ‖q‖) (ev z * od (x q))
  | ⟨c, a, b⟩ => of_eq (w := ev (z - z * x c) * od (x q)) (b := ev z) (c := ev c * od q) (by simp only [map_mul, map_sub, map_ev, map_oddEmbedding]; noncomm_ring)
      (by rw [norm_even_mul_odd, x.rank_map]; gcongr) (by rw [norm_even_mul_odd]; gcongr)

theorem of_kernel {e ξ : E} (h : Small x δ r (z * x ξ)) (fix : z * x e = z) (mem : e ∣ ξ) : Small x δ (r + (‖e‖ - ‖ξ‖)) z := by
  obtain ⟨q, reg⟩ := OpField.regular ξ
  obtain ⟨c, k⟩ := mem
  have rank : ‖(1 - ξ * q) * e‖ = ‖e‖ - ‖ξ‖ := by rw [rank_one_sub_mul (y := c * q) (by rw [← mul_assoc, reg]) (by rw [← mul_assoc, k]), rank_mul_quasi reg]
  convert (h.mul_right (q * e)).add (of_eq (x := x) (w := 0) (b := z) (δ := 0) rfl (by simp) rank.le) using 1
  · simp
  · simp only [map_mul, map_sub, map_one]; linear_combination (norm := noncomm_ring) -fix

end Small

namespace Null
variable {z z' : ℕ → F}

theorem small (h : Null x ω z) (p : 0 < r) : ∀ᶠ m in late, Small x (r * ω m) r (z m) := h r p

theorem nonneg (h : Null x ω z) : ∀ᶠ m in late, 0 ≤ ω m := (h 1 one_pos).mono fun _ ⟨_, _, l⟩ => by simpa using (norm_nonneg _).trans l

theorem congr (h : Null x ω z) (e : ∀ m, z' m = z m) : Null x ω z' := funext e ▸ h

theorem add (h : Null x ω z) (k : Null x ω z') : Null x ω fun m => z m + z' m := fun _ p =>
  (h.small (half_pos p)).mp <| (k.small (half_pos p)).mono fun _ b a => (a.add b).weaken (by linarith) (by linarith)

theorem mul_left (h : Null x ω z) (s : ℕ → F) : Null x ω fun m => s m * z m := fun _ p => (h.small p).mono fun _ => Small.mul_left _

theorem mul_right (h : Null x ω z) (s : ℕ → E) : Null x ω fun m => z m * x (s m) := fun _ p => (h.small p).mono fun _ => Small.mul_right _

theorem copy (h : Null x ω z) (g : 𝔖) : Null x ω (g • z ·) := fun _ p => (h.small p).mono fun _ => Small.copy _

theorem od (h : Null x ω z) : Null x ω (od <| z ·) := fun _ p => (h.small p).mono fun _ => (Small.move_iff _).2

theorem map {x' : K →ₒ F'} (h : Null x ω z) (φ : ℕ → F →ₒ F') (ψ : ℕ → E →ₒ K) (e : ∀ m c, φ m (x c) = x' (ψ m c)) : Null x' ω fun m => φ m (z m) :=
  fun _ p => (h.small p).mono fun m => Small.map _ _ (e m)

theorem of_right {c : ℕ → E} (pos : ∀ᶠ m in late, 0 ≤ ω m) (h : UltraPower.mk late c = 0) (z : ℕ → F) : Null x ω fun m => z m * x (c m) := fun _ p =>
  pos.mp <| (eventually_rank_le h p).mono fun m l _ => Small.of_eq (w := 0) (zero_add _).symm (by rw [norm_zero]; positivity) l

theorem of_left (share : ∀ᶠ m in late, ‖z m‖ ≤ ω m) (h : UltraPower.mk late z' = 0) (a : ∀ m, z' m ⫫ z m) : Null x ω fun m => z' m * z m := fun _ p =>
  share.mp <| (eventually_rank_le h p).mono fun m l k => Small.of_rank (by rw [(a m).rank_mul]; gcongr) p.le

theorem exists_seq (h : Null x ω z) : ∃ c : ℕ → E, UltraPower.mk late c = 0 ∧ ∀ η > 0, ∀ᶠ m in late, ‖z m - z m * x (c m)‖ ≤ η * ω m := by
  obtain ⟨c, k⟩ := exists_diagonal (p := fun η m (c : E) => 0 ≤ ω m ∧ ‖c‖ ≤ η ∧ ‖z m - z m * x c‖ ≤ η * ω m)
    (fun η p => h.nonneg.mp <| (h η p).mono fun _ ⟨c, k⟩ p => ⟨c, p, k⟩) fun _ _ _ _ l ⟨p, a, b⟩ => ⟨p, a.trans l, b.trans (by gcongr)⟩
  exact ⟨c, norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun η p => le_of_tendsto (UltraPower.tendsto_rank late c) ((k η p).mono fun _ h => h.2.1)),
    fun η p => (k η p).mono fun _ h => h.2.2⟩

end Null

structure Embeds (x : E →ₒ F) (ω : ℕ → ℝ) (P : ℕ → F) (e : ℕ → E) : Prop where
  idem (m : ℕ) : e m * e m = e m
  fix (m : ℕ) : P m * x (e m) = P m
  share : ∀ᶠ m in late, ‖P m‖ ≤ ω m
  long {r : ℝ} : (∀ η > 0, ∀ᶠ m in late, Small x (η * ω m) (r + η) (P m)) → ‖UltraPower.mk late e‖ ≤ r

namespace Embeds
variable {P : ℕ → F} {e c : ℕ → E} (h : Embeds x ω P e)
include h

theorem od : Embeds x ω (od <| P ·) (od <| e ·) :=
  ⟨fun m => by rw [← map_mul, h.idem], fun m => by rw [map_oddEmbedding, ← map_mul, h.fix], by simpa only [norm_hom] using h.share,
    fun k => by rw [← oddEmbedding_mk, norm_hom]; exact h.long fun η p => (k η p).mono fun _ => (Small.move_iff _).1⟩

theorem nonpos (k : ∀ η > 0, ∀ᶠ m in late, Small x (η * ω m) (‖e m‖ - r + η) (P m)) : r ≤ 0 := by
  refine le_of_add_le_add_left (a := ‖UltraPower.mk late e‖ - r) ((sub_add_cancel ..).trans_le (h.long fun η p => ?_))
  filter_upwards [k _ (half_pos p), h.share, (UltraPower.tendsto_rank late e).eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with m k s l
  exact k.weaken (by nlinarith [norm_nonneg (P m)]) (by linarith)

theorem eq_zero (k : Null x ω fun m => P m * x (c m)) : UltraPower.mk late e * .mk late c = 0 := by
  rw [← map_mul]
  refine norm_le_zero_iff.1 (h.nonpos fun η p => ?_)
  filter_upwards [k.small (half_pos p), k.nonneg, (UltraPower.tendsto_rank late (e * c)).eventually_const_le (sub_lt_self _ (half_pos p))] with m k s l
  rw [← h.fix, mul_assoc, ← map_mul] at k
  exact (k.of_kernel (h.fix m) (dvd_mul_right ..)).weaken (by nlinarith) (by rw [Pi.mul_apply] at l; linarith)

theorem corner {q : ℕ → E} (thin : ∀ᶠ m in late, 0 < ω' m ∧ ω' m ≤ 1 ∧ ‖q m‖ ≤ ω' m) (mem : ∀ m, ev (e m) * Variety.od (q m) ∣ c m)
    (k : ∀ η > 0, ∀ᶠ m in late, Small x (η * (ω m * ω' m)) (η * ω' m) (ev (P m) * x (c m))) (pr : 0 < r) : ∀ᶠ m in late, ‖c m‖ ≤ r * ω' m := by
  by_contra big
  refine (half_pos pr).not_ge (h.nonpos fun η p => ?_)
  filter_upwards [k η p, h.share, thin, Ultrafilter.eventually_not.2 big] with m k s ⟨pos, one, thin⟩ big
  obtain ⟨N, pN, hi, lo⟩ : ∃ N : ℕ, (1 : ℝ) ≤ N ∧ N * ω' m ≤ 1 ∧ 1 < (N + 1) * ω' m := ⟨⌊1 / ω' m⌋₊,
    Nat.one_le_cast.2 (Nat.floor_pos.2 ((one_le_div pos).2 one)), (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)⟩
  have N0 : (0 : ℝ) < N := by linarith
  obtain ⟨g, idem, dvd, rank⟩ : ∃ g : E, g * g = g ∧ g * q m = q m ∧ N * ‖g‖ = 1 := by
    obtain ⟨a, reg⟩ := OpField.regular (q m)
    have i : q m * a * (q m * a) = q m * a := by rw [← mul_assoc, reg]
    obtain ⟨f, j, u, v, n⟩ := exists_part (IsIdempotentElem.one_sub i).eq (r := 1 / N - ‖q m * a‖)
      (by rw [rank_mul_quasi reg, sub_nonneg]; exact thin.trans ((le_div_iff₀' N0).2 hi)) (by rw [rank_one_sub i]; linarith [(div_le_one N0).2 pN])
    replace u : q m * a * f = 0 := by simpa [sub_mul] using u
    replace v : f * (q m * a) = 0 := by simpa [mul_sub] using v
    exact ⟨q m * a + f, by simp [add_mul, mul_add, i, j, u, v], by rw [add_mul, reg, add_eq_left, ← reg, ← mul_assoc, v, zero_mul],
      by rw [rank_add i j u v, n]; field_simp; ring⟩
  obtain ⟨ξ, eq⟩ := mem m
  have fix : ev (e m) * Variety.od g * c m = c m := by
    rw [eq, ← mul_assoc, (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, h.idem, dvd]
  have same : ev (P m) * x (ev (e m) * Variety.od g) = ev (P m) * Variety.od (x g) := by rw [map_mul, map_ev, map_oddEmbedding, ← mul_assoc, ← map_mul, h.fix]
  rw [← fix, map_mul, ← mul_assoc (ev _), same] at k
  replace k := k.of_kernel (by rw [map_mul, map_ev, map_oddEmbedding, (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← map_mul, h.fix, idem]) ⟨_, fix.symm⟩
  obtain ⟨a, b, sum⟩ := exists_compression rank.ge
  have := Small.sum .univ fun i => (k.mul_left (Variety.od (x (a i)))).mul_right (Variety.od (b i))
  simp only [← (commute_evenEmbedding_oddEmbedding (P m) _).left_comm, map_oddEmbedding, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum] at this sum
  simp only [sum, map_one, mul_one, Finset.card_fin, norm_even_mul_odd] at this
  have ω0 := (norm_nonneg _).trans s
  exact ((Small.move_iff _).1 this).weaken (by nlinarith [mul_nonneg p.le ω0]) (by
    have := mul_le_mul_of_nonneg_left (not_le.1 big).le N0.le
    have : 1 ≤ 2 * (N * ω' m) := by nlinarith
    nlinarith [congrArg (‖e m‖ * ·) rank])

end Embeds
end FormsAsCovers.Blur.ModuleRanks.Models
