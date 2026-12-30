import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.TorsionFreeQuotients

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound
open FormsAsCovers.Summit.Products (xs relLength_map_left relLength_mono₂ relLength_triangle₂ relLength_map_le₂ relLength_sup_self)
open Free (act act_act)

variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} (T : NearSectionPair H S)
  (L : Flat fun _ => M) (a : Deg H) {u v w t θ : ℝ × ℝ} {x y z : Y.flat.Fn}

def divisible (z : Y.flat.Fn) (u w : ℝ × ℝ) := (act L (a + T.deg (w - u)) (a + T.deg w) z).range

structure IsKoszul (x : Y.flat.Fn) (u : ℝ × ℝ) : Prop where
  nonneg : 0 ≤ u
  mem : x ∈ Y.wideSec (T.deg u)
  onto {w : ℝ × ℝ} : u + u ≤ w → T.divisible L a 1 u w ⊔ T.divisible L a x u w = ⊤
  injective {w : ℝ × ℝ} : u ≤ w → ∀ m, act L (a + T.deg (w - u)) (a + T.deg w) 1 m = 0 → act L _ (a + T.deg w) x m = 0 → m = 0
  linear {w : ℝ × ℝ} : u + u ≤ w → dim M (a + T.deg (w - u - u)) + dim M (a + T.deg w) = 2 * dim M (a + T.deg (w - u))

variable {T L a}

local notation "𝐦" => NearSectionPair.divisible T L a

theorem back (m : z ∈ Y.wideSec (T.deg u)) : z ∈ Y.wideSec ↑(a + T.deg w - (a + T.deg (w - u))) := by simpa using m

theorem map_divisible (m : z ∈ Y.wideSec (T.deg u)) (n : y ∈ Y.wideSec (T.deg v)) : (𝐦 y v (w - u)).map (act L _ (a + T.deg w) z) = 𝐦 (z * y) (u + v) w := by
  rw [divisible, divisible, ← LinearMap.range_comp, ← sub_sub]; exact congrArg _ (LinearMap.ext (act_act L (back n) (back m)))

theorem divisible_mul (m : z ∈ Y.wideSec (T.deg u)) (n : y ∈ Y.wideSec (T.deg v)) : 𝐦 (z * y) (u + v) w ≤ 𝐦 z u w := (map_divisible m n).ge.trans LinearMap.map_le_range

theorem map_swap (m : z ∈ Y.wideSec (T.deg u)) (n : y ∈ Y.wideSec (T.deg v)) (c : Commute z y) :
    (𝐦 y v (w - u)).map (act L _ (a + T.deg w) z) = (𝐦 z u (w - v)).map (act L _ (a + T.deg w) y) := by rw [map_divisible m n, map_divisible n m, c.eq, add_comm u]

theorem map_le (m : z ∈ Y.wideSec (T.deg u)) (n : y ∈ Y.wideSec (T.deg v)) (c : Commute z y) : (𝐦 y v (w - u)).map (act L _ (a + T.deg w) z) ≤ 𝐦 y v w :=
  (map_swap m n c).trans_le LinearMap.map_le_range

theorem mass_row (b) : mass (⊤ : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b)) = dim M b := tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds

theorem relLength_top_range_act {b c} : xs ⊤ (act L b c z).range = dim M c - dim M b + mass (act L b c z).ker := by
  have k := mass_map (act L b c z) ⊤
  rw [Submodule.map_top, top_inf_eq, mass_row] at k; rw [relLength_eq_mass_sup_sub, top_sup_eq, mass_row]; linarith

namespace IsKoszul
variable (h : T.IsKoszul L a x u)
include h

theorem one : 1 ∈ Y.wideSec (T.deg u) := Y.wide.one (T.nonneg h.nonneg)

theorem sub (c : ℕ) : x - c ∈ Y.wideSec (T.deg u) := sub_mem h.mem (nsmul_one (A := Y.flat.Fn) c ▸ nsmul_mem h.one c)

theorem act_sub (c : ℕ) (m) : act L (a + T.deg (w - u)) (a + T.deg w) (x - c) m + c • act L _ _ 1 m = act L _ _ x m := by
  have k := act_sum L (b := a + T.deg w) (s := (Option.elim · (x - c) fun _ : Fin c => 1)) (Option.rec (back (h.sub c)) fun _ => back h.one) m
  simpa only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_fin, nsmul_one, sub_add_cancel] using k.symm

theorem eq_top (l : u + u ≤ w) (c : ℕ) {N} (p : 𝐦 1 u w ≤ N) (q : 𝐦 (x - c) u w ≤ N) : N = ⊤ := top_unique <| (h.onto l).ge.trans <| sup_le p <| by
  rintro _ ⟨m, rfl⟩; rw [← h.act_sub c]; exact N.add_mem (q ⟨m, rfl⟩) (nsmul_mem (p ⟨m, rfl⟩) c)

theorem coprime (l : u + u ≤ w) {b c : ℕ} (lt : b < c) : 𝐦 (x - b) u w ⊔ 𝐦 (x - c) u w = ⊤ := h.eq_top l b (by
  obtain ⟨n, z, rfl⟩ := exists_pos_add_of_lt' lt
  rintro _ ⟨m, rfl⟩
  refine (Submodule.smul_mem_iff_of_isUnit _ (r := (n : Y.flat.Cᵐᵒᵖ)) (by simpa using (IsUnit.mk0 (n : ℚ) (by positivity)).map (algebraMap ℚ Y.flat.Cᵐᵒᵖ))).1 ?_
  have k := (h.act_sub (b + n) m).trans (h.act_sub b m).symm
  rw [add_nsmul, ← add_assoc, add_right_comm, add_left_inj] at k
  rw [Nat.cast_smul_eq_nsmul, eq_sub_of_add_eq' k]; exact Submodule.sub_mem_sup ⟨m, rfl⟩ ⟨m, rfl⟩) le_sup_left

theorem sum_le (n : ℕ) (l : n • u + u ≤ w) (R) : ∑ c ∈ .range n, xs ⊤ (𝐦 (x - (c : ℕ)) u w ⊔ R) ≤ xs ⊤ R := by
  suffices ∃ p ∈ Y.wideSec (T.deg (n • u)), Commute p x ∧ (∀ c ≥ n, 𝐦 p (n • u) w ⊔ 𝐦 (x - c) u w = ⊤) ∧ ∑ c ∈ .range n, xs ⊤ (𝐦 (x - (c : ℕ)) u w ⊔ R) ≤ xs ⊤ (𝐦 p (n • u) w ⊔ R) from
    this.elim fun _ k => k.2.2.2.trans (relLength_mono₂ le_rfl le_sup_right)
  induction n with
  | zero =>
    refine ⟨1, Y.wide.one (by simp), .one_left _, fun _ _ => top_unique (le_sup_of_le_left ?_), ENNReal.toReal_nonneg⟩
    rw [divisible, zero_smul, sub_zero]; exact fun m _ => ⟨m, Free.act_one L m⟩
  | succ n k =>
  rw [succ_nsmul] at l ⊢
  obtain ⟨p, m, comm, top, le⟩ := k ((le_add_of_nonneg_right h.nonneg).trans l)
  have com (c : ℕ) := comm.sub_right (Nat.commute_cast p c)
  refine ⟨p * (x - n), by rw [map_add]; exact Y.wide.mul m (h.sub n), comm.mul_left ((Commute.refl x).sub_left (Nat.cast_commute ..)),
    fun c lt => top_unique ((top c (by omega)).ge.trans (sup_le ?_ le_sup_right)), ?_⟩
  · rw [divisible, ← Submodule.map_top, ← h.coprime (le_sub_iff_add_le'.2 (add_assoc (n • u) .. ▸ l)) lt, Submodule.map_sup]
    exact sup_le_sup (map_divisible m (h.sub n)).le (map_le m (h.sub c) (com c))
  refine le_trans ?_ (relLength_mono₂ le_rfl (le_inf (sup_le_sup_right (divisible_mul m (h.sub n)) R) (sup_le_sup_right ((map_divisible m (h.sub n)).ge.trans (map_le m (h.sub n) (com n))) R)))
  have k := mass_inf (𝐦 p (n • u) w ⊔ R) (𝐦 (x - n) u w ⊔ R)
  rw [relLength_eq_mass_sup_sub, ← sup_sup_distrib_right, top n le_rfl, top_sup_eq] at k
  grw [Finset.sum_range_succ, le]; simp only [relLength_eq_mass_sup_sub, top_sup_eq]; linarith

theorem le_next (m : z ∈ Y.wideSec (T.deg θ)) (p : 0 ≤ θ) (comm : Commute z x) (c : ℕ) (l : u + u ≤ w - θ) :
    xs ⊤ (𝐦 (x - c) u (w - u) ⊔ 𝐦 z θ (w - u)) ≤ xs ⊤ (𝐦 (x - c) u w ⊔ 𝐦 z θ w) := by
  have big := l.trans (sub_le_self w p)
  have ker : mass (act L (a + T.deg (w - u - u)) (a + T.deg (w - u)) (x - c)).ker ≤ mass (act L (a + T.deg (w - u)) (a + T.deg w) (x - c)).ker := by
    rw [← mass_map (act L _ (a + T.deg (w - u)) 1) (LinearMap.ker _), show LinearMap.ker _ ⊓ _ = ⊥ from bot_unique fun v k => h.injective (le_sub_iff_add_le.2 big) v k.2 (by
      rw [← h.act_sub c, LinearMap.mem_ker.1 k.1, LinearMap.mem_ker.1 k.2, smul_zero, add_zero]), mass_of_bot, add_zero]
    refine mass_mono (Submodule.map_le_iff_le_comap.2 fun v k => ?_)
    rw [Submodule.mem_comap, LinearMap.mem_ker, act_act L (back h.one) (back (h.sub c)), (Commute.one_right _).eq, ← act_act L (back (h.sub c)) (back h.one), LinearMap.mem_ker.1 k, LinearMap.map_zero]
  have le : 𝐦 z θ w ≤ (𝐦 z θ (w - u)).map (act L _ _ 1) ⊔ 𝐦 (x - c) u w := by
    rw [divisible, ← Submodule.map_top, ← h.eq_top l c le_sup_left le_sup_right, Submodule.map_sup]
    exact sup_le_sup (map_swap m h.one (.one_right _)).le (map_le m (h.sub c) (comm.sub_right (Nat.commute_cast ..)))
  have k := (relLength_mono₂ le le_rfl).trans ((relLength_sup_self ..).trans_le ((relLength_mono₂ le_rfl (map_le h.one (h.sub c) (.one_left _))).trans (relLength_map_le₂ ..)))
  have e : xs ⊤ (𝐦 (x - c) u (w - u)) ≤ xs ⊤ (𝐦 (x - c) u w) := by rw [divisible, divisible, relLength_top_range_act, relLength_top_range_act]; linarith [h.linear big]
  simp only [relLength_eq_mass_sup_sub, top_sup_eq, sup_comm (𝐦 z θ _)] at k e ⊢; linarith

theorem exists_generic (m : z ∈ Y.wideSec (T.deg θ)) (p : 0 ≤ θ) (comm : Commute z x) (l : u + θ ≤ w) {n : ℕ} (pos : 0 < n) :
    ∃ c : ℕ, xs ⊤ (𝐦 (x - c) u w ⊔ 𝐦 z θ w) ≤ xs ⊤ (𝐦 z θ (w + n • u)) / n := by
  have all (c k : ℕ) : xs ⊤ (𝐦 (x - c) u w ⊔ 𝐦 z θ w) ≤ xs ⊤ (𝐦 (x - c) u (w + k • u) ⊔ 𝐦 z θ (w + k • u)) := by
    induction k with
    | zero => rw [zero_smul, add_zero]
    | succ k i =>
      have t := h.le_next (w := w + k • u + u) m p comm c (le_sub_iff_add_le.2 (by rw [add_right_comm]; exact add_le_add (le_add_of_le_of_nonneg l (nsmul_nonneg h.nonneg k)) le_rfl))
      rw [add_sub_cancel_right] at t; rw [succ_nsmul, ← add_assoc]; exact i.trans t
  exact (Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 pos.ne') ((Finset.sum_le_sum fun c _ => all c n).trans ((h.sum_le n
    (add_comm (n • u) w ▸ add_le_add le_rfl ((le_add_of_nonneg_right p).trans l)) _).trans_eq (by simp [mul_div_cancel₀, pos.ne'])))).imp fun _ => And.right

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.IsKoszul
