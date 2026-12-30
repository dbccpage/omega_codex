import Gln.GaussianModel.RankTwo.Points.Skew.RowMaximumPrinciple
import Gln.GaussianModel.RankTwo.Points.Skew.Defs

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Component Balance

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K]

namespace Skew
variable {P : Type} {w γ : Weight P} {G : Grids K w} {Γ : G.Gauss γ} {S : Set Site} {Θ δ δ' k T ρ σ b β η : ℝ} {Y : K.Mod Unit} {N : K.Sub Unit}
  {A B : P → K.Sub Unit} [HasLim A] [HasLim B]

variable (G A) in
theorem len_copy (g) (Y Z : K.Mod Unit) : ∀ᶠ C in G.filter, ∀ ω s t Θ,
    len (move g Y) (move g Z ⊔ C.van (fun z => perm g (A z)) ω s t Θ) = len Y (Z ⊔ C.van A ω s t Θ) := by
  obtain ⟨S, s, -, a⟩ := exists_common_sites ⊤ A
  obtain ⟨T, t, y⟩ := exists_lies (Y.prod Z)
  filter_upwards [G.off (s.union t), G.off ((s.union t).image g)] with C d e ω _ _ Θ
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (s.union t) C.countable g 1 d.symm (by simpa using e.symm)
  rw [← len_move u Y, Hom.map_sup, Lies.congr (X := Y) (by sites) p, Lies.congr (X := Z) (by sites) p]
  simp [Grid.van, Cone.van, Function.comp_def, On.congr (On.inl (a _)) p, On.fixed ((C.cone ω).on_ker _ _) q]

theorem rowBound_copy (h : G.RowBound (sampledSystem₂ N A) b) (l : ∀ z, A z ≤ N) (p : 0 ≤ Θ) (e : 0 < η) :
    ∀ᶠ C in G.filter, ∀ r, G.mean (C.rowLen A (lat N) Θ r) ≤ w.share A N * (Θ ^ 2 / 2 + b * Θ) + η := by
  obtain ⟨g, n, a⟩ := Samp.exists_perm N A
  filter_upwards [h Θ p η e, len_copy G A g (lat N) ⊥] with C h k r
  simp only [move_lat, Lax.map_bot, bot_sup_eq] at k
  unfold Grid.rowLen at h ⊢
  simpa only [n, a, inf_of_le_right (l _), Grid.len, k, Samp.mean_rank_sampled] using h r

theorem sees_copy (h : Γ.Sees (sampledSystem₂ N A) b) (l : ∀ z, A z ≤ N) (y : Y ≤ lat N) (o : 0 ≤ k) (p : 0 ≤ Θ) (e : 0 < η) :
    ∀ᶠ C in G.filter, ∀ r, (G.mean fun ω => C.len Y (twist k (lat N) ⊔ C.van A ω {r} univ Θ)) ≤
      Θ * γ (gap A Y (ball k)) + w.share A N * (4 * k * (b + k)) + η := by
  obtain ⟨g, n, a⟩ := Samp.exists_perm N A
  filter_upwards [h k o Θ p η e (move g Y) (by rwa [n, ← move_lat, move_le_move_iff]), len_copy G A g Y (twist k (lat N)), Γ.law] with C h c law r
  have v : Y ≲ twist k (lat N) := by within
  specialize h r
  simp only [n, a, inf_of_le_right (l _), Grid.len, ← move_lat, ← move_twist, c, ← move_sub, ← Hom.map_sup (move g), len_move, Samp.mean_rank_sampled,
    len_twist_lat y (l _)] at h
  have := bdd_len v fun ω => C.van A ω {r} univ Θ
  have d := bdd_len (show Y ≲ ball k by within) fun z => sub (A z)
  have := d.comp (Γ.pt C · r)
  replace h := (le_abs_self _).trans ((G.mean.abs_le).trans h)
  rw [← law r (gap A Y (ball k)) d]
  simp only [Weight.map_sub, Weight.const_mul, Grid.len, gap] at h ⊢; linarith

theorem mean_le [w.IsMean] (n : On S N) (a : ∀ z, On S (A z)) (ob : ∀ z, On Sᶜ (B z)) (c : S.Countable) (l : ∀ z, A z ≤ N) (ra : ∀ z, exc N (A z) = ρ)
    (rb : ∀ z, exc ⊤ (B z) = σ) (row : G.RowBound (sampledSystem₂ N A) b) (sees : Γ.Sees (sampledSystem₂ N fun z => A z ⊔ N ⊓ B z) β) (still : G.Still B Θ δ) (p : 0 < k) (t : 0 < T)
    (q : 2 * (k + T) ≤ Θ) (lo : twist k (lat N) ≤ Y) (hi : Y ≤ lat N) :
    letI g := gap (fun z => A z ⊔ N ⊓ B z) Y (ball k)
    T * w g ≤ (k + T) * γ g + ρ * σ * (4 * k * (β + k) + b * T) + 3 * k * ρ * T * δ := by
  set g := gap (fun z => A z ⊔ N ⊓ B z) Y (ball k)
  have ⟨z⟩ := nonempty_of_neBot w.ae
  have ρ0 : 0 ≤ ρ := ra z ▸ exc_nonneg ..
  have σ0 : 0 ≤ σ := rb z ▸ exc_nonneg ..
  have l' (z) : A z ⊔ N ⊓ B z ≤ N := sup_le (l z) inf_le_left
  have ra' (z) : rk N - rk (A z) = ρ := by rw [← ra z, exc, sup_of_le_left (l z)]
  have rc (z) : exc N (A z ⊔ N ⊓ B z) = ρ * σ := by rw [exc, sup_of_le_left (l' z), rk_layer (l z) (a z) n (ob z), ← ra' z, ← rb z]; simp [exc]; ring
  let φ (m : ℝ) := m * w g + ρ * σ * (T * m - m ^ 2 / 2) - 3 * k * ρ * m * δ
  suffices ∀ η > 0, φ T ≤ (k + T) * γ g + ρ * σ * (4 * k * (β + k) + b * T + T ^ 2 / 2) + η by
    simp only [φ] at this; linarith [le_of_forall_pos_le_add this]
  intro ε e
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt e (2 + σ)
  obtain ⟨d, d0, cont⟩ := Metric.eventually_nhds_iff.1 (((show Continuous φ by fun_prop).tendsto T).eventually_const_lt (sub_lt_self _ e))
  obtain ⟨U, u, -, ob'⟩ := exists_common_sites ⊤ B
  obtain ⟨V, v, y⟩ := exists_lies Y
  refine eventually_const (f := G.filter).1 ?_
  filter_upwards [rowBound_copy row l t.le e, sees_copy sees l' hi p.le (add_pos p t).le e, still, G.law, G.off c, G.off u, G.off v, G.fine d0, G.long T]
    with C row sees still law c u v fine long
  have ne {a : Axis} (h : T ≤ a.mass univ) : Nonempty a := by contrapose! h; simpa [Axis.mass]
  obtain ⟨⟨r⟩, ⟨c₀⟩⟩ := long.imp ne ne
  have ε0 := C.γ.pos
  obtain ⟨s, -, card⟩ := exists_subset_card_eq (s := (univ : Finset C.γ)) (Nat.floor_le_of_le ((div_le_iff₀ ε0).2 long.2))
  have m : C.γ.mass s ≤ T := (le_div_iff₀ ε0).1 (card ▸ Nat.floor_le (by positivity))
  specialize @cont (C.γ.mass s) <| by
    have := (div_lt_iff₀ ε0).1 (card ▸ Nat.lt_floor_add_one (T / C.γ.ε))
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 m), Axis.mass]; linarith [fine.2]
  let x (ω) : Net K P := ⟨C.ρ, C.γ, C.sites, C.μ, C.pos, C.cone ω, C.pt ω⟩
  have van (A ω Θ) : (x ω).row A (ball Θ) r univ = C.van A ω {r} univ Θ := by
    simp only [Grid.van, Cone.van, inf_singleton]; exact inf_congr rfl fun _ _ => by simp only [Net.cell, x, Hom.map_sup]; order
  have key (ω) := row_le (x ω) r (B := B) (D := B (C.pt ω r c₀)) (t := s) n a (fun z => show On (S ∪ C.sites)ᶜ _ by sites [ob z, ob' z])
    (show On (S ∪ C.sites)ᶜ _ by sites [ob (C.pt ω r c₀), ob' (C.pt ω r c₀)]) c (Lies.compl y v) l ra' ρ0 lo hi p m q
  simp only [rb, Net.rowLen, van, Net.total] at key
  dsimp only [x] at key
  have bg : Bdd g := bdd_len (by within) _
  have := bdd_len (show Y ≲ twist k (lat N) by within) fun ω => C.van (fun z => A z ⊔ N ⊓ B z) ω {r} univ (k + T)
  have : Bdd fun ω => len (lat N) (C.van A ω {r} univ T) := by
    simpa only [← van, sup_of_le_right (Net.le_row ..)] using bdd_len (lat_within_ball N T) fun ω => (x ω).row A (ball T) r univ
  have (c : C.γ) : Bdd fun ω => distMod Θ (B (C.pt ω r c)) (B (C.pt ω r c₀)) := by simp only [distMod_eq_dist _ _ (show 0 < Θ by linarith)]; fun_prop
  have := Bdd.sum s this; have := Bdd.sum s fun c => bg.comp (C.pt · r c)
  replace key := G.mean.mono key (by fun_prop) (by fun_prop)
  simp only [Weight.map_add, Weight.const_mul, Weight.map_sum] at key
  grw [sum_le_card_nsmul s _ δ fun c _ => still r c c₀, sum_congr rfl fun c _ => law r c g bg] at key
  specialize row r; specialize sees r
  unfold Grid.rowLen at row
  simp only [Weight.share, ra, rc, Grid.len, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, one_mul, sum_const, nsmul_eq_mul] at row sees key
  simp only [φ, Axis.mass] at cont key ⊢
  linear_combination key + σ * row + sees + cont + small

theorem nearlyConstant_samp_kernel_iff : G.Still (sampledSystem₂ ⊤ A).kernel Θ δ ↔ G.Still A Θ δ := by
  obtain ⟨g, -, e⟩ := Samp.exists_perm ⊤ A
  simp [Grids.Still, e]

theorem still_mul {X V : Samp K P} (x : X.size = 1) (v : V.size = 1) (p : 0 < Θ) (h : G.Still X.kernel Θ δ) (k : G.Still V.kernel Θ δ') :
    G.Still (X * V).kernel Θ (δ + δ') := by
  obtain ⟨N, A, N', B, _, _, S, -, n, a, n', b, rfl, rfl⟩ := X.exists_pair V
  obtain rfl : N = ⊤ := rk_eq_card.1 (by simpa using x)
  obtain rfl : N' = ⊤ := rk_eq_card.1 (by simpa using v)
  have d {S} {E A B : K.Sub Unit} (e : On S E) (a : On Sᶜ A) (b : On Sᶜ B) : excMod Θ (E ⊔ A) (E ⊔ B) ≤ excMod Θ A B := by
    simpa using (excMod_layer p le_top e (On _).top a b).trans (mul_le_of_le_one_left (excMod_nonneg ..) (by simp))
  have d (y z) : excMod Θ (A y ⊔ B y) (A z ⊔ B z) ≤ excMod Θ (A y) (A z) + excMod Θ (B y) (B z) := by
    grw [excMod_triangle _ (A y ⊔ B z) _, d (a y) (b y) (b z), sup_comm (A y), sup_comm (A z), d (b z) (by simpa using a y) (by simpa using a z), add_comm]
  rw [sampledSystem_mul n a n' b, inf_idem, nearlyConstant_samp_kernel_iff]
  filter_upwards [nearlyConstant_samp_kernel_iff.1 h, nearlyConstant_samp_kernel_iff.1 k] with C h k r c c'
  grw [← h r c c', ← k r c c', ← Weight.map_add]
  refine G.mean.mono (fun ω => by simp only [distMod]; grw [d, d]; linarith) ?_ ?_ <;> simp only [distMod_eq_dist _ _ p] <;> fun_prop

end Skew
open Skew

namespace Sample.StillRows
variable {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w γ : Weight Q.P} {G : Grids K w} (h : Q.StillRows G)
include h

theorem plain (s) {Θ δ : ℝ} (p : 0 < Θ) (e : 0 < δ) : ∀ᶠ r in atTop, G.Still ((Q.near r).plain s).kernel Θ δ := by
  induction s using Multiset.induction generalizing δ with
  | empty => exact .of_forall fun _ => nearlyConstant_samp_kernel_iff.2 (by simp [Grids.Still, e.le])
  | cons m s k =>
    filter_upwards [h m Θ p _ (half_pos e), k (half_pos e)] with r h k
    rw [plain_cons, ← add_halves δ]; exact still_mul (by simp) (size_plain _) p (nearlyConstant_samp_kernel_iff.2 h) k

theorem maximum [w.IsMean] [γ.IsMean] (Γ : G.Gauss γ) : Q.Maximum Γ := fun s β Θ ε e => by
  obtain ⟨T, t, large⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (half_pos e)).eventually_ge_atTop (4 * β + 5 * Θ))).exists
  filter_upwards [h.plain s (Θ := 2 * (|Θ| + T)) (δ := ε / 6 * (1 / 2) ^ s.card) (by positivity) (by positivity)]
  rintro r still X b rank row sees M C _ i eq k ⟨p, q⟩ Y hi
  have lo : ValuedField.twist k (lat M) ≤ lat M := twist_le _ p.le
  wlog lo : ValuedField.twist k (lat M) ≤ Y generalizing Y
  · simpa only [fun V => len_sup_of_le (Y := Y) (le_sup_left : _ ≤ ValuedField.twist k (lat M) ⊔ V)] using this (Y ⊔ ValuedField.twist k (lat M)) (by order) le_sup_right
  have rk : w.share C M = w X.rank * (1 / 2) ^ s.card := by rw [← Samp.mean_rank_sampled, eq, Samp.rank_mul']; simp
  have bound : (γ fun z => len Y (ball k ⊔ sub (C z))) ≤ k * (w X.rank * (1 / 2) ^ s.card) := by
    refine (γ.mono (g := fun _ => k * (w X.rank * (1 / 2) ^ s.card)) (fun z => (len_mono_left hi _).trans ?_) (bdd_len (by within) _)).trans (by simp)
    have := congrArg (·.rank z) eq
    simp only [Samp.rank_sampledSystem, exc, sup_of_le_left (i z), Samp.rank_mul, rank_plain] at this
    rw [len_lat (i z) p, this, rank]
  obtain ⟨N, A, U, c, -, n, a, l, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨B, _, o, v⟩ := Stable.exists_off_top (size_plain (s := s) (Q.near r)) c
  have := HasLim.of_on c a
  have mod (z) : N ⊓ (A z ⊔ B z) = A z ⊔ N ⊓ B z := by rw [inf_comm, sup_inf_assoc_of_le _ (l z), inf_comm]
  rw [← v] at still sees eq
  rw [sampledSystem_mul n a (On _).top o, inf_top_eq] at sees eq
  rw [← sampled_inf_kernel] at sees
  obtain ⟨g, rfl, ker⟩ := sample_eq_iff.1 eq
  simp only [mod, inf_of_le_right (i _)] at sees ker
  have key := mean_le (Y := move g Y) (σ := (1 / 2) ^ s.card) n a o c l (fun z => (Samp.rank_sampledSystem ..).symm.trans (rank z))
    (fun z => by rw [← Samp.rank_sampledSystem, v, rank_plain]) row sees (nearlyConstant_samp_kernel_iff.1 still) p t (by grw [q, ← le_abs_self])
    (by rwa [← move_lat, ← move_twist, move_le_move_iff]) (by rwa [← move_lat, move_le_move_iff])
  have e : gap (fun z => A z ⊔ perm g M ⊓ B z) (move g Y) (ball k) = fun z => len Y (ball k ⊔ sub (C z)) :=
    funext fun z => by rw [← len_move g Y, gap, ← ker]; simp
  simp only [len_twist_lat hi (i _), rk]
  rw [e] at key
  have ρ : 0 ≤ w (sampledSystem₂ (perm g M) A).rank := w.nonneg (Samp.rank_nonneg _)
  generalize w (sampledSystem₂ (perm g M) A).rank = x at *
  refine le_of_mul_le_mul_left ?_ t
  dsimp at large
  linear_combination key + k * bound + k * x * (1 / 2) ^ s.card * (large + 5 * q)

end Sample.StillRows
end RankTwoForms.Points
