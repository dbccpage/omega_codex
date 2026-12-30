import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.TilingVector
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.OneFactor

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule MulOpposite Grand Grand.Variety FormsAsCovers.Blur.True FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.ModuleRanks.Models Filter Topology
open scoped ENNReal Pointwise
variable {K F I ι : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} {S S' : Set F} {δ r m : ℝ} {d J N : ℕ}

theorem exists_spread (ι : Type) [Fintype ι] (q : K) : ∃ w w' : ι → K, 1 ≤ Fintype.card ι * ‖q‖ → ∑ p, w p * q * w' p = 1 := by
  by_cases l : 1 ≤ Fintype.card ι * ‖q‖; swap; · simp [l]
  have : Nonempty ι := by contrapose! l; simp
  obtain ⟨e, P, -, rank, full, -⟩ := Mx.exists_full (k := K) (ι := ι) (0 : K)
  obtain ⟨a, b, eq⟩ := exists_factor (rank.trans_le ((inv_le_iff_one_le_mul₀' (by positivity)).2 l))
  exact ⟨(P.inj · * a), (b * P.proj ·), fun _ => .trans (Finset.sum_congr rfl fun p _ =>
    (show _ = P.inj p * (a * q * b) * P.proj p by noncomm_ring).trans (by rw [eq, P.inj_mul])) full⟩

theorem exists_inside {ω} {P : ℕ → F} {A : ℕ → Set F} (h : Near K ω 0 ({P ·}) A) (fin : ∀ m, (A m).Finite) :
    ∃ Q : ℕ → F, (∀ m, Q m ∈ span Kᵐᵒᵖ (A m)) ∧ Null (emb K F) ω fun m => P m - Q m := by
  obtain ⟨Q, spec⟩ := exists_diagonal (l := late) (W := fun m => span Kᵐᵒᵖ (A m)) (ι := Set.Ioi (0 : ℚ)) (tendsto_id'.2 Nat.hyperfilter_le_atTop)
    (Q := fun η m Q => Small (emb K F) (η.1 * ω m) η.1 (P m - Q)) fun s => by
    obtain ⟨η, p, le⟩ := (s.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
    filter_upwards [h _ (half_pos p), h.nonneg] with m h pos
    have := (fin m).fintype
    obtain ⟨a, c, x, y⟩ := Models.exists_sum (w := ((↑) : A m → F)) (r' := η) (by rwa [Subtype.range_coe]) (by linarith)
    refine ⟨⟨(∑ i, i.1 * emb K F (c i)) * emb K F (1 - a), smul_mem _ (op _) (sum_mem fun i _ => smul_mem _ (op (c i)) (subset_span i.2))⟩, fun i k => ?_⟩
    exact .of_eq (b := P m + ∑ i, i.1 * emb K F (c i)) (by simp only [map_sub, map_one]; noncomm_ring)
      (y.trans (mul_le_mul_of_nonneg_right (by linarith [le i k]) pos)) (x.trans (le i k))
  exact ⟨(Q ·), (Q · |>.2), fun η p => let ⟨c, z, l⟩ := exists_pos_rat_lt p
    ((spec ⟨c, z⟩).and h.nonneg).mono fun m k => k.1.weaken (mul_le_mul_of_nonneg_right l.le k.2) l.le⟩

def spread (w : ι → K) (S : Set F) : Set F := ⋃ p, (emb K F (od (od (w p))) * ·) '' S

theorem close_spread [Fintype ι] (w : ι → K) (h : Close K δ r S S') : Close K (Fintype.card ι * δ) (Fintype.card ι * r) (spread w S) (spread w S') :=
  .iUnion fun p => (h.lmul _).subset le_rfl (Set.subset_iUnion_of_subset p le_rfl)

theorem spread_subset (w : ι → K) (l : S ⊆ span Kᵐᵒᵖ S') (h : ∀ s ∈ S', ∀ a, Commute s (od (od a))) : spread w S ⊆ span Kᵐᵒᵖ S' :=
  Set.iUnion_subset fun p => Set.image_subset_iff.2 <| l.trans <| (span_le (p := (span Kᵐᵒᵖ S').comap (lmul K _))).2 fun s m => by
    simpa [(h s m _).eq] using smul_mem (span Kᵐᵒᵖ S') (op (od (od (w p)))) (subset_span m)

namespace Bimodule
variable (B : Bimodule K F) {e : K} (P : Mx.Packing e (Fin N)) (w : Fin J × Fin N → K) {u : B.U}

theorem span_le (m : u ∈ B.L) (l : S ⊆ Submodule.span Kᵐᵒᵖ S') : B.span S u ≤ B.span S' u := Submodule.span_le.2 <| by
  rintro _ ⟨_, ⟨s, k, rfl⟩, rfl⟩
  rw [span, Set.image_image]
  exact map_mem_span (B.j.comp ev) (.mk' (fun a => B.x (ev a) u) (by simp)) (fun c a => show B.x (ev (a * emb K F c)) u = _ by
    rw [map_mul, ← x_x, ← map_ev, B.even c m, map_smul]; rfl) (l k)

def column (u : B.U) (z : F) (l : Fin J) : B.U := ∑ i, op (B.j (od (P.proj i))) • B.x (ev (emb K F (od (od (w (l, i)))) * z)) u

theorem span_column (m : u ∈ B.source e) (z) : .span _ (.range (B.column P w u z)) = B.span (spread w {z}) u := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => sum_mem fun i _ => Submodule.smul_mem _ _
    (subset_span ⟨_, ⟨_, Set.mem_iUnion.2 ⟨(l, i), z, rfl, rfl⟩, rfl⟩, rfl⟩))) (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨_, ⟨_, ⟨⟨l, i⟩, rfl⟩, z, rfl, rfl⟩, rfl⟩, rfl⟩
  refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (op (B.j (od (P.inj i)))) (subset_span (R := B.Φᵐᵒᵖ) (Set.mem_range_self (f := B.column P w u z) l)))
  simp only [column, Finset.smul_sum, smul_smul, ← map_mul od]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun _ _ ne => by rw [P.proj_inj_of_ne ne, map_zero, map_zero, op_zero, zero_smul], P.proj_inj, ← map_smul]
  exact congrArg _ m.2.symm

theorem column_sub (m : u ∈ B.L) (s z z' c l) : B.column P w u (ev s * z - z' * emb K F c) l = B.x (ev (ev s)) (B.column P w u z l) - op (B.j (ev c)) • B.column P w u z' l := by
  simp only [column, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, mul_sub, map_sub, LinearMap.sub_apply, smul_sub]
  congr! 2 with i
  · rw [map_smul, x_x, ← map_mul, map_oddEmbedding, (evenEmbedding_apart_oddEmbedding s _).commute.left_comm]
  · rw [← mul_assoc, map_mul, ← x_x, ← map_ev, B.even c m, map_smul, smul_smul, smul_smul, (evenEmbedding_apart_oddEmbedding ..).commute.eq]

def made (A : Set F) : AddSubgroup B.U := .closure {v | ∃ a ∈ A, ∃ u ∈ B.L, ∃ c, op (B.j (ev (od c))) • B.x (ev (od (ev a))) u = v}

theorem column_mem (h : B.Fills P) (m : u ∈ B.L) {z} (k : z ∈ Submodule.span Kᵐᵒᵖ (ev '' S)) (l) : B.column P w u (od z) l ∈ B.made S := sum_mem fun i _ => by
  obtain ⟨n, c, a, rfl⟩ := mem_span_set'.1 k
  rw [← map_smul]; simp only [map_sum, Finset.mul_sum, LinearMap.sum_apply]
  refine AddSubgroup.sum_mem _ fun p _ => ?_
  obtain ⟨s, k, e⟩ := (a p).2
  refine AddSubgroup.subset_closure ⟨s, k, _, (h.2 i u m).2, od (w (l, i)) * (c p).unop, ?_⟩
  rw [← map_smul, ← B.even _ (h.2 i u m).2, x_x, map_ev, ← map_mul, map_oddEmbedding, map_oddEmbedding, ← map_mul, ← map_mul, smul_eq, ← e, map_mul (emb K F), map_oddEmbedding, (evenEmbedding_apart_oddEmbedding s _).commute.left_comm]
end Bimodule

variable (𝒰 : Ultrafilter I) (term : I → ℕ) (B : I → Bimodule K F) {Γ : ℚ → ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U}

def Faint (Z : ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U) : Prop := ∃ y : I → F, Tendsto (‖y ·‖) 𝒰 (𝓝 0) ∧ ulim 𝒰 (fun q => Rk (Z q) ((B q).x (ev (y q))).range) = 0

structure AreFrames (d : ℕ) (m : ℝ) (A : ℚ → ℕ → Set F) (τ : ℚ) (ω : ℕ → ℝ) (P : ℚ → ℕ → F) (u : ℚ → ∀ q, Fin J → (B q).U) : Prop where
  mem {t} (q l) : t ≤ τ → u t q l ∈ (B q).made (A t (term q))
  carries {a b} {z : ℕ → F} {c : ℕ → K} : a ≤ τ → b ≤ τ → Null (emb K F) ω (fun i => ev (z i) * od (P a i) - od (P b i) * emb K F (c i)) →
    ∀ l, Faint 𝒰 B fun q => _ ∙ ((B q).x (ev (ev (z (term q)))) (u a q l) - op ((B q).j (ev (c (term q)))) • u b q l)
  long {t : ℚ} : 0 < t → t ≤ τ → ∀ ⦃Z⦄, Faint 𝒰 B Z → .ofReal (m * t ^ d) ≤ ulim 𝒰 fun q => Rk (span (B q).Φᵐᵒᵖ (.range (u t q))) (Z q)

variable {𝒰 term B}

theorem Rk_le_source {Φ U : Type} [OpField Φ] [AddCommGroup U] [Module Φᵐᵒᵖ U] {u v : U} {φ : Φ} {Z : Submodule Φᵐᵒᵖ U} (h : u - op φ • v ∈ Z) :
    Rk (Φᵐᵒᵖ ∙ u) Z ≤ .ofReal ‖φ‖ :=
  (Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self (op φ • v), _, h, add_sub_cancel ..⟩))).trans
    ((Rk.sup_self ..).trans_le ((Rk.anti_right bot_le).trans (Grand.Variety.Rk_smul_le ..)))

theorem null_of_le {f g k : I → ℝ≥0∞} (a : ulim 𝒰 g = 0) (b : ulim 𝒰 k = 0) (l : ∀ q, f q ≤ g q + k q) : ulim 𝒰 f = 0 :=
  bot_unique ((ultralimit_mono₂ l).trans (by simp [ultralimit_add₂, a, b]))

theorem close_image_oddEmbedding : Close K δ r S S' → Close K δ r (od '' S) (od '' S') := .imp_right fun ⟨y, a, b⟩ => ⟨od y, by simpa,
  (Rk_image_le od (od (F := F)).toAddMonoidHom (by simp) S fun _ m => let ⟨u, i, v, j, e⟩ := Submodule.mem_sup.1 m
    Submodule.mem_sup.2 ⟨_, map_mem_span od (od (F := F)).toAddMonoidHom (by simp) i, _, map_dvd od j, by simp [← e]⟩).trans b⟩

namespace Faint
variable {X Y : ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U}

theorem of_tendsto {ε : I → ℝ} (t : Tendsto ε 𝒰 (𝓝 0)) (h : ∀ q, Rk (X q) ⊥ ≤ .ofReal (ε q)) : Faint 𝒰 B X :=
  ⟨0, by simp, bot_unique ((ultralimit_mono₂ fun q => (Rk.anti_right bot_le).trans (h q)).trans (by simp [ultralimit_eq_iff_tendsto.2 (ENNReal.tendsto_ofReal t)]))⟩

theorem mono (h : Faint 𝒰 B X) (l : ∀ q, Y q ≤ X q) : Faint 𝒰 B Y := h.imp fun _ => .imp_right fun h => bot_unique ((ultralimit_mono₂ fun q => Rk.mono_left (l q)).trans h.le)

theorem sup : Faint 𝒰 B X → Faint 𝒰 B Y → Faint 𝒰 B fun q => X q ⊔ Y q := fun ⟨a, s, h⟩ ⟨b, t, k⟩ => by
  choose y x w l using fun q => exists_gcd (a q) (b q)
  have le {q c} (e : y q * c = c) : ((B q).x (ev c)).range ≤ ((B q).x (ev (y q))).range := by rw [← e, map_mul, map_mul]; exact LinearMap.range_comp_le_range ..
  exact ⟨y, squeeze_zero (fun _ => norm_nonneg _) l (by simpa using s.add t),
    null_of_le h k fun q => (Rk.sup_le_add ..).trans (add_le_add (Rk.anti_right (le (x q))) (Rk.anti_right (le (w q))))⟩

theorem map (z : I → F) : Faint 𝒰 B X → Faint 𝒰 B fun q => (X q).map ((B q).x (ev (z q))) := fun ⟨y, t, h⟩ =>
  ⟨fun q => z q * y q, squeeze_zero (fun _ => norm_nonneg _) (fun _ => rank_mul_le_right ..) t,
    bot_unique ((ultralimit_mono₂ fun q => by rw [map_mul, map_mul, Module.End.mul_eq_comp, LinearMap.range_comp]; exact Rk.map_le ..).trans h.le)⟩
end Faint

set_option maxHeartbeats 800000 in
theorem Tiles.exists_frames {A : ℚ → ℕ → Set F} {κ : ℕ → ℕ} {ω : ℕ → ℝ} {P : ℚ → ℕ → F} {v : ℝ} {τ : ℚ}
    (tiles : Tiles 𝒰 B Γ (fun t q => od '' (ev '' A t (term q))) (fun q => κ (term q)) d v m) (tendsto : Tendsto term 𝒰 late) (fin : ∀ t i, (A t i).Finite)
    (fine : Fine ω) (eq : ∀ i, J * ω i * (κ i * v) = m)
    (frames : ∀ t ≤ τ, Near K ω 0 ({P t ·}) (fun i => cut K (ω i) (A t i)) ∧ Near K ω 0 (fun i => cut K (ω i) (A t i)) ({P t ·})) :
    ∃ u, AreFrames (J := J) 𝒰 term B d m A τ ω P u := by
  obtain ⟨N, e, pack, ξ, sizes, long⟩ := tiles.exists_vector
  replace sizes : ∀ᶠ q in 𝒰, N q * ‖e q‖ ≤ 1 ∧ J * N q * ω (term q) ∈ Set.Icc 1 2 := sizes.mono fun q ⟨a, b, c⟩ => by
    have p : 0 < κ (term q) * v := (mul_nonneg (Nat.cast_nonneg _) tiles.pos.1.le).lt_of_ne' (right_ne_zero_of_mul ((eq _).trans_ne tiles.pos.2.ne'))
    rw [← eq (term q)] at b c
    exact ⟨a ▸ mul_inv_le_one, le_of_mul_le_mul_right (by linarith) p, le_of_mul_le_mul_right (by linarith) p⟩
  choose w w' one using fun q => exists_spread (Fin J × Fin (N q)) (constantOfNorm K (ω (term q)))
  choose! Q inside diff using fun t l => exists_inside (frames t l).1 fun _ => ((fin ..).image _).mul ((Set.finite_singleton _).image _)
  let Z (S : ℕ → Set F) (q) := (B q).span (spread (w q) (S (term q))) (ξ q)
  have null {S S' t} (close : Near K ω 0 S S') (a : ulim 𝒰 (fun q => Rk (Z S q ⊔ Z S' q) (Γ t q)) = 0) : ulim 𝒰 (fun q => Rk (Z S q) (Z S' q)) = 0 := by
    have key (η : ℝ) (p : 0 < η) := ultralimit_mono (𝒰 := 𝒰) (f := fun q => Rk (Z S q) (Z S' q))
      (g := fun q => .ofReal (J * η) + (Rk (Z S q ⊔ Z S' q) (Γ t q) + .ofReal (2 * η) * Rk (Γ t q) ⊥)) <| by
      filter_upwards [tendsto.eventually (close η p), sizes] with q close ⟨x, _, z⟩
      obtain ⟨y, l, k⟩ := (B q).of_close (close_spread (w q) close) (ξ q).2.1 (ξ q).2.2
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at l k
      exact ((tiles.even t q).le _ _ y).trans (add_le_add (k.trans (ENNReal.ofReal_le_ofReal (by nlinarith [show 0 ≤ J * η by positivity]))) (by gcongr; nlinarith))
    simp only [ultralimit_add₂, ultralimit_const₂, a, ultralimit_const_mul ENNReal.ofReal_ne_top, zero_add] at key
    have t (c : ℝ) : Tendsto (fun η => ENNReal.ofReal (c * η)) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      ((ENNReal.continuous_ofReal.comp (continuous_const_mul c)).tendsto' _ _ (by simp))
    simpa using ge_of_tendsto ((t J).add (ENNReal.Tendsto.mul_const (t 2) (.inr (tiles.size _)))) (eventually_nhdsWithin_of_forall key)
  have inner {t i} : span Kᵐᵒᵖ (cut K (ω i) (A t i)) ≤ span Kᵐᵒᵖ (ev '' A t i) := Submodule.span_le.2 <| by
    rintro _ ⟨s, k, _, ⟨_, rfl, rfl⟩, rfl⟩; simpa using smul_mem (span Kᵐᵒᵖ _) (op (od (constantOfNorm K (ω i)))) (subset_span k)
  have sub {t i z} (m : z ∈ span Kᵐᵒᵖ (cut K (ω i) (A t i))) : od z ∈ span Kᵐᵒᵖ (od '' (ev '' A t i)) := map_mem_span od (od (F := F)).toAddMonoidHom (by simp) (inner m)
  have comm {t i} : ∀ s ∈ od '' (ev '' A t i), ∀ a, Commute s (od (od a)) := by rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ a; exact (evenEmbedding_apart_oddEmbedding ..).commute.map od
  refine ⟨fun t q => (B q).column (pack q).1 (w q) (ξ q) (od (Q t (term q))), fun q _ l => (B q).column_mem _ _ (pack q).2 (ξ q).2.1 (inner (inside _ l _)) _, fun {a b z c} la lb val l => ?_,
    fun {t} p l X ⟨y, small, faint⟩ => ?_⟩
  · let err (i) := ev (z i) * od (Q a i) - od (Q b i) * emb K F (c i)
    obtain ⟨e, zero, small⟩ := ((val.add (((diff a la).od.mul_left fun i => -ev (z i)).add ((diff b lb).od.mul_right c))).congr (z' := err)
      fun i => by simp only [err, map_sub]; noncomm_ring).exists_seq
    choose y dvd rank using fun q => exists_dvd_all .univ fun p => emb K F (od (od (w q p))) * (err (term q) - err (term q) * emb K F (e (term q)))
    refine ⟨y, tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (norm_nonneg _), fun η p => ?_⟩, bot_unique ((ultralimit_mono₂ fun q => ?_).trans
      ((ultralimit_eq_iff_tendsto.2 (ENNReal.tendsto_ofReal ((UltraPower.tendsto_rank late e).comp tendsto))).trans (by simp [zero])).le)⟩
    · filter_upwards [sizes, tendsto.eventually (small (η / 3) (by positivity))] with q ⟨_, _, l⟩ k
      refine ((rank q).trans (Finset.sum_le_sum fun _ _ => (rank_mul_le_right ..).trans k)).trans_lt ?_
      simp; nlinarith
    have := (B q).column_sub (pack q).1 (w q) (ξ q).2.1 1 (err (term q)) (err (term q)) (e (term q)) l
    simp only [map_one, one_mul, Module.End.one_apply] at this
    dsimp only; rw [← (B q).column_sub _ _ (ξ q).2.1]
    refine (Rk_le_source (Set.mem_of_eq_of_mem this.symm ?_)).trans (by simp)
    exact sum_mem fun i _ => smul_mem _ _ (let ⟨r, e⟩ := dvd q (l, i) (Finset.mem_univ _); ⟨(B q).x (ev r) (ξ q), by rw [e, map_mul ev, Bimodule.x_x]⟩)
  have le {S : ℕ → Set F} (l : ∀ i, S i ⊆ span Kᵐᵒᵖ (od '' (ev '' A t i))) : ulim 𝒰 (fun q => Rk (Z S q) (Γ t q)) = 0 := bot_unique ((ultralimit_mono₂ fun q =>
    Rk.mono_left (le_iSup₂_of_le (ξ q).1 (ξ q).2.1 ((B q).span_le (ξ q).2.1 (spread_subset _ (l _) comm)))).trans (tiles.near p).le)
  have below := le (S := fun i => {od (Q t i)}) fun i => Set.singleton_subset_iff.2 (sub (inside t l i))
  simp only [(B _).span_column _ _ (ξ _).2]
  have n := null (t := t) (S := fun i => od '' cut K (ω i) (A t i)) (S' := fun i => {od (Q t i)})
    (((frames t l).2.trans (r' := 0) (B' := ({Q t ·})) fun η p => ((diff t l).small p).mono fun i k => by
      simpa using (k.close.subset le_rfl (Set.empty_subset {Q t i})).union.mono (Set.singleton_subset_iff.2
        (add_sub_cancel (Q t i) (P t i) ▸ add_mem (subset_span (.inl rfl)) (subset_span (.inr (by simp))))) subset_span).imp (A' := fun i => od '' cut K (ω i) (A t i))
        (B' := fun i => {od (Q t i)}) (fun _ _ _ k => by simpa using close_image_oddEmbedding k) |> (add_zero (0 : ℝ) ▸ ·))
    (null_of_le (le fun i => Set.image_subset_iff.2 fun _ m => sub (subset_span m)) below fun q => Rk.sup_le_add ..)
  have share := ultralimit_eq_iff_tendsto.2 (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal small) (.inr (tiles.size t)) (tendsto_ultralimit₂ ..) (by simp))
  refine le_trans ?_ ((ultralimit_mono₂ (𝒰 := 𝒰) fun q => ((tiles.even t q).le (Z (fun i => {od (Q t i)}) q) ⊥ (y q)).trans (add_le_add_left (Rk.triangle _ (X q) _) _)).trans
    (by simp only [ultralimit_add₂, bot_sup_eq, sup_bot_eq, faint, below, share]; simp [Z]))
  · refine (long t p).trans (le_trans ?_ (zero_add _).le)
    rw [← n, ← ultralimit_add₂]; refine ultralimit_mono ?_
    filter_upwards [sizes, tendsto.eventually (fine.rank (K := K))] with q ⟨_, k, _⟩ rank
    refine (Rk.mono_left ((B q).span_le (ξ q).2.1 fun s m => ?_)).trans (Rk.triangle ..)
    have := congrArg (fun c => s * emb K F (od (od c))) (one q (by simpa [rank] using k))
    simp only [map_one, mul_one, map_sum, Finset.mul_sum] at this
    obtain ⟨a, i, e⟩ := id m
    refine this ▸ sum_mem fun p _ => ?_
    rw [map_mul, map_mul, map_mul, ← mul_assoc]
    exact smul_mem _ (op _) (subset_span (Set.mem_iUnion.2 ⟨p, _, ⟨_, ⟨a, i, _, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, by simp [e, (comm s m _).left_comm]⟩))

end FormsAsCovers.Summit.Robustness.Bridge
