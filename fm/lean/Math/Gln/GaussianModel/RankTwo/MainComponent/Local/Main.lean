import Gln.GaussianModel.RankTwo.MainComponent.Local.Jensen
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Copies

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {Y : I → K.Mod Unit} {a b k Θ : ℝ}

theorem Surface.Rect.seen (h : 𝓢.Rect 𝒰 N.familySample a b) (y : 𝓢.Has 𝒰 N Y 0 k) (p : 0 ≤ k) : 𝓢.grids.Seen 𝒰 N Y k := by
  have v (i) (C : Grid K P 𝓢.grids.Ω) (r Θ) : WithinEach (fun _ => Y i) fun ω => twist k (N.lat i) ⊔ C.van (N.ker i) ω {r} univ Θ :=
    ⟨k, fun _ => le_sup_of_le_left ((twist k).mono (y.le i))⟩
  refine ⟨y.le, 4 * k * (b + 1 + k) + 2, fun R r Θ t => lenLe_row r (v · · · Θ) fun ε e => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_of_lt (f := (Θ * ·)) (c := 1) (by simp)
  filter_upwards [h.sees, (h.gaussShare_eq_zero_iff y.le).1 y.gauss δ d] with i s z
  obtain ⟨g, e₁, e₂⟩ : ∃ g, (N.familySample i).source = perm g (N.source i) ∧ (N.familySample i).kernel = fun z => perm g (N.ker i z) := Samp.exists_perm ..
  have n := h.rank_pos i
  filter_upwards [s k p Θ t _ n (move g (Y i)) (by rw [e₁, ← move_lat]; exact (move g).mono (y.le i)), 𝓢.gauss.law,
    𝓢.grids.len_move g (N.ker i) (Y i) (twist k (lat (N.source i)))] with C s law m r
  replace s := s r
  simp only [e₁, e₂, ← move_lat, ← move_twist, ← move_sub, ← Hom.map_sup, len_move, Grid.len, m] at s
  have := y.le i
  have B := bdd_len (Y i) (vanish (N.lat i) (N.ker i) fun _ => k)
  have := (le_abs_self _).trans ((𝓢.grids.mean.abs_le (((Bdd.const _).mul (v i C r Θ).bdd).sub ((Bdd.const Θ).mul (B.comp (𝓢.gauss.pt C · r))))).trans s)
  rw [Weight.map_sub, Weight.const_mul _ _ Θ, law r _ B] at this
  rw [← Fam.lenShare_ker (y.le i).within, Weight.lenShare] at z
  unfold Grid.len; nlinarith [mul_le_mul_of_nonneg_left z t]

theorem Grids.Determined.share_eq_zero {G : Grids K 𝓢.w} (h : G.Determined 𝒰 N Y Θ 0) (n : 𝓢.Even N.familySample) (l : Y ≤ N.lat) : 𝓢.share 𝒰 N Y Θ = 0 := by
  refine (n.share_nonneg l _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun δ d => (n.share_le_add l _ (Θ - δ : ℝ)).trans ?_)
  suffices 𝓢.share 𝒰 N Y (Θ - δ : ℝ) = 0 by rw [this]; simp [d.le]
  refine (n.share_eq_zero_iff l).2 fun ε e => (h (ε * (δ / 2)) (by positivity)).mono fun i h => eventually_const (f := G.filter).1 ?_
  filter_upwards [h, G.law, G.long δ, G.fine (half_pos d), G.eventually_on (N.ker i), G.eventually_lies (Y i)] with C h law L f a y
  obtain ⟨r⟩ : Nonempty C.ρ := by by_contra! n; simp [d.not_ge] at L
  obtain ⟨t, -, m, m'⟩ := Axis.exists_subset (univ : Finset C.γ) d.le
  replace m' : δ / 2 ≤ C.γ.mass t := by obtain rfl | _ := m' <;> linarith [L.2, f.2]
  have i₀ := l i; have b := i₀.trans (lat_le_ball _)
  have B (s t Θ) := (WithinEach.of_ball (fun _ => b) fun ω => C.ball_le_van (A := N.ker i) (ω := ω) (s := s) (t := t) (Θ := Θ)).bdd
  have A := G.mean.mono (fun ω => by
    refine le_trans ?_ (len_mono (inf_le_left (b := C.van (N.ker i) ω univ univ δ)) (C.van_mono subset_rfl (subset_univ t) le_rfl) C.within_van)
    simpa using C.newton (s₀ := ∅) (s₁ := {r}) (t₁ := ∅) (by simpa using d.le) m a y b (by simp) (by simp) ω (Θ - δ)) (.sum t fun c => B {r} {c} (Θ - δ)) (B {r} univ Θ)
  have E (c) : (G.mean fun ω => len (Y i) (C.van (N.ker i) ω {r} {c} (Θ - δ))) = C.μ * 𝓢.w.lenShare (vanish (N.lat i) (N.ker i) fun _ => Θ - δ) (Y i) := by
    rw [Weight.lenShare, ← law r c _ (bdd_len _ _), ← Weight.const_mul]; congr 1; ext ω
    rw [C.van_point, Hom.map_sup, sup_comm (sub _), ← sup_assoc, len_sup_jets ((C.cone ω).on_ker r c) y (by sites) (by within), Cone.exc_ker]
    refine congrArg _ (len_congr_right ?_)
    rw [Fam.lat, inf_vanish_lat (A := N.ker i) (i₀.trans (lat_le_sub _)) inf_le_left, vanish_ball]
  replace h := (C.mean_len_le_iff _).1 (h r ∅ (by simp))
  simp only [Weight.map_sum, E, sum_const, nsmul_eq_mul, Fam.lenShare_ker i₀.within, C.van_empty', inf_top_eq] at A h
  replace h := A.trans h
  have := C.pos; have := C.γ.pos; have := mul_pos e (n.rank_pos i)
  change 𝓢.w.lenShare (vanish _ _ fun _ => Θ - δ) _ ≤ _
  generalize 𝓢.w.lenShare _ (Y i) = x at h ⊢
  have : C.γ.mass t * x ≤ δ / 2 * (ε * 𝓢.w (N.familySample i).rank) := by unfold Axis.mass; field_simp at h; linarith
  by_contra! _; nlinarith

instance : Rows 𝓢 𝒰 where
  rows h y p := h.plain.determined_rows (h.seen y p)
  columns h y p := h.plain.determined_cols 𝓢.alike_swap (h.seen y p) p
  exponent {N a b Y k} h y := by
    refine ⟨y.le, (le_total (k - min a b) 0).elim (fun l => Surface.share_of_nonpos y.le fun _ => l) fun l => ?_, y.gauss⟩
    have p : 0 ≤ k := by linarith [le_min h.fst_nonneg h.snd_nonneg]
    obtain e | e := min_choice a b <;> rw [e] at l ⊢
    · exact Grids.Determined.share_eq_zero (by simpa using h.plain.determined_cols 𝓢.alike_swap (h.seen y p) p l) h.toEven y.le
    · exact Grids.Determined.share_eq_zero (by simpa using h.plain.determined_rows (h.seen y p) l) h.toEven y.le

end RankTwoForms.Component
