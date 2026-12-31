import Gln.GaussianModel.MaassForms.Variety.Cut.Rulings
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

noncomputable section
namespace RankTwoForms.Change
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

theorem hull_mul_le_sub {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {X Y D : Sys Ω} {C L Λ : ℝ} (h : Y.IsSub k D) (d : D.Over k ⊤) (x : X.Over k ⊤)
    (b : X.size ≤ C * X.rank) (l : 0 ≤ Λ) (p : 0 < L) :
    (D * X).hull k Λ ≤ (Y * X).hull k Λ + C * (D.hull k L - Y.rank / D.rank * Y.hull k L) + Λ * (D.hull k L / L) := by
  have key : (D * X).raw k Λ ≤ (Y * X).raw k Λ + Λ * (D.raw k L / L * X.rank) + (D.raw k L - Y.raw k L) * (C * X.rank) := by
    obtain ⟨Y, N, A, y, le, rfl, rfl⟩ := h
    obtain ⟨K, m⟩ : ∃ K, IsMinimiser k L N A K := ⟨_, isMinimiser (Sys.over_sys.1 d).1 p.le A⟩
    have e : exc N (Y ⊔ K) ≤ rawHull k L N A - rawHull k L Y A := by
      rw [sup_comm, Hulls.exc_sup_eq_sub_of_le le]; linarith [m.eq, rawHull_le (N := Y) (A := A) p.le m.mem]
    simp only [Sys.raw_sys_eq_unnormalisedHull]
    refine (Sys.raw_mul_le_add_excess l N (Y ⊔ K) A X).trans (add_le_add ?_ (mul_le_mul e b (x.pos.le.trans X.rank_le_size) ((exc_nonneg ..).trans e)))
    obtain ⟨P, B, R, h₁, h₂, h₃, -, c, d, rfl⟩ := X.exists_apart₄ Y K A ⊥
    rw [Maass.sys_mul (Class.sup _ h₁ h₂) h₃ c d, Maass.sys_mul h₁ h₃ c d, (On.indep_compl h₁ c).sup_inf (On.indep_compl h₂ c), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys]
    refine (unnormalisedHull_sup_le l ..).trans (add_le_add le_rfl ((unnormalisedHull_le_mul (Class.inf _ m.mem (Sys.over_sys.1 x).1) l).trans ?_))
    rw [excess_inf_sup_of_on_compl₂ h₂ h₃ c d]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((le_div_iff₀' p).2 m.mul_share_le) (exc_nonneg ..)) l
  rw [(d.mul x).raw_eq_rank_mul_hull, d.raw_eq_rank_mul_hull, ← Sys.rank_mul_hull h.source p.le, ← Sys.rank_mul_hull (Sys.source_mem_mul h.source x.source) l, Sys.rank_mul, Sys.rank_mul] at key
  have a := mul_le_mul_of_nonneg_right h.rank_le (mul_nonneg x.pos.le (Sys.hull_nonneg (X := Y * X) (k := k) l))
  obtain ⟨w, e⟩ : ∃ w, Y.rank = w * D.rank := ⟨_, (div_mul_cancel₀ _ d.pos.ne').symm⟩
  rw [e] at a key ⊢
  rw [mul_div_cancel_right₀ _ d.pos.ne', ← mul_le_mul_iff_right₀ (mul_pos d.pos x.pos)]
  rw [mul_div_assoc] at key; linarith

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y D M B B' : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {C L Λ t : ℝ}

theorem tendsto_hullIn_hull (x : 𝓕.Over X) (l : 0 ≤ Λ) : Tendsto (fun T : 𝓕.Pad => 𝓕.hullIn (T.sys * X) T.κ Λ) (𝓕.late .univ) (𝓝 (𝓕.hull X Λ)) := by
  simpa [hullOver_univ x l] using tendsto_hullOver .univ x l

omit [∀ n, Complete (Ω n)] in
theorem size_bound_nonneg (x : 𝓕.Over X) (b : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank) : 0 ≤ C :=
  have ⟨n, x, b⟩ := (x.and b).exists
  nonneg_of_mul_nonneg_left ((x.pos.le.trans (X n).rank_le_size).trans b) x.pos

private theorem hulls_mul_le_sub (h : ∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (D n)) (s : Tendsto (fun n => (Y n).rank / (D n).rank) 𝓕.𝒰 (𝓝 1)) (y : 𝓕.Over Y)
    (d : 𝓕.Over D) (x : 𝓕.Over X) (b : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank) (l : 0 ≤ Λ) (p : 0 < L) :
    𝓕.hull (D * X) Λ ≤ 𝓕.hull (Y * X) Λ + C * (𝓕.hull D L - 1 * 𝓕.hull Y L) + Λ * (𝓕.hull D L / L) := by
  refine le_of_tendsto_of_tendsto' (tendsto_hullIn_hull (d.mul x) l) (((tendsto_hullIn_hull (y.mul x) l).add
    (((tendsto_hullIn_hull d p.le).sub ((tendsto_hullIn_hull y p.le).const_mul 1)).const_mul C)).add (((tendsto_hullIn_hull d p.le).div_const L).const_mul Λ)) fun T => ?_
  have t {Z} (z : 𝓕.Over Z) {Λ} := tendsto_hullIn (Λ := Λ) (T.over.mul z) T.κ_pos
  refine le_of_tendsto_of_tendsto (t (d.mul x) l) (((t (y.mul x) l).add (((t d p.le).sub (s.mul (t y p.le))).const_mul C)).add (((t d p.le).div_const L).const_mul Λ)) ?_
  filter_upwards [h, d, x, b, T.over] with n h d x b o
  have u := T.κ_pos n
  have := o.pos
  have := div_le_div_of_nonneg_right (hull_mul_le_sub (h.mul_left o.source) (o.mul d).top x.top b (mul_nonneg l u.le) (mul_pos p u)) u.le
  simp only [mul_assoc, Sys.rank_mul] at this
  exact this.trans_eq (by simp only [Pi.mul_apply]; field_simp)

private theorem hull_axis_le {i} (m : 𝓕.Box M a) (v : 𝓕.Box B (Pi.single i t)) (v' : 𝓕.Box B' (Pi.single i t)) (x : 𝓕.Over X)
    (b : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank) (l : 0 ≤ Λ) : 𝓕.hull (B * M * X) Λ ≤ 𝓕.hull (B' * M * X) Λ := by
  have om := m.even.over
  have ob := v.even.over
  have ob' := v'.even.over
  have c0 := size_bound_nonneg x b
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d0, small⟩ := hull_mul_le ((ob'.mul om).mul x) l (half_pos e)
  let f (η : ℝ) := ∏ j, ((Pi.single i t + a : Fin 2 → ℝ) j + 3 * η)
  obtain ⟨L, p, big, tiny⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (f 0)).and
    ((tendsto_id.const_div_atTop (Λ * f 0)).eventually_lt_const (half_pos e)))).exists
  obtain ⟨η, e0, h⟩ := Degree.exists_small (fun η => max (2 * η - δ) (C * (f η - f 0) + Λ * (f η / L) - ε / 2)) (b := 0) (by simpa [d0, mul_div_assoc] using tiny)
  obtain ⟨V, k⟩ := 𝓕.exists_axis i zero_le_one
  obtain ⟨j, time⟩ := exists_timed k.even.over (k.even.thin (by simp)) (show 0 ≤ t by simpa using v.even.nonneg i)
  obtain ⟨T, w, ab⟩ := exists_pad (𝓕 := 𝓕) (X := Sum.elim (fun r : ℕ => B * V ^ r) fun r : ℕ => B' * V ^ r)
    (Sum.rec (fun r => ob.mul (k.even.over.pow r)) fun r => ob'.mul (k.even.over.pow r)) fun _ => e0
  have cut {B} (v : 𝓕.Box B (Pi.single i t)) (ab : ∀ r : ℕ, 𝓕.Absorbed (T.sys * (B * V ^ r)) T.κ) :=
    ((T.isPad_mul v (by simpa using ab 0)).hasCut_exact time k.even (by simpa only [mul_assoc]) (by simpa [w])).exact time
  obtain ⟨K, c⟩ := cut v fun r => ab (.inl r)
  obtain ⟨K', c'⟩ := cut v' fun r => ab (.inr r)
  have z := Real.exp_pos (-t)
  have y := (c.mul_right (T.over.mul ob')).mul_right om
  have y' := (mul_comm (T.sys * B') _ ▸ c'.mul_right (T.over.mul ob)).mul_right om
  obtain ⟨s, D, d, le, -, sub⟩ := y.sup y'
  obtain rfl := le.antisymm (d.share_le time)
  have od := d.over_left z
  have share {Y} (y : 𝓕.IsCut V j (.exp (-t)) Y (T.sys * B * (T.sys * B') * M)) : Tendsto (fun n => (Y n).rank / (D n).rank) 𝓕.𝒰 (𝓝 1) :=
    div_self z.ne' ▸ (y.share.div d.share z.ne').congr' (d.over.mono fun n o => div_div_div_cancel_right₀ o.pos.ne' _ _)
  have h₁ : 𝓕.hull (B * M * X) Λ ≤ 𝓕.hull (D * X) Λ := by
    have oy := (y'.over_left z).mul x
    refine ((covers_mul ((ob.mul om).mul x) ((c'.over_left z).mul T.over)).hull_le (by convert oy using 1; ac_rfl) ((ob.mul om).mul x) l).trans ?_
    have := hullOver_tail (s := .univ) (K := K' * (T.sys * B) * M * X) (od.mul x) ((sub.and x).mono fun n h => h.1.2.mul_right h.2.source)
      ((share y').congr' (x.mono fun n o => by simp [mul_div_mul_right _ _ o.pos.ne'])) le_rfl l
    simp only [hullOver_zero oy, hullOver_zero (od.mul x), hullOver_univ oy l, hullOver_univ (od.mul x) l, sub_zero, one_mul] at this
    convert this using 2; ac_rfl
  have h₂ := small (K * T.sys) ((c.rational z (T.rational.mul v.even.rational)).mul T.rational) fun u => by
    have := c.deg_le time z (T.even.mul v.even) k.even u
    rw [deg_mul (c.rational z (T.rational.mul v.even.rational)) T.rational, T.even.deg_eq, w]
    simp [w, Pi.single_apply] at this; linarith [(max_lt_iff.1 h).1]
  have h₃ : 𝓕.hull D L ≤ f η := by
    obtain ⟨U, u, ab⟩ := exists_pad (fun _ : Unit => d.over) fun _ => e0
    refine (U.isPad.hull_le od p.le).trans (mul_comm D _ ▸ ((d.mul_right U.over).hullIn_le time z
      ((((T.even.mul v.even).mul (T.even.mul v'.even)).mul m.even).mul U.even) k.even (mul_comm U.sys _ ▸ ab ()) U.κ_pos p.le).trans_eq ?_)
    exact Finset.prod_congr rfl fun _ _ => by simp [w, u, Pi.single_apply]; ring
  have h₄ : f 0 ≤ 𝓕.hull (K * (T.sys * B') * M) L := by
    have o := (c.over_left z).mul T.over
    convert (covers_mul (ob'.mul om) o).hull_le ((ob'.mul om).mul o) (ob'.mul om) p.le using 1
    · rw [(v'.mul m).hull_eq p.le]; simpa [f] using big
    · congr 1; ac_rfl
  have h₅ := hulls_mul_le_sub (sub.mono fun _ h => h.1) (share y) (y.over_left z) od x b l p
  rw [show K * (T.sys * B') * M * X = B' * M * X * (K * T.sys) by ac_rfl, one_mul] at h₅
  grw [h₃, ← h₄] at h₅
  linarith [(max_lt_iff.1 h).2]

theorem _root_.Maass.Varieties.Box.hull_mul_congr (v : 𝓕.Box B a) (v' : 𝓕.Box B' a) (x : 𝓕.Over X) (b : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank) (l : 0 ≤ Λ) :
    𝓕.hull (B * X) Λ = 𝓕.hull (B' * X) Λ := by
  suffices ∀ {B B'}, 𝓕.Box B a → 𝓕.Box B' a → 𝓕.hull (B * X) Λ ≤ 𝓕.hull (B' * X) Λ from (this v v').antisymm (this v' v)
  have key {B} (v : 𝓕.Box B a) : ∃ V : Fin 2 → _, (∀ i, 𝓕.Box (V i) (Pi.single i (a i))) ∧ 𝓕.hull (B * X) Λ = 𝓕.hull (V 0 * V 1 * X) Λ := by
    obtain ⟨V, h, e⟩ := v.exists_factors
    refine ⟨V, fun i => (h i).box (i := i) (by simp +contextual), ?_⟩
    rw [← hullOver_univ (v.even.over.mul x) l, ← hullOver_univ (((h 0).over.mul (h 1).over).mul x) l]
    exact congrFun (hullOver_congr (e.mono fun n e => by simp [← e])) Λ
  intro B B' v v'
  obtain ⟨V, h, e⟩ := key v
  obtain ⟨W, k, f⟩ := key v'
  rw [e, f, mul_comm (W 0)]
  exact (hull_axis_le (h 1) (h 0) (k 0) x b l).trans (mul_comm (V 1) _ ▸ hull_axis_le (k 0) (h 1) (k 1) x b l)

end RankTwoForms.Change
