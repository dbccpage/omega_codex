import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Slopes
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Wall

namespace SteinbergRankThree.Descent.Walls.Cut
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology Pieces

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {u : ℕ → ℕ} {a : Fin 2 → ℝ} {α ν ε : ℝ}

theorem eventually_gentle_scale {N A : ℕ → (Fun k).Sub Unit} (t : (S.V.family.scale u).Even (fun n => sys (N n) (A n)) a) (small : ∀ i, a i ≤ α) (p : 0 < α)
    (l : 2 * α < ν) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∃ B, Gentle S B (ν * (S.V.family.scale u).unit n) ∧ dist (N n ⊓ B) (N n ⊓ A n) ≤ ε * exc (N n) (A n) := by
  have r := t.rational
  obtain ⟨B, le, move, c⟩ := r.exists_converges
  obtain ⟨share, -, back⟩ := Limit.tendsto_share t.over (.of_forall le) move
  have d i := (back.deg_le c.rational.over r i).trans_eq (congrFun t.deg_eq i)
  have up i : a i ≤ (S.V.family.scale u).tilt (fun n => sys (N n) (A n)) i α := by
    simpa [t.deg_eq, t.upper_eq i p.le, t.lower_eq i p, small] using r.sub_le_upper_add_lower i p.le
  have lim := ((share.mul ((c.tendsto 0).add (c.tendsto 1))).sub ((t.over.tendsto_tilt 0 p.le).add (t.over.tendsto_tilt 1 p.le))).add (move.const_mul ν)
  filter_upwards [lim.eventually_le_const (u := (ν - 2 * α) * ε) (by linarith [d 0, d 1, up 0, up 1, mul_pos (sub_pos.2 l) e]), c.term, t.over] with n h f o
  have z := (S.V.family.scale u).unit_pos n
  generalize (S.V.family.scale u).unit n = w at *
  replace f : S.Fixed _ := f
  obtain ⟨cn, fa, r0⟩ : S.V.const _ ∧ S.V.field _ ∧ _ := Sys.over_sys.1 o
  obtain ⟨-, fb, r1, b⟩ := Surf.fixed_sys.1 f
  rw [inf_of_le_right (le n)] at b
  obtain ⟨Y, y, lo, -, min⟩ := exists_raise fb (Class.top _) le_top (ν * w)
  refine ⟨Y, ⟨y, fun Z z l _ => by linarith [(min Z z (lo.trans l) le_top).1]⟩, ?_⟩
  have h₁ := (min _ b le_rfl le_top).1
  have h₂ := sum_tiltHt_le (S.V.field.inf (S.V.le cn) fa) y (mul_pos p z).le
  have h₃ := dist_triangle_left Y (N n ⊓ A n) (B n)
  have h₄ := dist_inf_inf (N n) Y (N n) (N n ⊓ A n)
  have h₅ := sum_tilt_sys cn fa (α * w)
  rw [dist_of_le lo] at h₃
  rw [inf_left_idem, dist_self, zero_add] at h₄
  rw [dot_one_chern b] at h₁
  simp only [Fin.sum_univ_two] at h₁ h₂ h₅
  simp only [Varieties.scale_term, Variety.family_term, ← f.cls_fst, f.cls_fst_sys, inf_of_le_right (le n), ← add_div] at h
  erw [h₅] at h
  field_simp at h
  rw [mul_comm w α] at h
  refine h₄.trans (le_of_mul_le_mul_left ?_ (mul_pos (sub_pos.2 l) z))
  linarith [mul_le_mul_of_nonneg_left h₃ (mul_nonneg (show 0 ≤ ν by linarith) z.le)]

theorem exists_sloped {T} (t : (S.V.family.scale u).Even T a) (small : ∀ i, a i ≤ α) (p : 0 < α) (l : 2 * α < ν) : letI 𝓕 := S.V.family.scale u
    ∃ N A B : ℕ → _, (fun n => sys (N n) (A n)) = T ∧ (∀ᶠ n in hyperfilter ℕ, Gentle S (B n) (ν * 𝓕.unit n)) ∧
      Tendsto (fun n => dist (N n ⊓ B n) (N n ⊓ A n) / exc (N n) (A n)) (hyperfilter ℕ) (𝓝 0) := by
  obtain ⟨N, A, rfl⟩ : ∃ N A : ℕ → _, T = fun n => sys (N n) (A n) := ⟨_, _, funext fun n => (T n).sys_source.symm⟩
  obtain ⟨ε, pos, lim, h⟩ := exists_slow_pos fun _ => eventually_gentle_scale t small p l
  obtain ⟨B, h⟩ := h.choice
  exact ⟨N, A, B, rfl, h.mono fun _ => And.left, squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..))
    (h.mono fun n h => div_le_of_le_mul₀ (exc_nonneg ..) (pos n).le h.2) lim⟩

end

theorem incl_of_move {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N A B : Ω.Sub Unit} {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (p : 0 < exc N A)
    (d : dist (N ⊓ B) (N ⊓ A) ≤ ε / 2 * exc N A) : 0 < exc N B ∧ Sys.Incl k ε (sys N B) (sys N A) ∧ Sys.Incl k ε (sys N A) (sys N B) := by
  have h := Hulls.excess_le_add_inf₂ N A B
  grw [excess_mono₃ (le_refl (N ⊓ B)) (inf_le_right : N ⊓ A ≤ A), excess_le_dist₂ (N ⊓ B), d, e1] at h
  have := mul_nonneg e0 p.le
  have := mul_le_mul_of_nonneg_left h e0
  exact ⟨by linarith, Sys.incl_sys le_rfl (by linarith) (by linarith), Sys.incl_sys le_rfl (by rw [dist_comm]; linarith) (by linarith)⟩

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {X Y : Sys (Fun F.k)} {μ ν α : ℝ}

theorem wall_sys {N B} : Wall e μ (sys N B) ↔ F.S.V.const N ∧ 0 < exc N B ∧ ∃ A, Gentle K.S A μ ∧ Fun.map e.emb A = B := by
  refine ⟨fun ⟨N', A, n, a, b, p, eq⟩ => ?_, fun ⟨n, p, A, a, eq⟩ => ⟨N, A, n, a.1, a.2, eq ▸ p, eq ▸ rfl⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq
  exact ⟨by simpa, by rwa [← Sys.rank_sys, ← eq, Sys.rank_sys], perm g A, (gentle_perm g).2 ⟨a, b⟩, by simp⟩

theorem wall_const {Q} (q : F.S.V.const Q) (z : Q ≠ ⊥) : Wall e 0 (sys Q ⊥) :=
  wall_sys.2 ⟨q, (Sys.over_sys.1 (Sys.over_const (F := ⊤) q z)).2.2, ⊥, ⟨Class.bot _, fun Y _ _ _ => by
    simp [Surf.Chern.const (S := K.S) (Class.bot _)]; linarith [(Surf.nef_chern (S := K.S) Y).fst_nonneg 0, (Surf.nef_chern (S := K.S) Y).fst_nonneg 1]⟩, by simp⟩

theorem wall_mul (x : Wall e μ X) (y : Wall e ν Y) : Wall e (μ + ν) (X * Y) := by
  obtain ⟨N, _, N', _, R, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  obtain ⟨c, p, A, g, rfl⟩ := wall_sys.1 x
  obtain ⟨d, q, A', h, rfl⟩ := wall_sys.1 y
  rw [sys_mul n a n' a', wall_sys, excess_inf_sup_of_on_compl₂ n a n' a']
  exact ⟨Class.inf _ c d, mul_pos p q, _, ⟨Class.sup _ g.1 h.1, g.2.sup h.2 g.1 h.1 ((SitedFieldEmbedding.on_iff _).1 a) ((SitedFieldEmbedding.on_iff _).1 a')⟩, by simp⟩

theorem wall_pow (x : Wall e μ X) : ∀ m : ℕ, Wall e (m * μ) (X ^ m)
  | 0 => by simpa [← Sys.one_def] using wall_const (e := e) (Class.top _) (by simp [← rk_eq_zero])
  | m + 1 => by simpa [pow_succ, add_mul] using wall_mul (wall_pow x m) x

theorem fixed_of_wall (x : Wall e μ X) : F.S.Fixed X := by
  obtain ⟨N, A, n, a, -, p, rfl⟩ := x
  have a := e.change.subsheaf a
  exact Surf.fixed_sys.2 ⟨n, a.1, p, Class.inf _ (Surf.subsheaf_const n) a⟩

theorem exists_walls (e : K.Hom F) {u T a} (t : (K.S.V.family.scale u).Even T a) (small : ∀ i, a i ≤ α) (p : 0 < α) (l : 2 * α < ν) :
    letI 𝓕 := F.S.V.family.scale u; letI X := e.change.toChange.family.sys T
    ∃ Y, 𝓕.Incl Y X ∧ 𝓕.Incl X Y ∧ ∀ᶠ n in hyperfilter ℕ, Wall e (ν * 𝓕.unit n) (Y n) := by
  obtain ⟨N, A, B, rfl, b, move⟩ := exists_sloped t small p l
  have key {ε : ℝ} (z : 0 < ε) := (t.over.and (move.eventually_le_const (half_pos (lt_min z one_pos)))).mono fun n ⟨o, d⟩ =>
    have p := (Sys.over_sys.1 o).2.2
    incl_of_move (k := F.S.V.const) (N := Fun.map e.emb (N n)) (A := Fun.map e.emb (A n)) (B := Fun.map e.emb (B n)) (lt_min z one_pos).le (min_le_right ..)
      (by simpa using p) (by simpa using ((Fun.map e.emb).dist_eq ..).trans_le ((div_le_iff₀ p).1 d))
  have eq n : e.change.toChange.family.sys (fun n => sys (N n) (A n)) n = sys (Fun.map e.emb (N n)) (Fun.map e.emb (A n)) :=
    (e.change.toChange_sys _).trans ((Sys.map_sys _ trivial trivial).trans (by simp))
  refine ⟨fun n => sys (Fun.map e.emb (N n)) (Fun.map e.emb (B n)), fun _ z => (key z).mono fun n h => eq n ▸ h.2.1.mono (min_le_left ..),
    fun _ z => (key z).mono fun n h => eq n ▸ h.2.2.mono (min_le_left ..), ?_⟩
  filter_upwards [key one_pos, b, (e.change.toChange.family.scale u).over t.over] with n h b o
  exact wall_sys.2 ⟨(Sys.over_sys.1 (eq n ▸ o)).1, h.1, _, b, rfl⟩

end SteinbergRankThree.Descent.Walls.Cut
