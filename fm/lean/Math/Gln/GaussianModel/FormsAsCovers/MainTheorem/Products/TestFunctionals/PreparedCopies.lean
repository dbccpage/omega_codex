import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Main

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union
open Tests.Filtration hiding gap
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' E'' : Stage F} {w g : Point}
  {τ : ι → Transport.Test H} {A δ : ℝ}

open Stage

section

variable {Y Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {r r' : ℝ} (f : Rough.Copy r M M') {a : Deg H}

theorem isPrepared_congr (h : f.IsPrepared) (e : r = r') {f' : Rough.Copy r' M M'} (l : f.lim = f'.lim) (k : @f.hom = @f'.hom) : f'.IsPrepared := by
  cases e; cases f; cases f'; cases l; cases k; exact h

variable [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y'.C (M'.obj a)] (c : IsConvex a.1) (z : 0 ≤ r)
include c z

theorem excess_space_le (V U) : xs (f.space a V) (f.space a U) ≤ r * xs V U := by
  have mono : Monotone (f.space a) := fun _ _ l => biSup_mono fun _ h => h.trans l
  have fin {V} (h : Submodule.FG V) : xs (f.space a V) ⊥ = r * xs V ⊥ := by
    obtain ⟨p, k⟩ := exists_projection h
    have := (Rough.Copy.Holds.top (f := f) c).map (f.takes_lim c c p)
    rw [Submodule.map_top, k.range] at this
    rw [this.space_eq, this.excess_map_lim_bot_eq_mul]
  have up := (relLength_mono₂ (mono (Rk.le_closure (V ⊔ U))) le_rfl).trans_eq (fin (Saturated.fg (Rk.closed_closure _)))
  rw [xs.eq_1 (Rk.closure _), Gauge.closure_left, ← xs] at up
  have low : r * xs U ⊥ ≤ xs (f.space a U) ⊥ := Frame.le_of_mul_eta r fun η p => by
    obtain ⟨Z, l, h, k⟩ := Rk.exists_fg_near (Rk_finite U ⊥) (ENNReal.ofReal_pos.2 p).ne'
    have : xs U Z < η := sup_bot_eq Z ▸ ENNReal.toReal_lt_of_lt_ofReal k
    nlinarith [relLength_of_le₂ l, fin h, relLength_mono₂ (mono l) (le_refl ⊥)]
  rw [excess_eq_sup_bot_sub_bot V U]
  linarith [relLength_mono₂ (mono (le_sup_left (a := V) (b := U))) (le_refl (f.space a U)), relLength_of_le₂ (mono (le_sup_right (a := V) (b := U)))]

end

namespace Copy

def IsPrepared (c : Copy E E') : Prop := ∀ n, (c.level n).IsPrepared

variable {c : Copy E E'}

theorem IsPrepared.trans (h : c.IsPrepared) (c' : Copy E' E'') : (c.trans c').IsPrepared := fun n =>
  isPrepared_congr _ ((h n).trans (c'.level n) (div_pos (E''.pos n) (E'.pos n)) (isSheaf_of (E''.sheaf n))) (div_mul_div_cancel₀ (E'.pos n).ne') rfl rfl

theorem IsPrepared.pow (h : c.IsPrepared) (m) : (c.pow m).IsPrepared := fun n => isPrepared_congr _ ((h n).pow _) (mul_div_mul_left _ _ (m.pos n).ne').symm rfl rfl

end Copy

theorem Stage.exists_prepared [NeZero d] (E : Stage F) : ∃ (E' : Stage F) (c : Copy E E'), c.IsPrepared ∧ E'.unit = E.unit ∧ ∀ g, Sub.size (⊤ : E'.Sub) g = Sub.size (⊤ : E.Sub) g := by
  obtain ⟨f, null, pos⟩ := F.exists_null
  obtain ⟨g, onto⟩ := exists_surjective_nat Point
  obtain ⟨k, large⟩ := F.count
  choose ε p small using fun n => (eventually_all.2 fun j : Fin (k n) => ((continuous_mul_const (X.vol (F.deg (g j) n) / E.unit n)).norm.tendsto' 0 0
    (by simp)).eventually_le_const (pos n)).exists_gt
  choose Y M c sheaf prep keeps all using fun n => (isSheaf_of (E.sheaf n)).exists_prepared F.big (p n)
  have lim a : Tendsto (fun n => dim (M n) (F.deg a n) / E.unit n) F.𝒰 (𝓝 (Sub.size (⊤ : E.Sub) a)) := by
    obtain ⟨j, rfl⟩ := onto a
    simpa only [add_zero, term_top, (all _ (F.convex_deg ..)).1, add_div, mul_div_assoc] using! (Sub.tendsto_size (g j) (⊤ : E.Sub)).add
      (squeeze_zero_norm' ((large.eventually_gt_atTop j).mono fun n l => small n ⟨j, l⟩) null)
  obtain ⟨κ, q, tame⟩ := (eventually_mem_nhdsWithin.and (E.eventually_kernels 1)).exists
  obtain ⟨m, tame⟩ := tame.exists
  let E' : Stage F := ⟨Y, E.unit, M, E.pos, (sheaf · |>.plain), (sheaf · |>.regular), (sheaf · |>.thick),
    ⟨_, ((lim 1).eventually_le_const (lt_add_one _)).mono fun n => (div_le_iff₀ (E.pos n)).1⟩, ⟨m * 2 ^ κ, κ, q, tame.mono fun n h θ i => by
      obtain ⟨δ, p, a⟩ := F.ample n
      have r := F.convex_sub (g := Dir.rest.by 1) (e := 1) (s := 1) (t := 1) (fun i => by cases i <;> simp) n
      rw [mul_assoc m, ← Real.mul_rpow zero_le_two i.1.le]
      exact (all n (F.convex_deg 1 n)).2 (Divisors.smul_mem i.1.le (F.convex_deg 1 n)) (mul_pos i.1 p) ((h _ (F.convex_deg 1 n) (conv (convex P).Convex.zero_mem)).2 _
        (mul_pos two_pos i.1) _ (conv (Divisors.smul_mem i.1.le (Divisors.add_mem a r)) (by simp [F.deg_by, Frame.dir, Tests.Space.polar]; module)))⟩,
    tendsto_nhds_unique (Sub.tendsto_size ..) (E.null_face (g := Function.update 1 .slow 0) (by simp)) ▸ lim _⟩
  exact ⟨E', .ofLevels c (fun n => (div_self (E.pos n).ne').symm) (keeps · _), fun n => isPrepared_congr _ (prep n) (div_self (E.pos n).ne').symm rfl rfl, rfl,
    fun a => tendsto_nhds_unique ((Sub.tendsto_size ..).congr (term_top _)) (lim a)⟩

section

variable [NeZero d] {c : Copy E E'} {π : E'.Endo 0} (corner : c.IsCorner π) {Z : E.Sub} {Z' : E'.Sub}
  (near : ∀ o ∈ F.wideBox w, Z'.IsTame (g + o) ∧ ∃ S S', c.Holds (g + o) S S' ∧ jump (g + o) S + jump (g + o) (π.push S') +
    gap (g + o) (.principal Z) (.principal S) + gap (g + o) (.principal Z') (.principal (π.push S')) ≤ δ)
include corner near

theorem eventually_tracks {η} (p : 0 < η) : ∀ᶠ x in F.𝒱, ∀ a ∈ Rough.ray (F.step w x) (F.centre w • F.step w x) (half d),
    letI V := (c.level x.2).space _ ((Z x.2).1 (a + F.deg g x.2))
    xs ((Z' x.2).1 _) V ≤ (quotientIrregularity w g Z + δ + 10 * η) * E'.unit x.2 ∧ xs V ((Z' x.2).1 _) ≤ (quotientIrregularity w g Z + δ + 10 * η) * E'.unit x.2 := by
  choose! tame S S' holds near using near
  filter_upwards [(F.tendsto_width w).eventually ((F.wideBox w).eventually_all.2 fun o _ => ((excess_le_of_within (g + o) Z (S o) p).and (excess_le_of_within (g + o) (S o) Z p)).and
      ((excess_le_of_within (g + o) Z' (π.push (S' o)) p).and (excess_le_of_within (g + o) (π.push (S' o)) Z' p))),
    (F.wideBox w).eventually_all.2 fun o m => eventually_all.2 fun j : Fin (2 * F.centre w + 1) => F.eventually_𝒱
      (p := fun x => (c.level x.2).Holds (F.deg (g + o + j.1 • reciprocalStep x.1) x.2) ((S o x.2).1 _) ((S' o x.2).1 _))
      (.of_forall fun k => holds o m (j.1 • reciprocalStep k) (F.near_deg _))] with x rows held a m
  obtain ⟨o, m, j, i, k⟩ := Frame.of_mem_ray m
  obtain ⟨⟨r₁, r₂⟩, r₃, r₄⟩ := rows o m
  replace r₁ := r₁ i; replace r₂ := r₂ i; replace r₃ := r₃ i; replace r₄ := r₄ i
  replace held := held o m j
  dsimp +instances only [Frame.width] at r₁ r₂ r₃ r₄
  rw [F.deg_add (g + o)] at held
  rw [k]
  generalize F.deg (g + o) x.2 + F.deg (j.1 • reciprocalStep x.1) x.2 = b at r₁ r₂ r₃ r₄ held ⊢
  rw [corner.push held.1, show Submodule.map (c.lim x.2 b b .id) _ = _ from held.space_eq.symm] at r₃ r₄
  have lip {V U r} (l : xs V U ≤ r * E.unit x.2) : xs ((c.level x.2).space b V) ((c.level x.2).space b U) ≤ r * E'.unit x.2 :=
    have z := (div_pos (E'.pos x.2) (E.pos x.2)).le
    (excess_space_le _ held.1 z V U).trans ((mul_le_mul_of_nonneg_left l z).trans_eq (by rw [mul_left_comm, div_mul_cancel₀ _ (E.pos _).ne']))
  have l := near o m
  rw [gap, gap] at l
  refine ⟨(relLength_triangle₂ _ _ _).trans ((add_le_add r₃ (lip r₂)).trans ?_), (relLength_triangle₂ _ _ _).trans ((add_le_add (lip r₁) r₄).trans ?_)⟩ <;>
    rw [← add_mul] <;> refine mul_le_mul_of_nonneg_right ?_ (E'.pos _).le <;>
    linarith only [l, jump_le_defect (g := g) (Z := Z) m, (tame o m).jump, jump_nonneg (g + o) Z, jump_nonneg (g + o) (S o), jump_nonneg (g + o) (π.push (S' o)),
      excess_nonneg₃ (g + o) (.principal Z) (.principal (S o)), excess_nonneg₃ (g + o) (.principal (S o)) (.principal Z),
      excess_nonneg₃ (g + o) (.principal Z') (.principal (π.push (S' o))), excess_nonneg₃ (g + o) (.principal (π.push (S' o))) (.principal Z')]

theorem Frame.Bounds.copy (h : F.Bounds w τ A) (prep : c.IsPrepared) (z : 0 ≤ δ) : |test τ w g Z' - test τ w g Z| ≤ F.ruleNearThresholdCost w * A * (quotientIrregularity w g Z + δ) := by
  refine le_of_mul_eta (10 * F.ruleNearThresholdCost w * A + F.ruleCostThreshold w) fun η p => le_of_tendsto ((h.tendsto g Z').sub (h.tendsto g Z)).abs ?_
  filter_upwards [h.ready p ((E.eventually_isSlim_twist w g).and (E'.eventually_isSlim_twist w g)), eventually_isNear h.plain g Z p, eventually_tracks corner near p] with x ⟨κ, ω, B, hη, t, s₁, s₂⟩ a rows
  have f := quotientIrregularity_nonneg (w := w) (g := g) (Z := Z)
  have scale (r) : E'.unit x.2 / E.unit x.2 * (r * E.unit x.2) = r * E'.unit x.2 := by rw [mul_left_comm, div_mul_cancel₀ _ (E.pos _).ne']
  have le := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (b := quotientIrregularity w g Z + δ + 10 * η) (by linarith) ((F.le_nearCostConst₂ w).trans' (by norm_num))) (E'.pos x.2).le).trans (scale _).ge
  replace s₂ := s₂ x.1
  rw [← scale] at s₂
  have main := (F.rules w x).copy (f := (c.level x.2).twist (F.convex_deg g x.2)) (Z := GradedSubmodules.twist (Z x.2) _) (Z' := GradedSubmodules.twist (Z' x.2) _)
    (δ := F.nearCostConst₂ w * (quotientIrregularity w g Z + δ + 10 * η) * E.unit x.2) (window w x) t (s₁ x.1) s₂ ((prep x.2).twist _)
    (by simpa only [add_zero] using a (F.slight_zero x) (by linarith)) fun a m => ⟨(rows a m).1.trans le, (rows a m).2.trans le⟩
  simp only [poly, map_smul, smul_eq_mul]
  generalize τ x.2 (Rough.hilbert _ _ (GradedSubmodules.twist (Z x.2) _)) = u, τ x.2 (Rough.hilbert _ _ (GradedSubmodules.twist (Z' x.2) _)) = v at main ⊢
  have := (E.pos x.2).ne'; have := (E'.pos x.2).ne'
  refine le_of_eq_of_le (congrArg _ ?_) (abs_le_of_unit (E := E') (n := x.2) (main.trans_eq ?_))
  · field_simp
  · rw [← scale, ruleNearThresholdCost, ← hη]; push_cast; ring

end

end FormsAsCovers.Summit.Products.Lat
