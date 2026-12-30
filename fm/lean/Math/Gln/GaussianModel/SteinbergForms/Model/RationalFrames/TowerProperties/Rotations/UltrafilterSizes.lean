import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.SizeFormulation
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.BoxProduct

namespace SteinbergForms.Rotation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Function
open SteinbergRankThree (JetPiece)

variable {G : DimGroup} {V : Set G} {ε t n : ℝ} {τ : Width} {f g : Profile G} {i : Fin 2}

theorem pos_update (p : τ.Pos) (q : 0 < t) (i) : Width.Pos (update τ i t) := (forall_update_iff τ fun _ x => 0 < x).2 ⟨q, fun j _ => p j⟩

theorem vol_update (p : τ.Pos) (i t) : G.vol (update τ i t) = (t / τ i) ^ G.m * G.vol τ := by
  have := p 0; have := p 1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [DimGroup.vol, div_pow, field]

structure Covers (V : Set G) (ε : ℝ) (f g : Profile G) : Prop where
  le : f ≤ g
  peak : (cube f).peak = 1
  lt : ∀ u ∈ tsupport f, 1 < g u
  two (u) : g u ≤ 2
  supp : tsupport g ⊆ V
  area : (cube g).area ≤ (1 + ε) * (cube f).area

theorem plateau_covers (e : 0 < ε) (n : V ∈ 𝓝 1) : ∀ᶠ f : Profile G in SteinbergRankThree.plateau G 1, ∃ g, Covers V ε f g := by
  obtain ⟨k, lt, two, small⟩ := ((eventually_le_nhds one_lt_two).and ((Continuous.tendsto' (f := fun k : ℝ => k ^ (2 * G.m) * (1 + ε / 2)) (by fun_prop) 1 _
    rfl).eventually_le_const (u := 1 + ε) (by simpa))).exists_gt
  have p := one_pos.trans lt
  filter_upwards [plateau_outside (half_pos e) n, SteinbergRankThree.plateau_bounds, eventually_plateau.1 (plateau_peak Width.pos_one)] with f ⟨g, one, s, a⟩ b peak
  obtain ⟨χ, one', -, le⟩ := exists_bump f.hasCompactSupport isOpen_univ le_top
  have app u : (k • (g ⊓ χ)) u = k * min (g u) (χ u) := by simp [p.le]
  have big u (m : u ∈ tsupport f) : 1 < (k • (g ⊓ χ)) u := by rwa [app, one' u m, ← mul_one u, one.self_of_nhds u m, min_self, mul_one]
  refine ⟨_, Divisor.le_def.2 fun u => ?_, by simpa using peak, big, fun u => by grw [app, min_le_right, le, mul_one, two],
    (closure_mono fun u (n : _ ≠ _) (z : g u = 0) => n (by simp [app, z, χ.nonneg])).trans s, ?_⟩
  · obtain z | z := eq_or_ne (f u) 0
    exacts [z.trans_le (Divisor.nonneg ..), (b.2 u).trans (big u (subset_tsupport _ z)).le]
  · have := (cube f).area_nonneg
    grw [← smul_cube p, real_smul, area_scale fun _ => p, G.vol_const, area_mono (cube_mono inf_le_left), a, ← mul_assoc, small]

theorem Covers.box (h : Covers V ε f g) (p : τ.Pos) {w : Width} : (τ • cube g).HasBox (w • cube f) τ := fun u m =>
  (mem_scale_cube p).2 ⟨p, fun i => lt_mul_right (p i) (h.lt u (supp_cube_subset _ (supp_scale_subset _ _ m)))⟩

theorem Covers.peak_eq (h : Covers V ε f g) (p : τ.Pos) : (τ • cube f).peak = τ := by rw [peak_scale p, h.peak, mul_one]

theorem Covers.ne_zero (h : Covers V ε f g) (p : τ.Pos) : τ • cube f ≠ 0 ∧ τ • cube g ≠ 0 :=
  have z := peak_pos.1 ((h.peak_eq p).symm ▸ p); ⟨z, ne_bot_of_le_ne_bot z (scale_mono _ (cube_mono h.le))⟩

theorem Covers.within (h : Covers V ε f g) (p : τ.Pos) {W w} (s : V ⊆ W) (l : ∀ i, 2 * τ i ≤ w i) : (τ • cube g).Within W w :=
  ⟨fun _ m => s (h.supp (supp_cube_subset _ (supp_scale_subset _ _ m))), peak_le (fun i => (mul_pos two_pos (p i)).le.trans (l i))
    fun u _ m i => by nlinarith [((mem_scale_cube p).1 m).2 i, h.two u, p i, l i]⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var) {𝒱 : Ultrafilter (Profile G)}
  {q : JetPiece Ω} {E E' α β β₁ φ : Cell G} {A U Z : Ω.Sub Unit}

theorem dist_acts_le (e : S.IsCell E') (l : E ≤ E') (z : E ≠ 0) (a : v.field A) (Y) : dist (v.acts E Y A) (v.acts E' Y A) ≤ E'.area / E.area - 1 := by
  have p := area_pos.2 z; have m := sub_nonneg.2 (area_mono l)
  have x := v.area_mul_acts_mono e a l Y; have y := v.area_mul_acts_le e a l (Class.top _) (le_top (a := Y))
  grw [excess_le_rk₂, rk_le_one] at y
  rw [div_sub_one p.ne', Real.dist_eq, abs_sub_le_iff, le_div_iff₀ p, le_div_iff₀ p]
  constructor <;> nlinarith [v.acts_nonneg E' Y A, (v.acts_le_rk e a Y).trans (rk_le_one Y)]

variable (𝒱) in
noncomputable def sizeAt (τ : Width) (q : JetPiece Ω) : ℝ := limUnder 𝒱 fun f => v.sizeOn (τ • cube f) q

variable {v} (le : ↑𝒱 ≤ SteinbergRankThree.plateau G 1) (p : τ.Pos)
include le p

theorem tendsto_sizeAt (k : v.field q.ker) : Tendsto (fun f => v.sizeOn (τ • cube f) q) 𝒱 (𝓝 (sizeAt v 𝒱 τ q)) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (𝒱.map fun f => v.sizeOn (τ • cube f) q) <| le <|
    (eventually_plateau.1 (S.plateau_isCell p)).mono fun _ e =>
      ⟨v.sizeOn_nonneg e k, (sub_le_self _ (v.acts_nonneg ..)).trans ((v.acts_le_rk e k _).trans (rk_le_one _))⟩).imp fun _ => And.right

theorem sizeAt_nonneg (k : v.field q.ker) : 0 ≤ sizeAt v 𝒱 τ q :=
  ge_of_tendsto (tendsto_sizeAt le p k) (le ((eventually_plateau.1 (S.plateau_isCell p)).mono fun _ e => v.sizeOn_nonneg e k))

theorem Turning.sizes {T Q R} (h : Turning v T Q ((2 : ℝ) • τ) i t α β β₁ φ n ε) (k : Placed U Z v T R) (u : v.field U) (z : v.field Z) (pt : 0 < t) (lt : t ≤ τ i)
    (w : ∀ a, S.bound • (2 : ℝ) • τ ≤ (T a).width) (lα : α.Within S.nhd ((2 : ℝ) • τ)) (lβ : β₁.Within S.nhd ((2 : ℝ) • τ)) (sub : β ≤ β₁) (pn : 0 < n) :
    letI q : JetPiece Ω := ⟨(T 3).space, Z, (T 3).K v.pt α⟩
    ∃ u ∈ Q, (T 1).unit * β.area * ((T 2).unit * β.area) * (rk (T 3).space - sizeAt v 𝒱 τ q) +
      exc U ((T 1).K v.pt β ⊔ (T 2).K v.pt φ) * (sizeAt v 𝒱 τ q - (t / τ i) ^ G.m * sizeAt v 𝒱 (update τ i t) q) / n ≤ (1 + ε) *
        ((T 1).unit * β₁.area * ((T 2).unit * β₁.area) * (rk (T 3).space - sizeAt v 𝒱 τ q) + sizeAt v 𝒱 τ (v.equation (T 1) (T 2) β₁ U u u * q)) := by
  obtain ⟨V, nhd, h⟩ := h
  obtain ⟨W, nhd, good⟩ := eventually_iff_exists_mem.1 (Eventually.and (inter_mem nhd S.nhd_mem) ((eventually_all_finset Q).2 fun u _ =>
    (Continuous.tendsto' (f := fun g => u * g * u⁻¹) (by fun_prop) 1 1 (by simp)).eventually_mem S.nhd_mem))
  have small : W ⊆ S.nhd := (good · · |>.1.2)
  let l := (𝓝[>] (0 : ℝ)).curry (𝒱 : Filter (Profile G))
  have : l.NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  obtain ⟨g, c⟩ := Eventually.choice (l := l) (r := fun x : ℝ × Profile G => Covers W x.1 x.2)
    (eventually_curry_iff.2 (eventually_nhdsWithin_of_forall fun _ e => (plateau_covers e nhd).filter_mono le))
  have p' := pos_update p pt i
  have pos {ε f g} (c : Covers W ε f g) : 0 < (cube f).area := area_pos.2 (by simpa using (c.ne_zero Width.pos_one).1)
  have ratio : Tendsto (fun x => (cube (g x)).area / (cube x.2).area) l (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_fst.mono_left (curry_le_prod (l := 𝓝[>] (0 : ℝ)) (m := (𝒱 : Filter (Profile G))))).mono_right nhdsWithin_le_nhds).const_add 1)
    (c.mono fun _ c => (one_le_div (pos c)).2 (area_mono (cube_mono c.le))) (c.mono fun _ c => (div_le_iff₀ (pos c)).2 c.area)
  have inner {τ q} (p k) := (tendsto_sizeAt (v := v) (τ := τ) (q := q) le p k).comp (tendsto_snd.mono_left (curry_le_prod (l := 𝓝[>] (0 : ℝ))))
  have outer {τ : Width} {q} (p : τ.Pos) (k : v.field q.ker) : Tendsto (fun x => v.sizeOn (τ • cube (g x)) q) l (𝓝 (sizeAt v 𝒱 τ q)) := by
    refine (inner p k).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (c.mono fun x c => ?_)
      (by simpa only [sub_self, add_zero] using (ratio.sub_const 1).add (ratio.sub_const 1)))
    have d := dist_acts_le v ⟨(c.within p small fun _ => le_rfl).1, (c.ne_zero p).2⟩ (scale_mono _ (cube_mono c.le)) (c.ne_zero p).1 k
    simp only [area_scale p, mul_div_mul_left _ _ (G.vol_pos p).ne'] at d
    exact dist_sub_sub_le_of_le (d _) (d _)
  let q : JetPiece Ω := ⟨(T 3).space, Z, (T 3).K v.pt α⟩
  have f : v.field q.ker := v.field_K (k.mem 3) α
  have one {a} {b : ℝ} (h : Tendsto a l (𝓝 b)) := one_mul b ▸ ratio.mul h
  refine exists_le_of_tendsto ((((inner p f).const_sub _).const_mul _).add ((((inner p f).sub ((one (outer p' f)).const_mul _)).const_mul _).div_const n))
    (fun u => (one ((((outer p f).const_sub _).const_mul _).add (outer (q := v.equation (T 1) (T 2) β₁ U u u * q) p
      (Class.sup _ (by simpa [Frame.K_smul] using v.field_K (k.mem 2) _) f)))).const_mul _) (c.frequently.mono fun ⟨δ, f⟩ c => ?_)
  have fits {ψ : Cell G} (l : ψ.Within S.nhd ((2 : ℝ) • τ)) a : S.Fits (T a) ψ :=
    ⟨v.subset (k.mem a), l.1, (smul_le_smul_of_nonneg_left l.2 S.bound_pos.le).trans (w a)⟩
  have e₁ := fits (c.within p small fun _ => le_rfl) 0; have e := e₁.mono (scale_mono _ (cube_mono c.le))
  have ⟨_, _, ⟨_, _, _, _⟩, ⟨_, o, o'⟩, _, lZ⟩ := k
  refine (h (E' := update τ i t • cube (g (δ, f))) (c.ne_zero p).1 (by rw [c.peak_eq p]; exact c.box p) (c.within p (good · · |>.1.1) fun _ => le_rfl)
    (by rw [c.peak_eq p]; exact c.box p') u z (by sites) (On.mono (On.inter o o') (by sites)) lZ).imp fun u ⟨m, h⟩ => ⟨m, ?_⟩
  rw [k.first (fits lα) e fun a => (fits lβ a).mono sub, k.third (fits lα) e₁ (c.ne_zero p).2 (fits lβ) fun x y => by
    rw [Scaling.inner_app, supp_translate_eq, supp_about_eq] at y
    simpa [mul_assoc] using (good _ ((c.within p le_rfl fun _ => le_rfl).1 y)).2 u m] at h
  grw [← k.second (fits lα) e (fits (c.within p' small fun j => mul_le_mul_of_nonneg_left (update_le_self_iff.2 lt j) zero_le_two) 0)] at h
  simp only [area_scale p, area_scale p', vol_update p] at h
  have a := pos c; have b := G.vol_pos p; have c := (T 0).unit_pos
  dsimp only [comp_apply, q] at a ⊢
  linear_combination (norm := (apply le_of_eq; field)) h / ((T 0).unit * G.vol τ * (cube f).area)

end SteinbergForms.Rotation
