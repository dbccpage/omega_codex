import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.OppositeLineBundles
import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.LatticeSolutions
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.ProductFrames

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent Heights Filter Topology Solve
variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω}

theorem exists_solvable {E A : Coeff S} (e : E.Hom A) {z : ℝ} {ν} (k : Knife E (fun _ => z, ν)) : 0 ≤ z ∧ ∃ X, A.surf.V.family.Line X ∧
    A.surf.Approaches X (fun _ => z, -e.prim ν) ∧ ∀ τ ∈ Set.Ioc 0 (1 / 2), ∀ᶠ n in hyperfilter ℕ, ∀ᶠ p in A.surf.V.pads (2 * z + τ),
      Solvable A.surf.V.const k.sites (Fun.const _ (e.emb k.Γ)) (fnOver S A.f k.A) p.1 (X n) k.σ k.η ((1 + 2 * k.σ + 2 * k.η) * τ) := by
  obtain ⟨X, l, x⟩ := k.opposite
  have c := e.ground.change
  replace l := line_map c l
  replace x : A.surf.Approaches _ (fun _ => z, e.prim (-ν)) := approaches_map c x
  rw [map_neg] at x
  have y : A.surf.Approaches _ (fun _ => z, e.prim ν) := approaches_map c k.approaches
  have z0 : 0 ≤ z := (deg_eq x ▸ l.even).nonneg 0
  refine ⟨z0, _, l, x, fun τ ⟨t0, t1⟩ => ?_⟩
  filter_upwards [embeds_mul (line_map c k.line) l y x (lt_add_of_pos_right _ t0) t0, k.solves] with n h ⟨lo, hi⟩
  have o := (x.fixed n).over.exists.choose_spec.top
  have o' := (y.fixed n).over.exists.choose_spec
  have s : Solvable A.surf.V.const k.sites (Fun.const _ (e.emb k.Γ)) (fnOver S A.f k.A) (Fun.sys e.emb.toPoint (sys (Fun.const _ (k.N n)) (k.B n))) 1 k.σ k.η 0 := by
    have eq : Fun.sys e.emb.toPoint (sys (Fun.const _ (k.N n)) (k.B n)) = sys (Fun.map e.emb (Fun.const _ (k.N n))) (Fun.map e.emb (k.B n)) :=
      (Sys.map_sys _ trivial trivial).trans (congrArg₂ sys (Fun.point_toPoint ..) (Fun.point_toPoint ..))
    have a : fnOver S A.f k.A = Fun.map e.emb (Descent.fn S E.f k.A) := (Fun.map_map e.comm _).symm
    obtain ⟨-, b, p⟩ := Sys.over_sys.1 ((congrArg (Sys.Over · A.surf.V.const A.surf.V.field) eq).mp o')
    rw [eq, a, show Fun.const _ (e.emb k.Γ) = Fun.map e.emb (Fun.const _ k.Γ) by simp]
    exact solvable_one (J := Fun.map e.emb (Fun.const _ (k.J n))) A.surf.rich (by simp) (le_baseConstants_of_swaps A.surf.V.swaps b) ((Fun.map e.emb).on ((Fun.const _).on (k.off n).1))
      ((Fun.map e.emb).on (k.off n).2) (by simpa using k.le n) (mul_pos k.pos.1 p) (by simpa only [Emb.excess_hom_eq] using lo)
      (by simpa only [← Hom.map_sup, Emb.excess_hom_eq] using hi)
  filter_upwards [h, (A.surf.V.tendsto_rank_pads (by positivity)).eventually_le_const (half_pos (o'.top.mul o).pos)] with p h thin
  simpa only [one_mul] using (s.mul k.countable o).embeds A.surf.rich k.countable ((Fun.const _).on (e.emb.on k.on_Γ)) ((fnEmb S A.f).on k.on_A)
    (o'.top.mul o) (.mul .one o) h ((le_div_iff₀' two_pos).1 thin) t0.le t1 k.pos.1.le k.pos.2.le

variable {E : Lin} [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Component.Surface ℋ.K ℋ.Q.toSample.P}

theorem hasSolutions (F : ℋ.Fits 𝓢) : HasSolutions ℋ.Q.toSample 𝓢 fun a b => after F.frames (seeded ℋ a b) := fun s a b z E e ν k s0 za zb => by
  classical
  obtain ⟨z0, X, l, x, h⟩ := exists_solvable e k
  refine ⟨X, l, x, fun T B Λ ε t c i _ v Λ0 e0 fixed => ?_⟩
  have ⟨σ0, η0⟩ := k.pos
  have b0 : 0 < b := by linarith
  have a0 : 0 < a / s := by linarith
  refine ExactFrameFilter.of_small ?_
  filter_upwards [ExactFrameFilter.small id (1 / 2), ExactFrameFilter.small (2 * ·) (b - 2 * z), ExactFrameFilter.small (2 * ·) (a / s - 2 * z), ExactFrameFilter.small ((1 + 2 * k.σ + 2 * k.η) * ·) ε,
    ExactFrameFilter.small (fun τ => k.σ * τ + (1 + 2 * k.σ + 2 * k.η) * τ * (2 * Λ)) ε,
    ExactFrameFilter.small (fun τ => k.σ * ((b - z) * (a / s - z) - (b - z - 2 * τ) * (a / s - z - 2 * τ) + 2 * τ) + (1 + 2 * k.σ + 2 * k.η) * τ * (b * (a / s))) ε]
    with τ t1 tb ta e₁ e₂ e₃ t0
  filter_upwards [h τ ⟨t0, t1.le⟩, le_hull (d := ![b - 2 * z - 2 * τ, a / s - 2 * z - 2 * τ]) l x (by simp [ta.le, tb.le]) (mul_pos b0 a0).le t0 t0] with n h lo
  have o := (x.fixed n).over.exists.choose_spec
  replace fixed (Z m) := (fixed Z m).over.exists.choose_spec
  have split := Scale.frequently_split F (z := 2 * z + τ) (a := a) (b := b) (insert (X n, b * (a / s)) (t.image (X n * ·, 2 * Λ))) s0 (by positivity) (by linarith)
    (by linarith) t0 c h (Finset.forall_mem_insert .. |>.2 ⟨⟨o, by positivity⟩, Finset.forall_mem_image.2 fun Z m => ⟨o.mul (fixed Z m), by positivity⟩⟩)
  refine (split.and_eventually (after_le_pairs _ (seeded_le_frames_filter F ((div_pos_iff_of_pos_right s0).1 a0) b0) (F.frames.valid_pairs a b))).mono ?_
  rintro y ⟨⟨d, W₁, W₂, W₃, κ, ⟨-, o₂, o₃⟩, h, l₁, l₃, near⟩, y₁, y₂, -⟩
  rw [Finset.forall_mem_insert, Finset.forall_mem_image, Surf.const_eq] at near
  replace h := Solvable.mul h k.countable o₂.top
  rw [Surf.const_eq] at h
  obtain ⟨J, le, share, hull⟩ := h.exists_le F.fits k.countable (e.emb.on k.on_Γ) k.on_A v y₁.toValid (d.mono_left i) l₁
  have := y₁.κ_pos; have := y₁.rank_pos; have := y₂.κ_pos; have := y₂.rank_pos; have := y₁.hasLim
  refine ⟨d, J, le, by grw [share, e₁], ?_, fun Z m M both => ?_⟩
  · have h := neg_le_of_abs_le (hull .one .one (show 0 ≤ b * (a / s) * (s * y.1.κ) by positivity)).2
    have u := (le_div_iff₀ (by positivity)).1 (sub_le_comm.1 (abs_sub_le_iff.1 near.1.1).2)
    rw [min_eq_left (by simp; nlinarith [sq_nonneg ‖ν‖]),
      show (![b - 2 * z - 2 * τ, a / s - 2 * z - 2 * τ] · + τ) = ![b - (2 * z + τ), a / s - (2 * z + τ)] by ext i; fin_cases i <;> simp <;> ring] at lo
    simp only [mul_one, Sys.rank_one, div_one, mul_comm (X n)] at h
    dsimp only at u lo
    grw [← u, ← lo, Samp.hull_sampled (A := y.1.kernel)] at h
    grw [show a * b * y.1.κ = b * (a / s) * (s * y.1.κ) by field_simp, ← e₃]
    simp only [Matrix.cons_val, norm_neg, LinearIsometry.norm_map] at h
    linarith
  have r : W₃.rank = y.2.rank := by
    rw [← ((isLattice_add F.fits l₃).of_le ae_le.1).mean_rank (F.fits.generic.twist _), y₂.mean_rank]
  have p := (fixed Z m).pos
  replace hull {Λ} := hull (Λ := Λ) (((fixed Z m).mul o₃).mono (nearCoeff S ((ℋ.emb 0).comp j) s).surf.const_eq.le le_top) ((isLattice_add F.fits both).mul (isLattice_add F.fits l₃))
  have h := le_of_abs_le (hull (show 0 ≤ 2 * Λ * (s * y.2.κ) by positivity)).2
  have u := (div_le_iff₀ (by positivity)).1 (sub_le_iff_le_add.1 (le_of_abs_le (near.2 m).2))
  rw [sub_le_iff_le_add, Sys.rank_mul, r, div_le_iff₀ (by positivity), show X n * W₂ * (Z * W₃) = W₃ * (W₂ * (X n * Z)) by ac_rfl] at h
  dsimp only at u
  grw [(hull (by positivity)).1, ← mul_assoc 2, h, u, ← e₂,
    ExactFrameFilter.hull_mono_degree (V := Scale.var S (legEmb S ((ℋ.emb 0).comp j) s)) (Z := X n * Z) (Λ := 2 * Λ) (y := ![b - (2 * z + τ), a / s - (2 * z + τ)]) (y' := ![b - 2 * z, a / s - 2 * z])
    (o.mul (fixed Z m)) (by simp; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) (by positivity)]
  exact le_of_eq (by ring)

end RankTwoForms.Same.Twist
