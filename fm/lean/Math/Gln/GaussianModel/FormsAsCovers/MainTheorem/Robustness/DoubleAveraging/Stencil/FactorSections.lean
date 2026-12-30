import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.IdealSpanningSample
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.Folner

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (consts moveHom)
open Grand.Variety (ev od late emb)
open UltraPower (diag)
open scoped Grand.Volume

set_option maxHeartbeats 800000

theorem IsKnot.fixed {K F R ι κ : Type} [OpField K] [OpField F] [Variety.Consts K F] [Sections R] [Fintype ι] [Fintype κ] {δ s} {α β : ι → F} {z : κ → K} {a b : κ → ι → K}
    (h : IsKnot (emb K F).toRingHom δ (ev s) (od <| α ·) (od <| β ·) fun k i => ev (z k) * od (a k i) - od (b k i)) (φ : F →ₒ R) (const : ∀ c, φ (emb K F c) ∈ consts R) :
    ∃ E : κ → ι → _, IsKnot (consts R).subtype δ (ev (φ s)) (od <| φ <| α ·) (od <| φ <| β ·) E ∧ ∀ k i, Decided even (E k i) 0 := by
  let ψ := (φ.comp (emb K F)).toRingHom.codRestrict (consts R) const
  have e (J c) : ψ (moveHom J c) = moveConsts J (ψ c) := Subtype.ext (QuaternionForms.map_move J (φ.comp (emb K F)) (map_smul _) c)
  have off (c) : Decided even (ψ (od c)) 0 := e odd c ▸ .off (off_of (by simp) _)
  refine ⟨fun k i => ψ (ev (z k) * od (a k i) - od (b k i)), ?_, fun k i => ?_⟩
  · simp only [← Variety.map_ev, ← Variety.map_oddEmbedding]; exact h.map φ.toRingHom ψ fun _ => rfl
  dsimp only; rw [sub_eq_add_neg, ← map_neg, map_add, map_mul, ev, e even]
  exact (((Decided.letter _).both (off _)).2.both (off _)).1.mono (by simp)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n} (ratios : (Q.square mem).HasRatios)
include ratios

local notation "𝔽" => Op (Sht (matrices L) n)

omit ratios in
theorem exists_section {s : M.X.Lim} {T : ℚ} {ε : ℝ} (m : (Q.square mem).snd s ∈ (Q.square mem).graded.sec (0, T)) (p : 0 < ε) : ∃ q ∈ (sections M.X.Lim).sec T, ‖s - q‖ ≤ ε := by
  obtain ⟨ν, lo, hi⟩ := exists_between (max_lt one_pos (sub_lt_self 1 p))
  obtain ⟨Φ, h⟩ := exists_direct (Q := Q) (mem := mem) (𝔞 := {((0, T), (Q.square mem).snd s)}) true (le_sup_left.trans_lt lo) zero_le_one (by simpa)
    (singleton_subset_iff.2 m) (countable_singleton _)
  replace h := h.mono (Graded.closure_mono subset_union_left)
  have k := Graded.mem_sub (Graded.subset_closure (mem_singleton (((0, T) : ℚ × ℚ), (Q.square mem).snd s))) (1, T)
  have sec := h.mem_sec k
  rw [show Φ _ _ ((Q.square mem).snd s) = _ from h.other (s := s) k (sub_zero _)] at sec
  simp only [Prod.mk_sub_mk, sub_zero, sub_self, second, Bool.cond_true] at sec
  obtain ⟨J, back⟩ : ∃ J, moveHom J (ev s) = s := have ⟨g, e⟩ := QuaternionForms.exists_move_eq even s
    ⟨g⁻¹.toEmbedding, (QuaternionForms.move_eq (g := g⁻¹) _ (Nominal.lies _) fun _ _ => rfl).trans (inv_smul_eq_iff.2 e)⟩
  refine ⟨moveHom J _, Image.move_mem J sec, ?_⟩
  rw [map_mul, back, ← mul_one_sub, ← map_one (moveHom (A := M.X.Lim) J), ← map_sub]
  refine (rank_mul_le_right ..).trans ?_
  rw [Variety.norm_hom, rank_one_sub (h.isRep.one_mul (Graded.one_mem' _ _)), h.rank le_rfl]
  simpa [add_comm] using (le_sup_right.trans lo.le)

theorem frac_bare (a : 𝔽) : IsFrac (R := M.X.Lim) ⊤ 0 (diag late (emb 𝔽 M.X.F a)) := fun ε p => by
  have pη : 0 < ε / 4 := by positivity
  obtain ⟨t, pt, σ, m, q, k, u, near⟩ := ratios a _ pη
  obtain ⟨T, l⟩ := exists_rat_gt t
  have raise {s : M.X.Lim} (m : s ∈ (Q.square mem).sec₁ t) : ∃ q ∈ (sections M.X.Lim).sec T, ‖s * HodgeSquare.theta M γ (T - t) - q‖ ≤ ε / 4 := by
    have := (Q.square mem).mul_mem m.2 (Q.mem_sec₁ mem (Layer.theta_mem (M := M) mem (sub_nonneg.2 l.le))).2
    rw [Prod.mk_add_mk, add_zero, add_sub_cancel, ← Rat.cast_zero] at this
    exact exists_section (Q := Q) (mem := mem) (mem_of_eq_of_mem (map_mul (Q.square mem).snd _ _) this) pη
  change M.X.Lim at σ q
  replace near : ‖ev (diag late (emb 𝔽 M.X.F a)) * od σ - q‖ ≤ ε / 4 := by rw [← Q.fixed_eq]; exact near
  obtain ⟨⟨_, m, x⟩, q', k, y⟩ := And.intro (raise m) (raise k)
  have θ := Layer.scalar_theta (M := M) (γ := γ) (T - t)
  obtain ⟨σ', m, u, x⟩ := Slow.exists_unit_near (mod_cast pt.trans_lt l) m (IsUnit.mul u θ.isUnit) x
  refine ⟨T, mod_cast pt.trans l.le, σ', m, u, q', (zero_add T).symm ▸ k, trivial, le_trans (le_of_eq (congrArg _ ?_))
    ((norm_sub_le_of_le (norm_add_le_of_le ((rank_mul_le_left _ (HodgeSquare.theta M γ (T - t))).trans near) y)
      ((rank_mul_le_right (ev (diag late (emb 𝔽 M.X.F a))) _).trans ((Variety.norm_hom od _).trans_le x))).trans (by linarith only))⟩
  simp only [map_sub, map_mul, θ.odd_eq_self, mul_sub, sub_mul, mul_assoc]; abel

theorem nice_bare (a : 𝔽) : IsNice 0 (ev (diag late (emb 𝔽 M.X.F a)) : M.X.Lim) := by
  refine nice_of_knots (by simpa only [Variety.map_ev] using frac_bare ratios (ev a)) fun δ p => ?_
  obtain ⟨ι, κ, _, _, α, β, _, _, _, knot⟩ := exists_shtuka_knot 𝓖 a p
  obtain ⟨E, knot, letters⟩ := knot.fixed (R := M.X.Lim) ((diag late).comp (emb 𝔽 M.X.F)) fun c => by
    obtain ⟨b, e⟩ := (Volume.const_iff (ground 𝓖).k).1 ((ground 𝓖).const ((Volume.const_iff _).2 ⟨c, rfl⟩))
    exact ⟨diag late b, (Variety.emb_mk _).trans (congrArg (diag late) ((M.adjoins.1 b).symm.trans (congrArg _ e)))⟩
  exact ⟨ι, κ, _, _, _, _, E, knot, letters, fun _ => ⟨frac_bare ratios _, frac_bare ratios _⟩⟩

theorem nice_mono {v : V} {D : ℚ} (pD : 0 ≤ D) (level : Slow.level V v = D • 1) : IsNice D (Diagonal.mono M v) := by
  have scalar (v) := Diagonal.isScalar_mono (M := M) v
  refine (scalar v).odd_eq_self ▸ isNice_oddEmbedding fun ε p => ?_
  obtain ⟨f, unit, tame⟩ := Slow.exists_tame M (ψ := fun _ : Unit => D • γ 0 - v) fun _ => by rw [map_sub, level, Slow.level_theta (mem 0), sub_self]
  obtain ⟨i, σ, m, u, tame⟩ := (tame 1 one_pos _ (half_pos p)).exists
  obtain ⟨τ, k, near⟩ := tame ()
  obtain ⟨g, inv⟩ := ((unit ()).1 i).exists_right_inv
  obtain ⟨T, pT, σ', m', u', q, k', -, near'⟩ := frac_bare ratios g _ (half_pos p)
  replace near := Slow.ratio_mul near near'
  rw [mul_assoc (Diagonal.mono M _), ← map_mul (diag late), ← map_mul (emb 𝔽 _), inv, map_one, map_one, mul_one, add_halves] at near
  refine ⟨1 + T, by positivity, _, Graded.mul_mem _ m m', u.mul u', _, (sections _).mul_mem (Layer.mono_sec (M := M) pD (mem 0)) (Graded.mul_mem _ k (zero_add T ▸ k')), trivial,
    le_trans (le_of_eq (congrArg _ ?_)) ((rank_mul_le_right (Diagonal.mono M (D • γ 0)) _).trans near)⟩
  rw [(scalar _).ev_eq, (scalar _).ev_eq, mul_sub, ← mul_assoc _ (Diagonal.mono M _), ← AddChar.map_add_eq_mul, neg_sub, add_sub_cancel]

theorem hasNicePads : HasNicePads M.X := fun D p => (Slow.pad_level (M := M) p).mono fun i h g z m => by
  have mul {z : M.X.F} (a) (h : IsNice D (ev (diag late (ev z)) : M.X.Lim) ∧ IsNice D (od (diag late z) : M.X.Lim)) :
      IsNice D (ev (diag late (ev (z * emb 𝔽 _ a))) : M.X.Lim) ∧ IsNice D (od (diag late (z * emb 𝔽 _ a)) : M.X.Lim) := by
    simpa only [map_mul, add_zero, Variety.map_ev] using And.intro (nice_mul h.1 (nice_bare ratios (ev a))) (nice_mul h.2 (isNice_oddEmbedding (frac_bare ratios a)))
  induction m using Submodule.span_induction with
  | mem _ k =>
    obtain ⟨z, k, rfl⟩ := k
    obtain ⟨v, b, level, rfl⟩ := h z k
    dsimp only; rw [smul_mul', (M.scalar v).fixed, ← map_smul]
    refine mul _ ?_
    rw [← Variety.map_ev, ← Variety.map_oddEmbedding, (M.scalar v).ev_eq, (M.scalar v).ev_eq, (M.scalar v).odd_eq_self, and_self]; exact nice_mono ratios p.le level
  | zero => simpa only [map_zero, and_self] using nice_zero
  | add _ _ _ _ a b => simpa only [map_add] using And.intro (nice_add a.1 b.1).1 (nice_add a.2 b.2).1
  | smul c _ _ a => rw [Variety.smul_eq, ← M.adjoins.1]; exact mul _ a

end FormsAsCovers.Summit.Robustness.Second.Stencils
