import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Mean
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology MeasureTheory Rules Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ μ : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] [Finite κ] [Finite μ] {ψ : Z → ℝ} {k : Type} [Field k] [Module k L.M] [Scalars k L]
  [c.C.toClass.HasScalars k] {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {x v : U} {ε : ℝ}

theorem Piece.h0_le_of_embeds {P : Piece c U} {Y' Y : L.Sub ι} {X : L.Sub κ} {E' E : L.Sub μ} (y' : P.Fin Y') (y : P.Fin Y) (l : Y' ≤ Y) (h : P.Fin X) (e' : P.Fin E')
    (e : P.Fin E) (f : Matrix ι μ k) (g : Matrix κ μ k) {T : ℝ} (pos : 0 ≤ T) (p : U) :
    P.h0 p Y' Y 0 - P.ht p Y' ≤ P.ht p X + P.ht p E - P.ht p E' - P.ht p Y + (P.price p Y T + P.price p E' T + P.price p (P.bot : L.Sub κ) 0) +
      T * (dist Y (E.scalarMap₂ f ⊔ Y') + dist E' (E ⊓ Y'.scalarComap f) + dist E' (E ⊓ X.scalarComap g)) := by
  have ⟨_, _, _, _, _⟩ := And.intro y'.moving_of_has (And.intro y.moving_of_has (And.intro h.moving_of_has (And.intro e'.moving_of_has e.moving_of_has)))
  have r := (P.has_bot (ι := κ)).rk_ev p
  rw [← (P.ev p).dist_eq y.moving_of_has (by in_class), ← (P.ev p).dist_eq e'.moving_of_has (by in_class), ← (P.ev p).dist_eq e'.moving_of_has (Y := E ⊓ X.scalarComap g) (by in_class),
    (P.ev p).map_sup (by in_class) y'.moving_of_has, (P.ev p).map_inf e.moving_of_has (by in_class), (P.ev p).map_inf e.moving_of_has (by in_class), Vars.eval_scalarMap e.moving_of_has, Vars.ev_kcomap y'.moving_of_has,
    Vars.ev_kcomap h.moving_of_has, sub_le_iff_le_add, P.h0_eq]
  refine h0_le (y'.isSubbundlePair_ev_of_le y l p) fun A a low high => ?_
  have ⟨_, _⟩ := And.intro (e.bundle_stage_eval p) (h.bundle_stage_eval p)
  have bot {ι : Type} [Finite ι] {X : L.Sub ι} (h : P.Fin X) := (P.fin_bot.isSubbundlePair_ev_of_le h h.bot_le p).3
  have top {ι : Type} [Finite ι] {X : L.Sub ι} (h : P.Fin X) := (h.isSubbundlePair_ev_of_le P.fin_top h.le_top p).3
  have pow {ι : Type} [Finite ι] (f : Matrix ι μ k) {Q} (q : P.Fin Q) : P.ev p (pow μ Q) ≤ (P.ev p (pow ι Q)).scalarComap f := by
    rw [PHom.map_pow _ q.moving_of_has, PHom.map_pow _ q.moving_of_has]; exact pow_le_scalarComap ..
  have b : Bdl (P.ev p E ⊓ A.scalarComap f) := by in_class
  have k₁ := y.height_le_raw_add_slopeTail_add_dist (x := p) (A := (P.ev p E).scalarMap₂ f ⊔ A) (by in_class) (le_sup_of_le_right ((bot y').trans low))
    (sup_le (scalarMap_le_iff_le_scalarComap.2 ((top e).trans (pow f P.fin_hi))) (high.trans (top y))) T
  have k₂ := e'.height_le_raw_add_slopeTail_add_dist (x := p) (A := P.ev p E ⊓ A.scalarComap f ⊓ (P.ev p X).scalarComap g) (by in_class)
    (le_inf (le_inf (bot e) ((pow f P.fin_lo).trans (scalarComap_mono f ((bot y').trans low)))) ((pow g P.fin_lo).trans (scalarComap_mono g (bot h))))
    (inf_le_of_left_le (inf_le_of_left_le (top e))) T
  have k₃ := P.fin_bot.height_le_raw_add_slopeTail_add_dist (x := p) (A := (P.ev p E ⊓ A.scalarComap f).scalarMap₂ g ⊔ P.ev p X) (by in_class) (le_sup_of_le_right (bot h))
    (sup_le (scalarMap_le_iff_le_scalarComap.2 (inf_le_of_left_le ((top e).trans (pow g P.fin_hi)))) (top h)) 0
  have d₁ : dist (P.ev p Y) ((P.ev p E).scalarMap₂ f ⊔ A) ≤ dist (P.ev p Y) ((P.ev p E).scalarMap₂ f ⊔ P.ev p Y') := by
    simpa only [sup_assoc, sup_of_le_left high, sup_of_le_right low, dist_self, add_zero] using dist_sup_sup (P.ev p Y) A ((P.ev p E).scalarMap₂ f ⊔ P.ev p Y') A
  have d₂ : dist (P.ev p E') (P.ev p E ⊓ A.scalarComap f ⊓ (P.ev p X).scalarComap g) ≤
      dist (P.ev p E') (P.ev p E ⊓ (P.ev p Y').scalarComap f) + dist (P.ev p E') (P.ev p E ⊓ (P.ev p X).scalarComap g) := by
    have := scalarComap_mono f low
    rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess _ (_ ⊓ scalarComap g _), ← add_assoc]
    exact add_le_add ((excess_mono₃ le_rfl (by order)).trans ((excess_inf_le₂ ..).trans (add_le_add (excess_le_dist₂ ..) le_rfl))) (excess_mono₃ (by order) le_rfl)
  have rank {ι : Type} [Finite ι] (f : Matrix ι μ k) (A : L.Sub μ) (B) : rk (A ⊓ scalarComap f B) + rk (A.scalarMap₂ f ⊔ B) = rk A + rk B := by
    have := excess_scalarMap_eq_excess_scalarComap f A B
    rw [exc, GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at this; linarith
  rw [Piece.ht_bot] at k₃
  simp only [y.ht_eq, y'.ht_eq, h.ht_eq, e.ht_eq, e'.ht_eq, raw, Piece.rk] at k₁ k₂ k₃ ⊢
  linear_combination k₁ + k₂ + k₃ + T * d₁ + T * d₂ + ht_kfibre f (e.bundle_stage_eval p) a + ht_kfibre g b (h.bundle_stage_eval p) -
    P.shift p * (rank f (P.ev p E) A + rank g (P.ev p E ⊓ A.scalarComap f) (P.ev p X))

namespace Stages.Limit.Gives
variable {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} (g : Λ.Gives F) {Y Y' : K.Sub ι} {A A' : W.Family ι} (s : c.spectrum.Divisor ψ)
include g s

theorem tendsto_mean {V : Submodule ℝ U} [IsProbeSpace V] (t : Λ.To A Y) (f : W.Fin A) (b : W.BestOn 𝒰 A V) (hx : x ∈ V) (hv : v ∈ V) :
    Tendsto (fun n => ∫ z : Z, (W n).ht (Probe.shift z x + v) (A n) ∂graphs ψ) 𝒰 (𝓝 (∫ z : Z, F.form Y (Probe.shift z x + v) ∂graphs ψ)) := by
  choose q e using f.ht_isForm
  have lim {p} (m : p ∈ V) : Tendsto (q · p) 𝒰 (𝓝 (F.form Y p)) := by
    simpa only [e, F.form_eq (g.fin_of_best t f (b.best m))] using g.tendsto_ht t f (b.best m)
  have m := IsProbeSpace.mul_mem hx (c.spectrum.classOf ψ)
  simp only [← e, integral_form s, Form.bil_eq]
  exact (((lim hx).const_mul _).add (((((lim (add_mem m hv)).sub (lim m)).sub (lim hv)).div_const _).const_mul _)).add ((lim hv).const_mul _)

theorem mean_embeds {X : K.Sub κ} (e : F.Embeds Y' Y X) (t' : Λ.To A' Y') (t : Λ.To A Y) (f' : W.Fin A') (f : W.Fin A) (l : A' ≤ A) (b : W.BestOn 𝒰 A .univ) (x v : U)
    (pos : 0 < ε) : ∀ᶠ n in 𝒰, ∫ z : Z, (W n).h0 (Probe.shift z x + v) (A' n) (A n) 0 - (W n).ht (Probe.shift z x + v) (A' n) ∂graphs ψ ≤
      (∫ z : Z, F.form X (Probe.shift z x + v) ∂graphs ψ) - (∫ z : Z, F.form Y' (Probe.shift z x + v) ∂graphs ψ) + ε := by
  obtain ⟨μ, _, E', E, φ, γ, fin, onto, e₁, e₂, deg⟩ := e.out
  have fin' (p) : F.Fin p E' := e₁ ▸ Class.inf _ (fin p) (Class.kcomap _ (e.fin p).1)
  have best {ι : Type} [Finite ι] {Y : K.Sub ι} (h : ∀ p, F.Fin p Y) : ∃ A, Λ.To A Y ∧ W.Fin A ∧ W.BestOn 𝒰 A .univ :=
    (g.exists_best Y).imp fun _ b => ⟨b.1, b.2.1, b.2.2.mono fun p _ => h p⟩
  obtain ⟨B, tB, fB, bB⟩ := best fin
  obtain ⟨B', tB', fB', bB'⟩ := best fin'
  obtain ⟨C, tC, fC, bC⟩ := best fun p => (e.fin p).2.2
  have := finite_graphs s
  have p : 0 < ε / 4 := by positivity
  have mean {ι : Type} [Finite ι] {Y : K.Sub ι} {A} (t : Λ.To A Y) (f b) := g.tendsto_mean (V := ⊤) (x := x) (v := v) s t f b trivial trivial
  obtain ⟨T, nonneg, ⟨f₁, i₁, m₁, l₁⟩, f₂, i₂, m₂, l₂⟩ := ((eventually_ge_atTop 0).and
    ((b.price_eventually_stageDegreeExcess_shift_le (x := x) (v := v) s f g.neutral.size (fun _ => trivial) (integrable_const 0) p).and
      (bB'.price_eventually_stageDegreeExcess_shift_le (x := x) (v := v) s fB' g.neutral.size (fun _ => trivial) (integrable_const 0) p))).exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt p (Nat.card κ : ℝ)
  obtain ⟨q, def', m₃⟩ := exists_small_form s x v hη
  have ker {ι : Type} [Finite ι] {Y : K.Sub ι} {A} (t : Λ.To A Y) (φ : Matrix ι μ k) : Λ.To (fun n j => B n j ⊓ (A n j).scalarComap φ) (E ⊓ Y.scalarComap φ) :=
    (tB.inf (t.limit_scalarComap_inf_top φ)).of_eq fun n j => by have := (fB.has n j).le_top; order
  have image : Λ.To (fun n j => (B n j).scalarMap₂ φ ⊔ A' n j) Y := onto ▸ ((tB.limit_scalarMap_sup_bot φ).sup t').of_eq fun n j => by have := (f'.has n j).bot_le; order
  have lim := ((((mean tC fC bC).add (mean tB fB bB)).sub (mean tB' fB' bB')).sub (mean t f b)).add
    (((((t.tendsto_dist image).add (tB'.tendsto_dist (ker t' φ))).add (tB'.tendsto_dist (ker tC γ))).const_mul T).const_mul ((graphs ψ).real .univ))
  simp only [e₁, e₂, dist_self, add_zero, mul_zero] at lim
  have i (g : Form U) := integrable_form s g x v
  have deg := integral_mono ((i (F.form E)).sub' (i (F.form E'))) ((i (F.form Y)).sub' (i (F.form Y'))) fun z => by
    simpa only [FlatSheaf.form_eq, fin, fin', e.fin] using deg (Probe.shift z x + v)
  rw [integral_sub (i _) (i _), integral_sub (i _) (i _)] at deg
  filter_upwards [l₁, l₂, g.neutral.defect q def', lim.eventually_le_const (lt_add_of_pos_right _ p)] with n l₁ l₂ l₃ lim
  have j₁ := (fC.integrable_ht s n x v).fun_add (fB.integrable_ht s n x v)
  have j₂ := j₁.sub' (fB'.integrable_ht s n x v)
  have j₃ := j₂.sub' (f.integrable_ht s n x v)
  have j₄ := (i₁.fun_add i₂).fun_add ((i q).const_mul (Nat.card κ : ℝ))
  generalize hd : T * _ = d at lim
  refine (integral_mono ((f'.integrable_h0 s f l n x v).sub' (f'.integrable_ht s n x v)) ((j₃.fun_add j₄).fun_add (integrable_const d)) fun z => ?_).trans ?_
  · dsimp only
    grw [← l₁ z, ← l₂ z, ← l₃, ← price_slopeTail_bot_le_defect, ← hd, add_zero]
    gather_sums
    exact (W n).sum_le fun j => Piece.h0_le_of_embeds (f'.piece n j) (f.piece n j) (l n j) (fC.piece n j) (fB'.piece n j) (fB.piece n j) φ γ nonneg _
  · rw [integral_add (j₃.fun_add j₄) (integrable_const d), integral_add j₃ j₄, integral_sub j₂ (f.integrable_ht s n x v), integral_sub j₁ (fB'.integrable_ht s n x v),
      integral_add (fC.integrable_ht s n x v) (fB.integrable_ht s n x v), integral_add (i₁.fun_add i₂) ((i q).const_mul _), integral_add i₁ i₂, integral_const_mul,
      integral_const, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left m₃.le (Nat.card κ).cast_nonneg]

end Stages.Limit.Gives
end GaussianFoundations.Points.Construction.Flat
