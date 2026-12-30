import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Functor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ForgettingPart
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {M : Master W} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N]
  {s t : M.Part} {𝒰 : Ultrafilter I} {A B a : ℝ}

theorem HasDegree.rescale (ds : M.HasDegree s B) (dt : M.HasDegree t A) (ps : 0 < B) (pt : 0 < A) {f : ∀ i : M.Index I, (W i.1).J → ℝ} (p : ∀ i j, 0 ≤ f i j)
    (h : Tendsto (fun i => (M.stages N t i).sum (f i)) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 a)) :
    Tendsto (fun i => (M.stages N s i).sum (f i)) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 (A / B * a)) := by
  suffices o : (fun i => (M.stages N s i).sum (f i) - A / B * (M.stages N t i).sum (f i)) =o[(M.ultra 𝒰 : Filter (M.Index I))] fun i => (M.stages N t i).sum (f i) by
    simpa only [sub_add_cancel, zero_add] using (o.tendsto_zero_of_tendsto h).add (h.const_mul (A / B))
  refine .of_bound fun θ q => ?_
  obtain ⟨δ, q, e⟩ := Metric.continuousAt_iff.1 ((continuousAt_fst (p := (A, B))).div continuousAt_snd ps.ne') θ q
  refine M.eventually (.of_forall fun n => .of_forall fun m => ?_)
  filter_upwards [ds.eventually_near q, dt.eventually_near q, dt.eventually_near pt] with γ k l o
  rw [Real.norm_of_nonneg ((M.stages N t (n, m, γ)).sum_nonneg (p _))]
  simp only [Stage.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun j _ => ?_
  have z : (t (n, m, γ) j).card * (M.grid γ).ε ≠ 0 := fun z => by simpa [z, abs_of_pos pt] using o n m j
  have w := mul_nonneg ((M.stages N t (n, m, γ)).nonneg j) (p (n, m, γ) j)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (@e (_, _) (max_lt (l n m j) (k n m j))).le w)
  rw [Real.dist_eq]; conv_rhs => rw [← abs_of_nonneg w, ← abs_mul]
  refine congrArg abs ?_
  dsimp only [Pi.div_apply]
  generalize (t (n, m, γ) j).card * (M.grid γ).ε = u at z
  field_simp

theorem HasDegree.rescale_ht (ds : M.HasDegree s B) (dt : M.HasDegree t A) (ps : 0 < B) (pt : 0 < A) (n : (M.stages N t).Neutral (M.ultra 𝒰))
    {X : (M.stages N t).Family ι} (f : (M.stages N t).Fin X) {p} (h : Tendsto (fun i => (M.stages N t i).ht p (X i)) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 a)) :
    Tendsto (fun i => (M.stages N s i).sum fun j => (M.piece N t i j).ht p (X i j)) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 (A / B * a)) := by
  have z := (n.tendsto_defect p).const_mul (Nat.card ι : ℝ)
  have h := h.add z
  simp only [Stage.defect, Stage.ht, ← Stage.sum_const_mul, ← Stage.sum_add] at z h
  have h := ds.rescale dt ps pt (fun i j => neg_le_iff_add_nonneg.1 ((f.piece i j).le_ht p)) h
  simpa only [← Stage.sum_sub, add_sub_cancel_right, add_zero, mul_zero, sub_zero] using
    h.sub (ds.rescale dt ps pt (fun i j => mul_nonneg (Nat.cast_nonneg _) (Piece.defect_nonneg _ p)) z)

variable (N s) in
abbrev raise (X : ∀ i : M.Index I, (W i.1).J → L.Sub ι) : (M.stages N s).Family ι := fun i j => X i j ⊓ (M.piece N s i j).top

variable (N t) in
abbrev lower (X : ∀ i : M.Index I, (W i.1).J → L.Sub ι) : (M.stages N t).Family ι := fun i j => X i j ⊔ (M.piece N t i j).bot

variable (l : t ≤ s) {X Y : ∀ i : M.Index I, (W i.1).J → L.Sub ι} {i : M.Index I}
include l

private theorem bot_le (i j) : ((M.piece N s i j).bot : L.Sub ι) ≤ (M.piece N t i j).bot := by rw [bot_eq, bot_eq]; exact Spot.values_anti (l i j)
private theorem top_le (i j) : ((M.piece N s i j).top : L.Sub ι) ≤ (M.piece N t i j).top := by rw [top_eq, top_eq]; exact Spot.values_anti (l i j)

private theorem top_sup (f : M.Fine s i) (j) : (M.piece N s i j).top ⊔ (M.piece N t i j).bot = ((M.piece N t i j).top : L.Sub ι) := by
  rw [top_eq, top_eq, bot_eq]
  exact (Spot.values_sup_part (fun _ => Spot.has_top _) (fun _ => Spot.has_bot _) (f.room j) (l i j)).trans (by rw [sup_eq_left.2 (Piece.bot_le_top _)])

private theorem has_raise (h : (M.stages N t).Has X) : (M.stages N s).Has (raise N s X) :=
  have k := (M.stages N s).has_top (ι := ι)
  ⟨fun i j => ⟨Class.inf _ (h.1 i j).sh (k.1 i j).sh, le_inf ((bot_le l i j).trans (h.1 i j).bot_le) (k.1 i j).bot_le, inf_le_right⟩, fun i j => Class.inf _ (h.2 i j) (k.2 i j)⟩

private theorem has_lower (h : (M.stages N s).Has X) : (M.stages N t).Has (lower N t X) :=
  have k := (M.stages N t).has_bot (ι := ι)
  ⟨fun i j => ⟨Class.sup _ (h.1 i j).sh (k.1 i j).sh, le_sup_right, sup_le ((h.1 i j).le_top.trans (top_le l i j)) (k.1 i j).le_top⟩, fun i j => Class.sup _ (h.2 i j) (k.2 i j)⟩

private theorem fin_raise (h : (M.stages N t).Fin X) : (M.stages N s).Fin (raise N s X) :=
  ⟨has_raise l h.1, fun i j v => Class.inf _ (h.2 i j v) ((M.stages N s).fin_top.2 i j v)⟩

private theorem fin_lower (h : (M.stages N s).Fin X) : (M.stages N t).Fin (lower N t X) :=
  ⟨has_lower l h.1, fun i j v => Class.sup _ (h.2 i j v) ((M.stages N t).fin_bot.2 i j v)⟩

private theorem lower_raise (h : (M.stages N t).Has X) (f : M.Fine s i) (j) : lower N t (raise N s X) i j = X i j :=
  (inf_sup_assoc_of_le _ (h.1 i j).bot_le).trans ((congrArg _ (top_sup l f j)).trans (inf_eq_left.2 (h.1 i j).le_top))

private theorem ht_raise (h : (M.stages N t).Fin X) (f : M.Fine s i) (p j) : (M.piece N s i j).ht p (raise N s X i j) ≤
    (M.piece N t i j).ht p (X i j) + (M.piece N s i j).ht p ((M.piece N s i j).top : L.Sub ι) - (M.piece N t i j).ht p ((M.piece N t i j).top : L.Sub ι) := by
  have d := Vars.deg_super (h.2 i j p) ((M.piece N s i j).fin_top.fin p)
  have r := congrArg ((M.piece N s i j).form p * ·) (rk_sup_add_inf (X i j) (M.piece N s i j).top)
  have e : X i j ⊔ (M.piece N s i j).top = (M.piece N t i j).top := by
    have := top_sup (N := N) (ι := ι) l f j; have := (h.1.1 i j).bot_le; have := (h.1.1 i j).le_top
    dsimp only at *; order
  simp only [e, Piece.ht, Piece.rk] at d r ⊢; linarith

omit l in
private theorem ht_lower (h : (M.stages N s).Fin X) (p i j) : (M.piece N t i j).ht p (lower N t X i j) ≤
    (M.piece N s i j).ht p (X i j) - (M.piece N s i j).ht p (X i j ⊓ raise N s (M.stages N t).bot i j) := by
  have d := Vars.deg_super (h.2 i j p) ((M.piece N t i j).fin_bot.fin p)
  have r := congrArg ((M.piece N s i j).form p * ·) (rk_sup_add_inf (X i j) (M.piece N t i j).bot)
  rw [← inf_assoc, inf_right_comm, inf_eq_left.2 (h.1.1 i j).le_top]
  simp only [Piece.ht, Piece.rk] at d r ⊢; linarith

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [Unbounded (𝒰 : Filter I)]
  {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K']
  {Λ : (M.stages N s).Limit (M.ultra 𝒰) k K} {Λ' : (M.stages N t).Limit (M.ultra 𝒰) k K'} {G : FlatSheaf k (U × N) K} {G' : FlatSheaf k (U × N) K'}

theorem exists_onto (ds : M.HasDegree s B) (dt : M.HasDegree t A) (ps : 0 < B) (pt : 0 < A) (g : Λ.Gives G) (g' : Λ'.Gives G') :
    ∃ Q : G.Onto G' (A / B), ∀ {ι : Type} [Finite ι] {X} {Y : K'.Sub ι}, Λ'.To X Y → Λ.To (raise N s X) (Q.raise Y) := by
  have {ι : Type} [Finite ι] (Y : K'.Sub ι) : ∃ E, ∀ {X}, Λ'.To X Y → Λ.To (raise N s X) E := by
    obtain ⟨X, h⟩ := Λ'.exists_to Y
    refine ⟨_, fun h' => (Λ.to_lim (has_raise l h.has)).congr (has_raise l h'.has) (squeeze_zero (fun _ => Stage.dist_nonneg ..)
      (fun i => Stage.sum_le _ fun j => ?_) (mul_zero (A / B) ▸ ds.rescale dt ps pt (fun _ _ => dist_nonneg) (h'.dist_zero h)))⟩
    exact (dist_inf_inf ..).trans (by simp)
  choose R e using @this
  have fine := ds.fine (𝒰 := 𝒰) ps
  have inf {ι : Type} [Finite ι] (X Y : K'.Sub ι) : R (X ⊓ Y) = R X ⊓ R Y :=
    let ⟨_, x⟩ := Λ'.exists_to X; let ⟨_, y⟩ := Λ'.exists_to Y
    ((e _ (x.inf y)).of_eq fun _ _ => inf_inf_distrib_right ..).unique ((e _ x).inf (e _ y))
  have bot {ι : Type} [Finite ι] : R ⊥ = (R ⊥).pow ι := (e _ Λ'.to_bot).unique ((e _ Λ'.to_lo).pow.of_eq fun _ _ => by ext; simp [forall_and])
  have rank {ι : Type} [Finite ι] (Y : K'.Sub ι) : rk (R Y) = rk ((R ⊥).pow ι) + A / B * rk Y := by
    obtain ⟨X, h⟩ := Λ'.exists_to Y
    have := tendsto_nhds_unique_of_eventuallyEq ((e _ h).tendsto_excess₂ (e _ Λ'.to_bot)) (ds.rescale dt ps pt (fun i j => (h.has.1 i j).rk_nonneg) h.tendsto_rk)
      (fine.mono fun i f => Stage.sum_congr _ fun j => by
        conv_rhs => rw [← lower_raise l h.has f, Piece.rk, ← exc]
        rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, inf_right_comm])
    rw [excess_eq_rank_sub_rank_inf₂, ← inf, inf_bot_eq, bot] at this; linarith
  have up {ι : Type} [Finite ι] {p X} {Y : K'.Sub ι} (h : Λ'.To X Y) (f : (M.stages N t).Fin X) (b : (M.stages N t).Best (M.ultra 𝒰) X p) :
      ∃ a : M.Index I → ℝ, (∀ᶠ i in M.ultra 𝒰, (M.stages N s i).ht p (raise N s X i) ≤ a i) ∧ Tendsto a (M.ultra 𝒰) (𝓝 (A / B * G'.ht p Y)) := by
    have := ((ds.rescale_ht dt ps pt g'.neutral f (g'.tendsto_ht h f b)).add (g.tendsto_ht (ι := ι) (x := p) Λ.to_top (Stages.fin_top _) g.neutral.best_top)).sub
      (ds.rescale_ht dt ps pt g'.neutral (Stages.fin_top _) (g'.tendsto_ht (ι := ι) (x := p) Λ'.to_top (Stages.fin_top _) g'.neutral.best_top))
    rw [G.ht_top, G'.ht_top, mul_zero, add_sub_cancel_right] at this
    exact ⟨_, fine.mono fun i k => by gather_sums; exact Stage.sum_le _ (ht_raise l f k p), this⟩
  have le {ι : Type} [Finite ι] {p} {Y : K'.Sub ι} (y : G'.Fin p Y) : G.Fin p (R Y) ∧ G.ht p (R Y) ≤ A / B * G'.ht p Y :=
    let ⟨_, h, f, b⟩ := g'.exists_best_at y; let ⟨_, u, v⟩ := up h f b; g.ht_le_of_tendsto (e _ h) (fin_raise l f) u v
  have down {ι : Type} [Finite ι] {X} {E : K.Sub ι} (h : Λ.To X E) (v : R ⊥ ≤ E) : R (Λ'.lim (lower N t X)) = E :=
    (((e _ (Λ'.to_lim (has_lower l h.has))).of_eq fun i j => sup_inf_assoc_of_le _ (h.has.1 i j).le_top).unique (h.sup (e _ Λ'.to_bot))).trans (sup_eq_left.2 v)
  have ge {ι : Type} [Finite ι] {p} {Y : K'.Sub ι} (y : G.Fin p (R Y)) : G'.Fin p Y ∧ G'.ht p Y ≤ B / A * G.ht p (R Y) := by
    obtain ⟨X, h, f, b⟩ := g.exists_best_at y
    have inj {X Y : K'.Sub ι} (e : R X = R Y) : X ≤ Y :=
      inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_mul_le_mul_left (by have := rank (X ⊓ Y); rw [inf, ← e, inf_idem, rank] at this; linarith) (div_pos pt ps)))
    have d := down h (by rw [← inf_eq_left, ← inf, bot_inf_eq])
    have z := (dt.rescale_ht ds pt ps g.neutral f (g.tendsto_ht h f b)).add
      ((dt.rescale ds pt ps (fun _ _ => Piece.defect_nonneg _ p) (g.neutral.tendsto_defect p)).const_mul (Nat.card ι : ℝ))
    rw [mul_zero, mul_zero, add_zero] at z
    refine g'.ht_le_of_tendsto ((inj d).antisymm (inj d.symm) ▸ Λ'.to_lim (has_lower l h.has)) (fin_lower l f) (.of_forall fun i => ?_) z
    gather_sums
    exact Stage.sum_le _ fun j => by linarith [ht_lower (t := t) f p i j, ((f.inf (fin_raise l (Stages.fin_bot _))).piece i j).le_ht p]
  have ht {ι : Type} [Finite ι] {p} {Y : K'.Sub ι} (y : G'.Fin p Y) : G.ht p (R Y) = A / B * G'.ht p Y :=
    (le y).2.antisymm ((le_inv_mul_iff₀ (div_pos pt ps)).1 (inv_div A B ▸ (ge (le y).1).2))
  refine ⟨⟨R ⊥, R, div_pos pt ps, bot, inf, fun f Y => ?_, fun {_ _ E} v => (Λ.exists_to E).elim fun _ h => ⟨_, down h (bot.trans_le v)⟩, rank,
    ⟨fun h => (ge h).1, fun h => (le h).1⟩, ht, fun {ι _ p Y' Y} q a => ?_⟩, e _⟩
  · obtain ⟨X, h⟩ := Λ'.exists_to Y
    refine (e _ (h.limit_scalarComap_inf_top f)).unique (((e _ h).limit_scalarComap_inf_top f).of_eq fun i j => (scalarComap_inf_pow ..).symm.trans ?_)
    exact (congrArg _ (inf_eq_right.2 (top_le (N := N) l i j)).symm).trans (inf_assoc ..).symm
  obtain ⟨X', X, h', h, f', f, b', b, o⟩ := g'.exists_best_pair q
  have best {X} {Y : K'.Sub ι} (h : Λ'.To X Y) (f b) : (M.stages N s).Best (M.ultra 𝒰) (raise N s X) p :=
    let ⟨_, u, v⟩ := up (p := p) h f b; g.best_of_le (e _ h) (fin_raise l f) u (ht (g'.fin_of_best h f b) ▸ v)
  have o' : raise N s X' ≤ raise N s X := fun i j => inf_le_inf_right _ (o i j)
  have l₀ : G.h0 p (R Y') (R Y) a ≤ _ := le_of_tendsto_of_tendsto' (g.tendsto_h0 (e _ h') (e _ h) (fin_raise l f') (fin_raise l f) (best h' f' b') (best h f b) o' a)
    (ds.rescale dt ps pt (fun i j => (f'.piece i j).h0_nonneg (f.piece i j) (o i j) p a) (g'.tendsto_h0 h' h f' f b' b o a)) fun i => Stage.sum_le _ fun j => by
      have m := ((M.piece N s i j).fin_top (ι := ι))
      rw [Piece.h0_eq, Piece.h0_eq, PHom.map_inf _ (h.has.1 i j).moving_of_has m.moving_of_has, PHom.map_inf _ (h'.has.1 i j).moving_of_has m.moving_of_has]
      exact h0_inf_le ((f'.piece i j).isSubbundlePair_ev_of_le (f.piece i j) (o i j) p) (m.bundle_stage_eval p) _
  have l₁ : _ ≤ G.h1 p (R Y') (R Y) a := le_of_tendsto_of_tendsto
    (ds.rescale dt ps pt (fun i j => (f'.piece i j).h1_nonneg (f.piece i j) (o i j) p a) (g'.tendsto_h1 h' h f' f b' b o a))
    (g.tendsto_h1 (e _ h') (e _ h) (fin_raise l f') (fin_raise l f) (best h' f' b') (best h f b) o' a) <| fine.mono fun i r => Stage.sum_le _ fun j => by
      have m := ((M.piece N t i j).fin_bot (ι := ι))
      have x := (fin_raise l f).piece i j; have x' := (fin_raise l f').piece i j
      conv_lhs => rw [← lower_raise l h.has r, ← lower_raise l h'.has r]
      rw [Piece.h1_eq, Piece.h1_eq, PHom.map_sup _ x.moving_of_has m.moving_of_has, PHom.map_sup _ x'.moving_of_has m.moving_of_has]
      exact h1_sup_le (x'.isSubbundlePair_ev_of_le x (o' i j) p) (m.bundle_stage_eval p) _
  have u := G.h0_sub_h1 ⟨(le q.1).1, (le q.2).1, (e _ h').le (e _ h) o'⟩ a
  rw [ht q.1, ht q.2, rank Y, rank Y'] at u
  linarith [congrArg (A / B * ·) (G'.h0_sub_h1 q a)]

end GaussianFoundations.Points.Construction.Flat.Master
