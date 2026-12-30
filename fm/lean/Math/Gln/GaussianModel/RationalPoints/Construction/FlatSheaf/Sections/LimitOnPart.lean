import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Ranks
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.QuotientOnPart

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {𝒰 : Ultrafilter I} {A B a : ℝ}
  {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

structure Level (M : Master W) (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] (Λ : W.Limit 𝒰 k K) (F : FlatSheaf k U K) (s : M.Part) (A : ℝ) where
  base : Λ.Gives F
  degree : M.HasDegree s A
  pos : 0 < A
  lin : Lin
  [ranked : Ranked lin]
  [complete : Complete lin]
  [module : Module k lin.M]
  [linear : Linear k lin]
  limit : (M.stages N s).Limit (M.ultra 𝒰) k lin
  sheaf : FlatSheaf k (U × N) lin
  gives : limit.Gives sheaf
  Φ : Emb K lin
  [scalars : Φ.KeepsScalars k]
  to_Φ {ι : Type} [Finite ι] {X : W.Family ι} {Y} : Λ.To X Y → limit.To (M.Φ s X) (Φ Y)

attribute [instance] Level.ranked Level.complete Level.module Level.linear Level.scalars
variable [c.C.toClass.HasScalars k] [Unbounded (𝒰 : Filter I)] {M : Master W} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {Λ : W.Limit 𝒰 k K}
  {F : FlatSheaf k U K} {s t : M.Part} {X : W.Family ι} {Y' Y : K.Sub ι} {v : U}

theorem nonempty_level (g : Λ.Gives F) (d : M.HasDegree s A) (pos : 0 < A) {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K']
    {Λ' : (M.stages N s).Limit (M.ultra 𝒰) k K'} {G} (g' : Λ'.Gives G) : Nonempty (M.Level N Λ F s A) := by
  have := Λ'.complete
  have e {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family ι} {Y : W.Family κ} (f : Matrix κ ι k) (x : W.Has X) (y : W.Has Y) (i j) :
      M.Φ s (fun n j => X n j ⊓ (Y n j).scalarComap f) i j = M.Φ s X i j ⊓ (M.Φ s Y i j).scalarComap f := by
    have x := M.has_spot x i j
    have e := Spot.values_inf (s := s i j) (fun _ => x) fun _ => M.has_spot (y.stages_has_scalarComap f) i j
    rwa [Spot.values_kcomap fun _ => M.has_spot y i j, inf_comm (scalarComap ..), inf_comm (scalarComap ..), ← inf_assoc, ← inf_assoc, inf_eq_left.2 x.le_top,
      inf_eq_left.2 (Spot.Φ_mono x (Spot.has_top _) x.le_top)] at e
  obtain ⟨Φ, _, h⟩ := Λ.exists_emb Λ' (M.Φ s) (M.has_Φ s N) (fun f x y l i j => inf_eq_left.1 (by simp only [← e f x y, inf_eq_left.2 (l _ _)]))
    (fun x t => (t.comp M.tendsto_fst).congr' ((d.fine pos).mono fun _ f => (f.rk_Φ N x).symm)) fun f x y i j => (e f x y i j).ge
  exact ⟨g, d, pos, K', Λ', G, g', Φ, h⟩

variable (M s) in
def Free (a : ℝ) : Prop := ∀ i j, (M.spot i j).Free (s i j) a

namespace Level
variable (G : M.Level N Λ F s A)

theorem fin_Φ (φ) (y : F.Fin v Y) : G.sheaf.Fin (v, φ) (G.Φ Y) :=
  let ⟨_, h, f, b⟩ := G.base.exists_best_at y; G.gives.fin_of_best (G.to_Φ h) (M.fin_Φ s N f) (G.degree.best_Φ N G.pos f b)

theorem h0_Φ (φ) (y' : F.Fin v Y') (y : F.Fin v Y) (l : Y' ≤ Y) : G.sheaf.h0 (v, φ) (G.Φ Y') (G.Φ Y) = F.h0 v Y' Y := funext fun a => by
  obtain ⟨X', X, h', h, f', f, b', b, l⟩ := G.base.exists_best_pair ⟨y', y, l⟩
  have o (i j) : M.Φ s X' i j ≤ M.Φ s X i j := Spot.Φ_mono (M.has_spot f'.1 i j) (M.has_spot f.1 i j) (l i.1 j)
  have t := G.gives.tendsto_h0 (x := (v, φ)) (G.to_Φ h') (G.to_Φ h) (M.fin_Φ s N f') (M.fin_Φ s N f) (G.degree.best_Φ N G.pos f' b') (G.degree.best_Φ N G.pos f b) o a
  exact tendsto_nhds_unique (t.congr' ((G.degree.fine G.pos).mono fun _ e => e.h0_Φ N (v, φ) a f' f l)) ((G.base.tendsto_h0 h' h f' f b' b l a).comp M.tendsto_fst)

theorem neutral_Φ (φ) (n : F.Neutral v Y) : G.sheaf.Neutral (v, φ) (G.Φ Y) :=
  let ⟨_, h, f, b⟩ := G.base.exists_best_at n.1
  G.gives.neutral_of_tendsto (G.to_Φ h) (M.fin_Φ s N f) ((G.degree.fine G.pos).mono fun _ e => (e.ht_Φ N _ f).le)
    (F.ht_of_neutral n ▸ (G.base.tendsto_ht h f b).comp M.tendsto_fst)

def T (a : ℝ) : G.lin.Sub Unit := G.limit.lim (M.Ψ s a W.top)

theorem to_T (a) : G.limit.To (M.Ψ s a W.top) ((G.T a).pow ι) := (G.limit.to_lim (M.has_Ψ N s W.fin_top a)).pow.of_eq fun i j => by
  have e {ι : Type} [Finite ι] : M.Ψ s a (W.top : W.Family ι) i j = ((M.spot i j).H a (W i.1 j).hi ⊓ (M.piece N s i j).hi ⊔ (M.piece N s i j).lo).pow ι := by
    simp only [Master.Ψ, Spot.Ψ, Spot.induce, Spot.H, Spot.sec, Spot.movingSubsheaf, Pole.sheaf, pow_sup, pow_inf, ← Lax.map_pow, Stages.top, Piece.bot, pow_unit,
      ← PHom.map_pow _ (M.spot i j).has_hi.moves, ← PHom.map_pow _ (M.spot i j).has_lo.moves]
    exact congrArg₂ _ (congrArg _ (Spot.pow_Φ_hi (σ := M.spot i j)).symm) (Spot.pow_Φ_lo (σ := M.spot i j)).symm
  rw [e, e, pow_unit]

include G in
theorem tendsto_excess₂ (h : W.Has X) :
    Tendsto (fun i => (M.stages N s i).sum fun j => exc ((M.spot i j).sec (X i.1 j)) (M.Φ s X i j)) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 0) := by
  refine fun V e => M.eventually (.of_forall fun n => .of_forall fun m => Tendsto.eventually_mem ?_ e)
  have (j : (W n).J) : Tendsto (fun γ => (M.F m).width * exc ((M.spot (n, m, γ) j).sec (X n j)) (M.Φ s X (n, m, γ) j)) M.𝒱 (𝓝 0) :=
    tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (mul_nonneg (M.F m).width_pos.le (by simp)),
      fun _ p => (G.degree.eventually_width_mul_excess_le h n m j (half_pos p)).mono fun _ l => l.trans_lt (half_lt_self p)⟩
  convert tendsto_finsetSum .univ fun j _ => ((this j).div (G.degree.tendsto_degree n m j) G.pos.ne').const_mul (2 * (W n).weight j) using 2
  · exact Finset.sum_congr rfl fun j _ => by dsimp only [Pi.div_apply]; ring
  · simp

theorem Ψ_le_Φ (h : Λ.To X Y) {E} (e : G.limit.To (M.Ψ s a X) E) : E ≤ G.Φ Y :=
  (e.le_iff (G.to_Φ h)).2 <| squeeze_zero (fun _ => Stage.stage_excess_nonneg ..) (fun i => Stage.sum_le _ fun j => (excess_sup_le₂ ..).trans <| by
    rw [excess_eq_zero₂.2 (Spot.Φ_mono (Spot.has_bot _) (M.has_spot h.has i j) (h.has.1 _ j).bot_le), add_zero]
    exact excess_mono₃ (inf_le_left.trans inf_le_left) le_rfl) (G.tendsto_excess₂ h.has)

theorem rk_le (free : M.Free s a) (y : F.Fin M.x Y) : A * rk (G.Φ Y ⊓ (G.T a).pow ι) ≤ F.h0 M.x ⊥ Y a + F.h0 M.x Y ⊤ (a - A) := by
  have g := G.base
  obtain ⟨X, h, f, b⟩ := g.exists_best_at y
  rw [inf_comm]
  exact G.degree.le_of_below G.pos (G.degree.below_inf free f) ((G.to_T a).inf (G.to_Φ h)).tendsto_rk
    ((g.tendsto_h0 Λ.to_bot h W.fin_bot f g.neutral.best_bot b (fun n j => (f.has n j).bot_le) a).add
      (g.tendsto_h0 h Λ.to_top f W.fin_top b g.neutral.best_top (fun n j => (f.has n j).le_top) _) |>.congr fun _ => (Stage.sum_add ..).symm)

theorem le_rk (free : M.Free s a) (l : a ≤ A) (h : Λ.To X Y) (f : W.Fin X) (b : W.Best 𝒰 X M.x) {E} (e : G.limit.To (M.Ψ s a X) E) : F.h0 M.x ⊥ Y a ≤ A * rk E := by
  have g := G.base
  have := G.degree.le_of_below G.pos (G.degree.below_Ψ free f) (e.tendsto_rk.neg.congr fun _ => (Stage.sum_neg ..).symm)
    ((g.tendsto_h0 (ι := ι) Λ.to_bot Λ.to_top W.fin_bot W.fin_top g.neutral.best_bot g.neutral.best_top (fun n j => (W n j).bot_le_top) _).sub
      (g.tendsto_h0 Λ.to_bot h W.fin_bot f g.neutral.best_bot b (fun n j => (f.has n j).bot_le) a) |>.congr fun _ => (Stage.sum_sub ..).symm)
  rw [F.h0_of_nonpos (F.isBundleQuotientAlong_bot (Class.top _)) (Class.bot _) (sub_nonpos.2 l)] at this; linarith

theorem rk_T (free : M.Free s a) (l : a ≤ A) : A * rk (G.T a) = max a 0 := by
  have h := G.rk_le (ι := Unit) free (Class.top _)
  have h' := G.le_rk (ι := Unit) free l Λ.to_top W.fin_top G.base.neutral.best_top (G.to_T a)
  simp [F.h0_neutral] at h h'; grind

variable (G' : M.Level N Λ F t B)

structure Link extends G.sheaf.Split G'.sheaf (B / A) (G.T B) where
  to_raise {ι : Type} [Finite ι] {X} {Y : G'.lin.Sub ι} : G'.limit.To X Y → G.limit.To (Master.raise N s X) (raise Y)
  up_eq {ι : Type} [Finite ι] {E : ∀ i : M.Index I, (W i.1).J → L.Sub ι} {Y Y'} : (∀ i j, E i j ≤ (M.spot i j).H B (W i.1 j).top) →
    G.limit.To (fun i j => (M.spot i j).induce (s i j) (E i j)) Y → G'.limit.To (fun i j => (M.spot i j).induce (t i j) (E i j)) Y' → toSplit.up Y' = Y

theorem nonempty_link (l : t ≤ s) (l' : B ≤ A) (free : M.Free s B) : Nonempty (G.Link G') := by
  obtain ⟨Q, e⟩ := exists_onto l G.degree G'.degree G.pos G'.pos G.gives G'.gives
  have key {ι : Type} [Finite ι] {E : ∀ i : M.Index I, (W i.1).J → L.Sub ι} {Y Y'} (o : ∀ i j, E i j ≤ (M.spot i j).H B (W i.1 j).top)
      (h : G.limit.To (fun i j => (M.spot i j).induce (s i j) (E i j)) Y) (h' : G'.limit.To (fun i j => (M.spot i j).induce (t i j) (E i j)) Y') :
      Q.raise Y' = Y ⊔ Q.V.pow ι := by
    rw [← Q.raise_bot, (e h').eq_iff (h.sup (e G'.limit.to_bot))]
    refine squeeze_zero (fun _ => Stage.dist_nonneg ..) (fun i => Stage.sum_le _ fun j => ?_) (G.tendsto_excess₂ (W.has_top (ι := ι)))
    have b : M.Φ s (W.bot : W.Family ι) i j ≤ M.Φ t W.bot i j ⊓ M.Φ s W.top i j :=
      le_inf (Spot.values_anti (l i j)) (Spot.Φ_mono (Spot.has_bot _) (Spot.has_top _) (Piece.bot_le_top _))
    change dist (_ ⊓ (M.piece N s i j).top) (_ ⊔ (M.piece N t i j).bot ⊓ (M.piece N s i j).top) ≤ _
    rw [M.top_eq, M.bot_eq]; simp only [Spot.induce]
    rw [sup_assoc, sup_eq_right.2 b, ← sup_inf_assoc_of_le _ inf_le_right]
    grw [dist_inf_inf, dist_sup_sup, dist_self, dist_self, add_zero, add_zero, dist_comm, dist_of_le (inf_le_inf_left _ (Spot.values_anti (l i j))),
      rk_mono inf_le_left, ← excess_eq_rank_sub_rank_inf₂]
    exact excess_mono₃ ((o i j).trans inf_le_left) le_rfl
  have r : rk (G.T B) = B / A := eq_div_of_mul_eq G.pos.ne' (by rw [mul_comm, G.rk_T free l', max_eq_left G'.pos.le])
  have r' : rk (G'.T B) = 1 := (mul_eq_left₀ G'.pos.ne').1 ((G'.rk_T (fun i j k m => free i j k (l i j m)) le_rfl).trans (max_eq_left G'.pos.le))
  have z : G.T B ⊓ Q.V = ⊥ := rk_eq_zero.1 <| by
    have := congrArg rk (key (ι := Unit) (fun _ _ => le_rfl) (G.to_T B) (G'.to_T B))
    simp only [Q.rk_raise, pow_unit, r'] at this
    linarith [rk_sup_add_inf (G.T B) Q.V]
  let R : G.sheaf.Split G'.sheaf (B / A) (G.T B) := ⟨Q, z, r.ge⟩
  refine ⟨R, e, fun {ι _ E Y Y'} o h h' => (congrArg (· ⊓ _) (key o h h')).trans ?_⟩
  rw [sup_inf_assoc_of_le _ (h.le (G.to_T B) fun i j => sup_le_sup_right (inf_le_inf_right _ (o i j)) _), inf_comm]
  exact sup_eq_left.2 (R.pow_inf.trans_le bot_le)

end Level
end GaussianFoundations.Points.Construction.Flat.Master
