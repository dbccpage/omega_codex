import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.LimitOnPart
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Intersection
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Descent

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {𝒰 : Ultrafilter I} {A a a' r : ℝ} {M : Master W} {s : M.Part}
  {h : ∀ i : M.Index I, (W i.1).J → ℕ → ℝ}

variable (s h) in
def share (a : ℝ) (i : M.Index I) (j : (W i.1).J) : ℝ := (∑ k ∈ s i j, if h i j k < a then 1 else 0) / (s i j).card

variable (𝒰 s h A) in
def Spread : Prop := ∀ ⦃a⦄, 0 ≤ a → a ≤ A → ∀ θ > 0, ∀ᶠ i in M.ultra 𝒰, ∀ j, |share s h a i j - a / A| ≤ θ

theorem Spread.tendsto (e : Spread 𝒰 A s h) (p : 0 ≤ a) (l : a ≤ A) {f : ∀ n, (W n).J → ℝ} (n : ∀ n j, 0 ≤ f n j) (t : Tendsto (fun n => (W n).sum (f n)) 𝒰 (𝓝 r)) :
    Tendsto (fun i => (W i.1).sum fun j => share s h a i j * f i.1 j) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 (a / A * r)) := by
  have t := t.comp M.tendsto_fst
  suffices o : (fun i => (W i.1).sum (fun j => share s h a i j * f i.1 j) - a / A * (W i.1).sum (f i.1)) =o[(M.ultra 𝒰 : Filter (M.Index I))] fun i => (W i.1).sum (f i.1) by
    simpa using (o.tendsto_zero_of_tendsto t).add (t.const_mul (a / A))
  refine .of_bound fun θ q => (e p l θ q).mono fun i b => ?_
  rw [Real.norm_of_nonneg (Stage.sum_nonneg _ (n _)), Real.norm_eq_abs, abs_le]
  constructor <;> gather_sums <;> refine Stage.sum_le _ fun j => ?_ <;> nlinarith [abs_le.1 (b j), n i.1 j]

private theorem mean_eq (l : a' ≤ a) (i j) (x y z : ℝ) (n : (s i j).Nonempty) : (∑ k ∈ s i j, if h i j k < a' then x else if h i j k < a then y else z) / (s i j).card =
    share s h a' i j * x + (share s h a i j * y - share s h a' i j * y) + (z - share s h a i j * z) := by
  have : ((s i j).card : ℝ) ≠ 0 := by simpa using n.ne_empty
  simp only [share, div_eq_iff this, add_mul, sub_mul, mul_right_comm _ _ ((s i j).card : ℝ), div_mul_cancel₀ _ this]
  rw [mul_comm z, ← nsmul_eq_mul, ← Finset.sum_const]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by grind

variable (h) in
private abbrev mix (a' a : ℝ) (X : W.Family ι) (i : M.Index I) (j : (W i.1).J) (k : ℕ) : L.Sub ι :=
  if h i j k < a' then (W i.1 j).top else if h i j k < a then X i.1 j else (W i.1 j).bot

private theorem mix_mono {X Y : W.Family ι} (l : X ≤ Y) (i j k) : mix h a' a X i j k ≤ mix h a' a Y i j k := by
  unfold mix; split_ifs
  exacts [le_rfl, l _ j, le_rfl]

variable [c.spectrum.Growth] {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] [c.C.toClass.HasScalars k]
  [Unbounded (𝒰 : Filter I)] {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {X : W.Family ι} {Y : K.Sub ι} {v : U}

private theorem has_mix (x : W.Has X) (i j k) : (M.spot i j).Has (mix h a' a X i j k) := by
  unfold mix; split_ifs
  exacts [(M.spot i j).has_top, M.has_spot x i j, (M.spot i j).has_bot]

private theorem fin_mix (x : W.Fin X) (i j k) : (W i.1 j).Fin (mix h a' a X i j k) := by
  unfold mix; split_ifs
  exacts [Piece.fin_top _, x.piece .., Piece.fin_bot _]

namespace Level
variable (G : M.Level N Λ F s A) (h)

def V (a : ℝ) : G.lin.Sub Unit := G.limit.lim fun i j => (M.spot i j).values (s i j) fun k => if h i j k < a then (W i.1 j).hi else (W i.1 j).lo

theorem to_V (a) : G.limit.To (fun i j => (M.spot i j).values (s i j) fun k => if h i j k < a then (W i.1 j).top else (W i.1 j).bot) ((G.V h a).pow ι) :=
  have m (i j k) : (M.spot i j).Has (if h i j k < a then (W i.1 j).hi else (W i.1 j).lo) := by split; exacts [(M.spot i j).has_hi, (M.spot i j).has_lo]
  (G.limit.to_lim (M.has_values s N m)).pow.of_eq fun i j => by rw [Spot.values_pow (m i j)]; simp only [apply_ite (pow ι)]

private theorem to_layer (x : Λ.To X Y) (a' a) :
    G.limit.To (fun i j => (M.spot i j).values (s i j) (mix h a' a X i j)) (G.Φ Y ⊓ (G.V h a).pow ι ⊔ (G.V h a').pow ι) := by
  have m (a i j k) : (M.spot i j).Has (if h i j k < a then (W i.1 j).top else ((W i.1 j).bot : L.Sub ι)) := by split; exacts [(M.spot i j).has_top, (M.spot i j).has_bot]
  refine (((G.to_Φ x).inf (G.to_V h a)).sup (G.to_V h a')).congr (M.has_values s N (has_mix x.has)) (tendsto_const_nhds.congr' ((G.degree.fine G.pos).mono fun i f => ?_))
  refine (Stage.dist_self _ _).symm.trans (congrArg _ (funext fun j => ?_))
  have y := M.has_spot x.has i j
  rw [← Spot.values_inf (fun _ => y) (m a i j), ← Spot.values_sup (fun k => y.inf (m a i j k)) (m a' i j) (f.room j)]
  refine congrArg _ (funext fun k => ?_)
  have := (x.has.1 i.1 j).bot_le; have := (x.has.1 i.1 j).le_top
  unfold mix; split_ifs <;> order

include G in
private theorem best_layer (x : W.Fin X) (b : W.Best 𝒰 X v) : (M.stages N s).Best (M.ultra 𝒰) (fun i j => (M.spot i j).values (s i j) (mix h a' a X i j)) (v, 0) := fun ε p => by
  obtain ⟨t₁, b₁⟩ := b (ε / 3) (by positivity)
  obtain ⟨t₂, b₂⟩ := G.base.neutral.best_bot (ι := ι) (x := v) (ε / 3) (by positivity)
  obtain ⟨t₃, b₃⟩ := G.base.neutral.best_top (ι := ι) (x := v) (ε / 3) (by positivity)
  obtain ⟨t, l₁, l₂, l₃⟩ : ∃ t, t₁ ≤ t ∧ t₂ ≤ t ∧ t₃ ≤ t := ⟨t₁ ⊔ t₂ ⊔ t₃, by simp⟩
  refine ⟨t, ?_⟩
  filter_upwards [G.degree.fine G.pos, M.tendsto_fst.eventually (b₁.and (b₂.and b₃))] with i f ⟨b₁, b₂, b₃⟩
  refine (f.price_slopeTail_values_eq_average N _ t (has_mix x.1 i) (fin_mix x i)).trans_le (le_trans ?_ ((add_le_add_three ((x.price_stageDegreeExcess_antitone _ v l₁).trans b₁)
    ((W.fin_bot.price_stageDegreeExcess_antitone _ v l₂).trans b₂) ((W.fin_top.price_stageDegreeExcess_antitone _ v l₃).trans b₃)).trans (by linarith)))
  gather_sums
  refine Stage.sum_le _ fun j => (div_le_iff₀' (by simpa using f.nonempty j)).2 ((Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans (nsmul_eq_mul ..).le)
  have := (x.piece _ j).price_pieceDegreeExcess_nonneg v t; have := ((W i.1 j).fin_bot (ι := ι)).price_pieceDegreeExcess_nonneg v t; have := ((W i.1 j).fin_top (ι := ι)).price_pieceDegreeExcess_nonneg v t
  unfold mix; split_ifs <;> linarith

omit [Unbounded (𝒰 : Filter I)] in
private theorem exists_bounds {u b m : ℝ} (x : W.Has X) (p : 0 ≤ b) (e : ∀ ε > 0, ∀ᶠ n in 𝒰, ∀ E, (∀ j, (W n j).Fin (E j) ∧ On W.sites (E j)) →
    u * (W n).rk E - b * (W n).exc E (X n) - (W n).ht v E ≤ m + ε) : ∃ (f : ∀ n, (W n).J → ℝ), (∃ r ≤ m, Tendsto (fun n => (W n).sum (f n)) 𝒰 (𝓝 r)) ∧
      (∀ n j, 0 ≤ f n j) ∧ ∀ n j E, (W n j).Fin E → On W.sites E → u * (W n j).rk E - (W n j).ht v E - b * exc E (X n j) ≤ f n j := by
  let S (n j) := (fun E => u * (W n j).rk E - (W n j).ht v E - b * exc E (X n j)) '' {E | (W n j).Fin E ∧ On W.sites E}
  have z (n j) : 0 ∈ S n j := ⟨_, ⟨Piece.fin_bot _, W.has_bot.on n j⟩, by simp [excess_eq_zero₂.2 (x.has n j).bot_le]⟩
  have bdd (n j) : BddAbove (S n j) := ⟨|u| * (Nat.card ι * (W n j).size) + Nat.card ι * (W n j).defect v, Set.forall_mem_image.2 fun E f => by
    nlinarith [f.1.le_ht v, f.1.rk_le, f.1.rk_nonneg, le_abs_self u, abs_nonneg u, exc_nonneg E (X n j)]⟩
  have pos (n j) := le_csSup (bdd n j) (z n j)
  have l (ε) (p : 0 < ε) : ∀ᶠ n in 𝒰, (W n).sum (fun j => sSup (S n j)) ≤ m + ε := (e ε p).mono fun n e => by
    choose a _ t E f k using fun j => exists_seq_tendsto_sSup ⟨_, z n j⟩ (bdd n j)
    refine le_of_tendsto' (tendsto_finsetSum _ fun j _ => (t j).const_mul _) fun i => le_trans (le_of_eq ?_) (e (E · i) (f · i))
    gather_sums; exact Stage.sum_congr _ fun j => by rw [← k]; ring
  obtain ⟨r, -, t⟩ := (isCompact_Icc (a := 0) (b := m + 1)).ultrafilter_le_nhds (𝒰.map fun n => (W n).sum fun j => sSup (S n j))
    (le_principal_iff.2 ((l 1 one_pos).mono fun n l => ⟨Stage.sum_nonneg _ (pos n), l⟩))
  exact ⟨_, ⟨r, le_of_forall_pos_le_add fun ε p => le_of_tendsto t (l ε p), t⟩, pos, fun n j E f o => le_csSup (bdd n j) ⟨E, ⟨f, o⟩, rfl⟩⟩

variable {h}

theorem layered (e : Spread 𝒰 A s h) : F.Layered G.sheaf G.Φ (G.V h) A := by
  have g := G.base
  have fine := G.degree.fine (𝒰 := 𝒰) G.pos
  have pos := G.pos
  have fin {ι : Type} [Finite ι] {X : W.Family ι} (x : W.Fin X) (a' a) := M.fin_values s N (has_mix (h := h) (a' := a') (a := a) x.1) (fin_mix x)
  have rank {ι : Type} [Finite ι] (Y : K.Sub ι) {a} (p : 0 ≤ a) (l : a ≤ A) : A * rk (G.Φ Y ⊓ (G.V h a).pow ι) = a * rk Y := by
    obtain ⟨X, x⟩ := Λ.exists_to Y
    have m (i j k) : (M.spot i j).Has (if h i j k < a then (W i.1 j).top else ((W i.1 j).bot : L.Sub ι)) := by split; exacts [(M.spot i j).has_top, (M.spot i j).has_bot]
    have y := M.has_spot x.has
    rw [tendsto_nhds_unique_of_eventuallyEq (((G.to_Φ x).inf (G.to_V h a)).of_eq fun i j => (Spot.values_inf (fun _ => y i j) (m i j)).symm).tendsto_rk
      (e.tendsto p l (fun n j => (x.has.1 n j).rk_nonneg) x.tendsto_rk) (fine.mono fun i f => (f.rk_values N fun j k => (y i j).inf (m i j k)).trans <|
        Stage.sum_congr _ fun j => by
          rw [share, div_mul_eq_mul_div, Finset.sum_mul]
          exact congrArg (· / _) (Finset.sum_congr rfl fun k _ => by split <;> simp [(x.has.1 _ j).bot_le, (x.has.1 _ j).le_top]))]
    field_simp
  have neutral (v a) : G.sheaf.Neutral (v, 0) (G.V h a) := by
    have := G.gives.neutral_of_tendsto (x := (v, 0)) (G.to_layer (ι := Unit) h Λ.to_bot a a) (fin W.fin_bot a a) (fine.mono fun i f =>
      (f.ht_values N _ (has_mix W.has_bot i) (fin_mix W.fin_bot i)).trans_le <| Stage.sum_le _ fun j => (div_le_iff₀' (by simpa using f.nonempty j)).2 <|
        (Finset.sum_le_card_nsmul _ _ ((W i.1 j).defect v) fun k _ => by
          unfold mix; split_ifs
          exacts [by simpa using (W i.1 j).ht_top_le (ι := Unit) v, (Piece.ht_bot ..).trans_le (Piece.defect_nonneg ..)]).trans
            (nsmul_eq_mul ..).le) ((g.neutral.tendsto_defect v).comp M.tendsto_fst)
    simpa using this
  refine ⟨G.scalars, fun a' a l => ?_, neutral, G.fin_Φ 0, rank, fun {ι _ Y' Y v a' a} y' y o p l l' t => ?_, fun {ι _ Y E v a' a u b m} q le p l l' y lo hi => ?_⟩
  · simpa using (G.to_V (ι := Unit) h a').le (G.to_V h a) fun i j => Spot.values_mono (fun _ => by split; exacts [(M.spot i j).has_top, (M.spot i j).has_bot])
      (fun _ => by split; exacts [(M.spot i j).has_top, (M.spot i j).has_bot]) fun k _ => by have := (W i.1 j).bot_le_top (ι := Unit); split_ifs <;> order
  · obtain ⟨X', X, x', x, f', f, b', b, o⟩ := g.exists_best_pair ⟨y', y, o⟩
    have mono := mix_mono (h := h) (a' := a') (a := a) o
    have lim {a} (p l) := e.tendsto (a := a) p l (fun n j => (f'.piece n j).h0_nonneg (f.piece n j) (o n j) v t) (g.tendsto_h0 x' x f' f b' b o t)
    rw [tendsto_nhds_unique_of_eventuallyEq (G.gives.tendsto_h0 (G.to_layer h x' a' a) (G.to_layer h x a' a) (fin f' ..) (fin f ..) (G.best_layer h f' b') (G.best_layer h f b)
      (fun i j => Spot.values_mono (has_mix f'.1 i j) (has_mix f.1 i j) fun k _ => mono i j k) t) ((lim (p.trans l) l').sub (lim p (l.trans l')))
      (fine.mono fun i r => (r.h0_values N _ t (has_mix f'.1 i) (has_mix f.1 i) (fin_mix f' i) (fin_mix f i) (mono i)).trans <| by
        gather_sums
        refine Stage.sum_congr _ fun j => Eq.trans ?_ ((mean_eq (h := h) l i j 0 ((W i.1 j).h0 v (X' i.1 j) (X i.1 j) t) 0 (r.nonempty j)).trans (by ring))
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold mix; split_ifs
        exacts [h0_self ((Piece.fin_top _).bundle_stage_eval v) _, rfl, h0_self ((Piece.fin_bot _).bundle_stage_eval v) _])]
    field_simp
  obtain ⟨X, x, fx, -⟩ := g.exists_best Y
  obtain ⟨f, ⟨r, rm, t⟩, nn, bound⟩ := exists_bounds (v := v) (m := m) x.has q <| (g.sup_le_iff (a := fun E => u * rk E - b * exc E Y)
    (b := fun n E => u * (W n).rk E - b * (W n).exc E (X n)) fun e => (e.tendsto_rk.const_mul u).sub ((e.tendsto_excess₂ x).const_mul b)).1 fun E f => by linarith [le E f]
  obtain ⟨D, d, fd, bd⟩ := G.gives.exists_best_at y
  have t₀ := G.to_layer (ι := ι) h Λ.to_bot a' a
  have t₁ := G.to_layer (ι := ι) h Λ.to_top a' a
  have f₀ := fin (ι := ι) W.fin_bot a' a
  have f₁ := fin (ι := ι) W.fin_top a' a
  rw [Lax.map_bot, bot_inf_eq, bot_sup_eq] at t₀; rw [Lax.map_top, top_inf_eq, sup_eq_left.2 (lo.trans hi)] at t₁
  have d' := (d.inf t₁).sup t₀
  rw [inf_eq_left.2 hi, sup_eq_left.2 lo] at d'
  have size := (e.tendsto p (l.trans l') (fun n j => (W n j).size_nonneg) Λ.tendsto_size).const_mul (u * Nat.card ι)
  have small := (e.tendsto p (l.trans l') (fun n j => (W n j).defect_nonneg v) (g.neutral.tendsto_defect v)).const_mul (Nat.card ι : ℝ)
  have key := le_of_tendsto_of_tendsto (((d'.tendsto_rk.const_mul u).sub ((((G.gives.tendsto_ht d fd bd).add
    (G.gives.tendsto_ht t₀ f₀ (G.best_layer (v := v) h W.fin_bot g.neutral.best_bot))).add (G.gives.tendsto_ht t₁ f₁ (G.best_layer (v := v) h W.fin_top g.neutral.best_top))).add
      ((G.gives.neutral.tendsto_defect (v, 0)).const_mul (2 * Nat.card ι : ℝ)))).sub ((d'.tendsto_excess₂ (G.to_layer h x a' a)).const_mul b))
    ((size.add small).add ((e.tendsto (p.trans l) l' nn t).sub (e.tendsto p (l.trans l') nn t))) <| fine.mono fun i r => by
      have k := (Stage.sum_le (M.stages N s i) fun j => M.descend (p := (v, 0)) (u := u)
        (m := fun k => if h i j k < a' then Nat.card ι * (u * (W i.1 j).size + (W i.1 j).defect v) else if h i j k < a then f i.1 j else 0)
        (r.room j) (has_mix W.has_bot i j) (has_mix W.has_top i j) (has_mix (h := h) (a' := a') (a := a) fx.1 i j) (fin_mix W.fin_bot i j) (fin_mix W.fin_top i j) (fin_mix fx i j)
        (mix_mono (fun n j => (W n j).bot_le_top) i j) q (fun k _ E o z lo hi => by
          unfold mix at lo hi ⊢; split_ifs at lo hi ⊢
          · obtain rfl := hi.antisymm lo
            rw [Piece.rk_top, excess_self₃]; linarith [z.le_ht v]
          · exact bound _ _ _ z o.on
          · obtain rfl := hi.antisymm lo
            simp) (((fd.inf f₁).sup f₀).piece i j) le_sup_right
        (sup_le inf_le_right (Spot.values_mono (has_mix W.has_bot i j) (has_mix W.has_top i j) fun k _ => mix_mono (fun n j => (W n j).bot_le_top) i j k))).trans_eq (r.sum_eq N _)
      refine le_trans (le_trans ?_ k) (le_of_eq ?_) <;> gather_sums
      · refine Stage.sum_le _ fun j => ?_
        linarith [(fd.piece i j).ht_sup_add_inf (f₁.piece i j) (v, 0), ((fd.inf f₁).piece i j).ht_sup_add_inf (f₀.piece i j) (v, 0),
          ((fd.sup f₁).piece i j).le_ht (v, 0), (((fd.inf f₁).inf f₀).piece i j).le_ht (v, 0)]
      · exact Stage.sum_congr _ fun j => by rw [mean_eq l i j _ _ _ (r.nonempty j)]; ring
  have z := rank (⊤ : K.Sub ι) p (l.trans l')
  rw [Lax.map_top, top_inf_eq, rk_top] at z
  simp only [G.sheaf.ht_of_neutral (Class.pow _ (neutral v _))] at key
  have key := mul_le_mul_of_nonneg_left key pos.le
  have : A * (u * Nat.card ι * (a' / A * 1) + Nat.card ι * (a' / A * 0) + (a / A * r - a' / A * r)) = u * (a' * Nat.card ι) + (a - a') * r := by field_simp; ring
  rw [this, ← z] at key
  nlinarith

end Level
end GaussianFoundations.Points.Construction.Flat.Master
