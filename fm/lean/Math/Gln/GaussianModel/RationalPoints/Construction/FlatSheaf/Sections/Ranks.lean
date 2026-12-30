import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PieceSections
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Functor

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {A a η : ℝ}

namespace Spot
variable (σ : Spot c U) (s : Finset ℕ) (E : L.Sub ι) {X : L.Sub ι}

theorem rk_induce : rk (σ.induce s E) - rk (σ.Φ s (σ.P.bot : L.Sub ι)) = rk (E ⊓ σ.Φ s σ.P.top) - rk (E ⊓ σ.Φ s σ.P.bot) := by
  have h := rk_sup_add_inf (E ⊓ σ.Φ s σ.P.top) (σ.Φ s σ.P.bot)
  have l : σ.Φ s (σ.P.bot : L.Sub ι) ≤ σ.Φ s σ.P.top := Φ_mono σ.has_bot σ.has_top σ.P.bot_le_top
  rw [inf_assoc, inf_eq_right.2 l] at h
  unfold induce; linarith

variable {σ} in
theorem Has.induce_inf (h : σ.Has X) : σ.induce s E ⊓ σ.Φ s X = σ.induce s (E ⊓ σ.Φ s X) := by
  rw [induce, sup_comm, sup_inf_assoc_of_le _ (Φ_mono σ.has_bot h h.bot_le), inf_right_comm, sup_comm, induce]

end Spot

namespace Master
variable [FiniteDimensional ℝ U] {W : Stages c U I} (M : Master W) {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {s : M.Part} {𝒰 : Ultrafilter I} {X : W.Family ι}

def Below (f : ∀ i : M.Index I, (W i.1).J → ℝ) (g : ∀ n, (W n).J → ℝ) : Prop :=
  ∀ n j, ∀ η > 0, ∀ᶠ m in atTop, ∀ᶠ γ in M.𝒱, 2 * (M.F m).width * f (n, m, γ) j ≤ g n j + η

theorem eventually_width (n) (j : (W n).J) (a : ℝ) : ∀ᶠ m in atTop, ∀ γ, (M.spot (n, m, γ) j).width a ≤ M.w m :=
  (M.wide.eventually_ge_atTop (a - (W n j).form M.x + (W n j).vars.ν ((W n j).vars.lift ((W n j).probe M.x)))).mono fun m l γ => by
    simp only [Spot.width]; linarith

variable (N s) in
theorem has_induce {E : ∀ i : M.Index I, (W i.1).J → L.Sub ι} (h : ∀ i j, (M.spot i j).vars.SubsheafClass (E i j)) (o : ∀ i j, On (W.sites ∪ M.sites) (E i j)) :
    (M.stages N s).Has fun i j => (M.spot i j).induce (s i j) (E i j) := by
  have e (i j) : (M.spot i j).induce (s i j) (E i j) = E i j ⊓ (M.piece N s i j).top ⊔ (M.piece N s i j).bot := by rw [M.top_eq, M.bot_eq]; rfl
  simp only [e]; exact (M.stages N s).has_induced h o

theorem sh_H (h : W.Fin X) (a i j) : (M.spot i j).vars.SubsheafClass ((M.spot i j).H a (X i.1 j)) := (M.has_spot h.toHas i j).sh_H (h.fin ..) a

theorem on_H (h : W.Has X) (a i j) : On (W.sites ∪ M.sites) ((M.spot i j).H a (X i.1 j)) :=
  (M.has_spot h i j).on_H Set.subset_union_left ((M.subset _).trans Set.subset_union_right) (On.mono (M.on _) fun _ h => .inr h.1)

variable (N s) in
theorem has_Ψ (h : W.Fin X) (a) : (M.stages N s).Has (M.Ψ s a X) := M.has_induce N s (M.sh_H h a) (M.on_H h.toHas a)

variable {M}

namespace HasDegree
variable (d : M.HasDegree s A)
include d

theorem tendsto_degree (n m) (j : (W n).J) : Tendsto (fun γ => (s (n, m, γ) j).card * (M.grid γ).ε) M.𝒱 (𝓝 A) :=
  Metric.tendsto_nhds.2 fun _ p => (d.eventually_near p).mono fun _ h => h n m j

theorem le_of_below (pos : 0 < A) {f g r r'} (h : M.Below f g) (t : Tendsto (fun i => (M.stages N s i).sum (f i)) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 r))
    (t' : Tendsto (fun n => (W n).sum (g n)) 𝒰 (𝓝 r')) : A * r ≤ r' := by
  refine le_of_forall_pos_le_add fun η p => le_of_tendsto_of_tendsto (t.const_mul A) ((t'.comp M.tendsto_fst).add_const η) (M.eventually (.of_forall fun n => ?_))
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (∑ j, (W n).weight j)
  filter_upwards [eventually_all.2 fun j => h n j δ q] with m e
  have lim := tendsto_finsetSum .univ fun j _ => (tendsto_const_nhds (x := A * ((W n).weight j * (g n j + δ)))).div (d.tendsto_degree n m j) pos.ne'
  filter_upwards [eventually_all.2 e, lim.eventually_le_const (u := (W n).sum (g n) + η) (by
    simp only [mul_div_cancel_left₀ _ pos.ne']; simpa [Stage.sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul] using l)] with γ e k
  refine le_trans ((Finset.mul_sum ..).trans_le (Finset.sum_le_sum fun j _ => ?_)) k
  have := (W n).nonneg j; have := (M.good γ).pos
  grw [Pi.div_apply, ← e j]; apply le_of_eq; dsimp only; ring

theorem eventually_width_mul_excess_le (h : W.Has X) (n m j) (p : 0 < η) :
    ∀ᶠ γ in M.𝒱, (M.F m).width * exc ((M.spot (n, m, γ) j).sec (X n j)) (M.Φ s X (n, m, γ) j) ≤ η := by
  have h₀ := M.has_spot h (n, m, (nonempty_of_neBot (M.𝒱 : Filter M.Γ)).some) j
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p ((M.F m).width * (A + 1))
  filter_upwards [M.thin.eventually (h₀.val_movingSubsheaf_eq_translate.and (Grid.exc_sections_grid_le h₀.off_movingSubsheaf q)), (d.tendsto_degree n m j).eventually_le_const (lt_add_one A)] with γ ⟨v, e⟩ k
  have h := M.has_spot h (n, m, γ) j
  have (t : Finset ℕ) : exc ((M.spot (n, m, γ) j).sec (X n j)) ((M.spot (n, m, γ) j).Φ t (X n j)) ≤ t.card * (M.grid γ).ε * δ := by
    rw [Spot.Φ, Spot.values_eq fun _ => h]
    induction t using Finset.induction with
    | empty => simp [excess_eq_zero₂.2 h.sec_le]
    | insert k t o ih =>
      have e := e k
      rw [v] at e
      rw [Finset.inf_insert, inf_left_comm, Finset.card_insert_of_notMem o]
      exact (excess_inf_le₂ ..).trans ((add_le_add ((excess_mono₃ inf_le_left le_rfl).trans e) ih).trans_eq (by push_cast; ring))
  have w := (M.F m).width_pos
  grw [this, k]; linarith

variable (free : ∀ i j, (M.spot i j).Free (s i j) a) (h : W.Fin X)
include free h

theorem eventually_rk (n m j) (p : 0 < η) : ∀ᶠ γ in M.𝒱, let σ := M.spot (n, m, γ) j
    (M.F m).width * rk (σ.H a σ.P.top ⊓ M.Φ s X (n, m, γ) j) ≤ h0 ⊥ (σ.movingSubsheaf (X n j)) (σ.width a) + (W n j).h0 M.x (X n j) (W n j).top (a - A) / 2 + η := by
  let σ := M.spot (n, m, (nonempty_of_neBot (M.𝒱 : Filter M.Γ)).some) j
  have h₀ : σ.Has (X n j) := M.has_spot h.toHas (n, m, _) j
  have q := h₀.subquotient_movingSubsheaf_top (h.fin ..)
  have t := (Grid.tendsto_ε.comp M.thin).const_add (σ.width a)
  have lim := (((Rules.continuous_h0' (σ.movingSubsheaf (X n j))).tendsto _).comp t).add (((continuous_h0 q).tendsto _).comp (t.sub (d.tendsto_degree n m j)))
  rw [add_zero, show σ.width a - A = σ.width (a - A) by unfold Spot.width; ring] at lim
  filter_upwards [M.thin.eventually (h₀.val_movingSubsheaf_eq_translate.and (Grid.rk_le h₀.off_movingSubsheaf σ.has_top.off_movingSubsheaf q (A + 1) (half_pos p))),
    (d.tendsto_degree n m j).eventually_le_const (lt_add_one A), lim.eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with γ ⟨v, e⟩ k l
  intro τ
  have ε := (M.good γ).pos
  have lt {k : ℕ} (l : k ∈ Finset.range ⌊(M.w m - σ.width a) / (M.grid γ).ε⌋₊) : (k + 1) * (M.grid γ).ε ≤ M.w m - σ.width a :=
    (le_div_iff₀ ε).1 (mod_cast (Nat.le_floor_iff' k.succ_ne_zero).1 (Finset.mem_range.1 l))
  have e := e (s (n, m, γ) j) ((Finset.range ⌊(M.w m - σ.width a) / (M.grid γ).ε⌋₊).image (2 * · + 1))
    (Finset.disjoint_right.2 (Finset.forall_mem_image.2 fun k l o => by linarith [(lt l).trans (free (n, m, γ) j k o)])) k _ (M.w_lt m).le
  rw [Finset.card_image_of_injective _ (fun _ _ => by simp), Finset.card_range] at e
  have f := (div_lt_iff₀ ε).1 (Nat.lt_floor_add_one ((M.w m - σ.width a) / (M.grid γ).ε))
  refine le_trans (le_trans (mul_le_mul_of_nonneg_left (rk_mono ?_) (M.F m).width_pos.le) e) ?_
  · rw [Master.Φ, Spot.Φ, Spot.values_eq fun _ => M.has_spot h.toHas (n, m, γ) j]; simp only [v]
    refine fun x k => ⟨⟨k.1.1.1, mem_pow.2 fun i => ⟨mem_finsetInf.2 (Finset.forall_mem_image.2 fun _ l => ?_), mem_pow.1 k.1.1.2 i⟩⟩, k.2.2⟩
    exact τ.van_le_J (lt l) (mem_pow.1 k.1.2 i)
  · have b := h₀.two_mul_h0_movingSubsheaf_top_le (h.fin ..) (a - A)
    refine (add_le_add_left (le_trans (add_le_add (Rules.h0_bot_mono le_rfl ?_) (h0_mono q ?_)) l) _).trans ?_
    · dsimp only [Function.comp]; linarith
    · dsimp only [Function.comp]; linarith
    · change _ ≤ h0 ⊥ (σ.movingSubsheaf (X n j)) (σ.width a) + σ.P.h0 σ.x (X n j) σ.P.top (a - A) / 2 + η
      linarith

theorem below_inf : M.Below (fun i j => (M.piece N s i j).rk (M.Ψ s a W.top i j ⊓ M.Φ s X i j))
    fun n j => (W n j).h0 M.x (W n j).bot (X n j) a + (W n j).h0 M.x (X n j) (W n j).top (a - A) := fun n j η p => by
  filter_upwards [M.eventually_width n j a] with m l
  filter_upwards [d.eventually_rk free h n m j (half_pos (half_pos p)), d.eventually_width_mul_excess_le (W.has_bot (ι := ι)) n m j (half_pos (half_pos p))] with γ r e
  have k := M.has_spot h.toHas (n, m, γ) j
  have b := (M.spot (n, m, γ) j).has_bot (ι := ι)
  have w := (M.F m).width_pos
  have t := (M.spot (n, m, γ) j).has_top (ι := ι)
  rw [Piece.rk, M.bot_eq, Master.Ψ, Spot.Ψ, k.induce_inf, Spot.rk_induce, inf_assoc _ (M.Φ ..), inf_assoc _ (M.Φ ..),
    inf_eq_left.2 (Spot.Φ_mono k t k.le_top), inf_eq_right.2 (Spot.Φ_mono b k k.bot_le)]
  grw [← excess_mono₃ (inf_le_left (b := ((M.spot (n, m, γ) j).van a).pow ι)) le_rfl, excess_eq_rank_sub_rank_inf₂,
    rk_mono (inf_le_inf_right (M.Φ s W.bot (n, m, γ) j) (b.H_mono t b.le_top a))] at e
  linarith [b.rk_H (l γ), (k.h0_movingSubsheaf_bounds (h.fin ..) a).2]

theorem below_Ψ : M.Below (fun i j => -(M.piece N s i j).rk (M.Ψ s a X i j))
    fun n j => (W n j).h0 M.x (W n j).bot ((W n j).top : L.Sub ι) (a - A) - (W n j).h0 M.x (W n j).bot (X n j) a := fun n j η p => by
  have p := half_pos (half_pos (half_pos p))
  have z : Tendsto (fun m => (W n j).vars.h1 ((W n j).probe M.x) ⊥ ((W n j).bot : L.Sub ι) (a - (W n j).form M.x + (M.pole m).order)) atTop (𝓝 0) := by
    simp only [Vars.h1, PHom.map_bot]
    exact (tendsto_h1 (isSubbundlePair_bot ((W n j).fin_bot.fin M.x).2.2)).comp (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ M.order))
  filter_upwards [M.eventually_width n j a, z.eventually_le_const p] with m l z
  filter_upwards [d.eventually_rk free (W.fin_bot (ι := ι)) n m j p, d.eventually_width_mul_excess_le h.toHas n m j p] with γ r e
  have k := M.has_spot h.toHas (n, m, γ) j
  have t := (M.spot (n, m, γ) j).has_top (ι := ι)
  have w := (M.F m).width_pos
  rw [Piece.rk, M.bot_eq, Master.Ψ, Spot.Ψ, Spot.rk_induce]
  grw [← excess_mono₃ (inf_le_left (b := ((M.spot (n, m, γ) j).van a).pow ι)) (Spot.Φ_mono k t k.le_top), excess_eq_rank_sub_rank_inf₂] at e
  dsimp only at r
  grw [← rk_mono (inf_le_inf_right _ (k.H_mono t k.le_top a))] at r
  linarith [k.rk_H (l γ), (k.h0_movingSubsheaf_bounds (h.fin ..) a).1]

end HasDegree
end Master
end GaussianFoundations.Points.Construction.Flat
