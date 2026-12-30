import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Values
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι κ : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] [Finite κ] {W : Stages c U I} {M : Master W} {s : M.Part} {A : ℝ} {𝒰 : Ultrafilter I}
  {i : M.Index I} {X Y : W.Family ι}

variable (M s i) in
structure Fine : Prop where
  nonempty (j) : (s i j).Nonempty
  room (j) : (M.spot i j).Room (s i j)

variable [c.spectrum.Growth]

theorem HasDegree.eventually_near (d : M.HasDegree s A) {δ : ℝ} (p : 0 < δ) : ∀ᶠ γ in M.𝒱, ∀ n m j, |(s (n, m, γ) j).card * (M.grid γ).ε - A| < δ :=
  let ⟨C, h⟩ := d
  (((Grid.tendsto_ε.comp M.thin).const_mul C).eventually_lt_const (by simpa)).mono fun _ l _ _ j => (h _ j).trans_lt l
theorem HasDegree.eventually_fine (d : M.HasDegree s A) (p : 0 < A) : ∀ᶠ m in atTop, ∀ᶠ γ in M.𝒱, ∀ n, M.Fine s (n, m, γ) := by
  filter_upwards [M.order.eventually_ge_atTop A, M.wide.eventually_ge_atTop A] with m a b
  filter_upwards [d.eventually_near p] with γ h n
  refine ⟨fun j => Finset.nonempty_iff_ne_empty.2 fun e => ?_, fun j => ?_⟩ <;> have := abs_lt.1 (h n m j)
  · simp [e] at this
  · dsimp only [Spot.Room]; linarith
theorem HasDegree.fine (d : M.HasDegree s A) (p : 0 < A) : ∀ᶠ i in M.ultra 𝒰, M.Fine s i :=
  M.eventually (.of_forall fun n => (d.eventually_fine p).mono fun _ h => h.mono fun _ h => h n)

variable (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N]

section
variable (M s)

theorem bot_eq (i j) : ((M.piece N s i j).bot : L.Sub ι) = M.Φ s W.bot i j := Spot.pow_Φ_lo
theorem top_eq (i j) : ((M.piece N s i j).top : L.Sub ι) = M.Φ s W.top i j := Spot.pow_Φ_hi

omit [c.spectrum.Growth] in
theorem has_spot (h : W.Has X) (i : M.Index I) (j) : (M.spot i j).Has (X i.1 j) := ⟨h.has .., h.on ..⟩

variable {E : ∀ i : M.Index I, (W i.1).J → ℕ → L.Sub ι}

theorem has_values (h : ∀ i j k, (M.spot i j).Has (E i j k)) : (M.stages N s).Has fun i j => (M.spot i j).values (s i j) (E i j) :=
  ⟨fun i j => ⟨Spot.sh_values (h i j), (M.bot_eq s N i j).trans_le (Spot.values_mono (fun _ => Spot.has_bot _) (h i j) fun k _ => (h i j k).bot_le),
      (Spot.values_mono (h i j) (fun _ => Spot.has_top _) fun k _ => (h i j k).le_top).trans (M.top_eq s N i j).ge⟩,
    fun i j => Spot.on_values (h i j) Set.subset_union_left ((M.subset _).trans Set.subset_union_right) (On.mono (M.on _) fun _ h => .inr h.1)⟩

theorem fin_values (h : ∀ i j k, (M.spot i j).Has (E i j k)) (f : ∀ i j k, (W i.1 j).Fin (E i j k)) :
    (M.stages N s).Fin fun i j => (M.spot i j).values (s i j) (E i j) :=
  ⟨M.has_values s N h, fun i j p => by simp only [Spot.testMap_eq_update]; exact Spot.fin_values (h i j) (fun k => (f i j k).fin p.1) _⟩

theorem has_Φ (h : W.Has X) : (M.stages N s).Has (M.Φ s X) := M.has_values s N fun i j _ => M.has_spot h i j
theorem fin_Φ (h : W.Fin X) : (M.stages N s).Fin (M.Φ s X) := M.fin_values s N (fun i j _ => M.has_spot h.1 i j) fun _ _ _ => h.piece ..

end

section
variable {j : (W i.1).J} {E E' : ℕ → L.Sub ι} (r : (M.spot i j).Room (s i j)) (h : ∀ k, (M.spot i j).Has (E k))
include r h

theorem piece_rk : (M.piece N s i j).rk ((M.spot i j).values (s i j) E) = (M.spot i j).unit * ∑ k ∈ s i j, (W i.1 j).rk (E k) := by
  rw [Piece.rk, bot_eq]; exact sub_eq_of_eq_add' (Spot.rk_values h r)

variable (b : ∀ k, (W i.1 j).Fin (E k))
include b

theorem piece_ht (p) : (M.piece N s i j).ht p ((M.spot i j).values (s i j) E) = (M.spot i j).unit * ∑ k ∈ s i j, (W i.1 j).ht p.1 (E k) := by
  have := Spot.deg_values (fun _ => (M.spot i j).has_bot) h (fun k => (W i.1 j).fin_bot.isSubbundlePair_of_fin (b k) (h k).bot_le p.1) r (p.2 - (M.round i.1 j).kappaMap M.x p.1)
  rw [Piece.ht, piece_rk N r h, bot_eq]
  simp only [Piece.ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Spot.testMap_eq_update, Form.comap_apply, ShiftEquivariantMap.fst_apply] at this ⊢
  linear_combination -this

variable (h' : ∀ k, (M.spot i j).Has (E' k)) (b' : ∀ k, (W i.1 j).Fin (E' k)) (l : ∀ k, E k ≤ E' k)
include h' b' l

theorem piece_h0 (p t) : (M.piece N s i j).h0 p ((M.spot i j).values (s i j) E) ((M.spot i j).values (s i j) E') t =
    (M.spot i j).unit * ∑ k ∈ s i j, (W i.1 j).h0 p.1 (E k) (E' k) t := by
  simp only [Piece.h0, Spot.testMap_eq_update]; exact Spot.h0_values h h' (fun k => (b k).isSubbundlePair_of_fin (b' k) (l k) p.1) r ..

theorem piece_h1 (p t) : (M.piece N s i j).h1 p ((M.spot i j).values (s i j) E) ((M.spot i j).values (s i j) E') t =
    (M.spot i j).unit * ∑ k ∈ s i j, (W i.1 j).h1 p.1 (E k) (E' k) t := by
  simp only [Piece.h1, Spot.testMap_eq_update]; exact Spot.h1_values h h' (fun k => (b k).isSubbundlePair_of_fin (b' k) (l k) p.1) r ..

end

namespace Fine
variable (f : M.Fine s i) (p : U × N) (t : ℝ)
include f

theorem sum_eq (g : (W i.1).J → ℝ) : (M.stages N s i).sum (fun j => (M.spot i j).unit * g j) = (W i.1).sum fun j => g j / (s i j).card :=
  Finset.sum_congr rfl fun j _ => by
    have := (f.nonempty j).card_pos; have := (M.F i.2.1).width_pos; have := (M.good i.2.2).pos
    dsimp only [Spot.unit]; field_simp

section
variable {E E' : (W i.1).J → ℕ → L.Sub ι} (h : ∀ j k, (M.spot i j).Has (E j k)) (h' : ∀ j k, (M.spot i j).Has (E' j k))
include h

theorem rk_values : (M.stages N s i).rk (fun j => (M.spot i j).values (s i j) (E j)) =
    (W i.1).sum fun j => (∑ k ∈ s i j, (W i.1 j).rk (E j k)) / (s i j).card :=
  (Stage.sum_congr (M.stages N s i) fun j => piece_rk N (f.room j) (h j)).trans (f.sum_eq N _)

theorem ht_values (b : ∀ j k, (W i.1 j).Fin (E j k)) : (M.stages N s i).ht p (fun j => (M.spot i j).values (s i j) (E j)) =
    (W i.1).sum fun j => (∑ k ∈ s i j, (W i.1 j).ht p.1 (E j k)) / (s i j).card :=
  (Stage.sum_congr (M.stages N s i) fun j => piece_ht N (f.room j) (h j) (b j) p).trans (f.sum_eq N _)

include h'

theorem stage_excess_values_eq_sum : (M.stages N s i).exc (fun j => (M.spot i j).values (s i j) (E j)) (fun j => (M.spot i j).values (s i j) (E' j)) =
    (W i.1).sum fun j => (∑ k ∈ s i j, exc (E j k) (E' j k)) / (s i j).card :=
  (Stage.sum_congr (M.stages N s i) fun j => Spot.excess_values_eq_unit_mul_sum (h j) (h' j) (f.room j)).trans (f.sum_eq N _)

variable (b : ∀ j k, (W i.1 j).Fin (E j k)) (b' : ∀ j k, (W i.1 j).Fin (E' j k)) (l : ∀ j k, E j k ≤ E' j k)
include b b' l

theorem h0_values : (M.stages N s i).h0 p (fun j => (M.spot i j).values (s i j) (E j)) (fun j => (M.spot i j).values (s i j) (E' j)) t =
    (W i.1).sum fun j => (∑ k ∈ s i j, (W i.1 j).h0 p.1 (E j k) (E' j k) t) / (s i j).card :=
  (Stage.sum_congr (M.stages N s i) fun j => piece_h0 N (f.room j) (h j) (b j) (h' j) (b' j) (l j) p t).trans (f.sum_eq N _)

theorem h1_values : (M.stages N s i).h1 p (fun j => (M.spot i j).values (s i j) (E j)) (fun j => (M.spot i j).values (s i j) (E' j)) t =
    (W i.1).sum fun j => (∑ k ∈ s i j, (W i.1 j).h1 p.1 (E j k) (E' j k) t) / (s i j).card :=
  (Stage.sum_congr (M.stages N s i) fun j => piece_h1 N (f.room j) (h j) (b j) (h' j) (b' j) (l j) p t).trans (f.sum_eq N _)

end

theorem price_slopeTail_values_eq_average {E : (W i.1).J → ℕ → L.Sub ι} (h : ∀ j k, (M.spot i j).Has (E j k)) (b : ∀ j k, (W i.1 j).Fin (E j k)) :
    (M.stages N s i).price p (fun j => (M.spot i j).values (s i j) (E j)) t =
      (W i.1).sum fun j => (∑ k ∈ s i j, (W i.1 j).price p.1 (E j k) t) / (s i j).card := by
  refine (Stage.sum_congr _ fun j => ?_).trans (f.sum_eq N _)
  simp only [Piece.price, bot_eq, top_eq, Finset.sum_add_distrib, mul_add]
  exact congrArg₂ _ (piece_h0 N (f.room j) (h j) (b j) (fun _ => Spot.has_top _) (fun _ => Piece.fin_top _) (fun k => (h j k).le_top) ..)
    (piece_h1 N (f.room j) (fun _ => Spot.has_bot _) (fun _ => Piece.fin_bot _) (h j) (b j) (fun k => (h j k).bot_le) ..)

omit [c.spectrum.Growth] in
private theorem mean (g : (W i.1).J → ℝ) : (W i.1).sum (fun j => (∑ _ ∈ s i j, g j) / (s i j).card) = (W i.1).sum g :=
  Stage.sum_congr _ fun j => by simp [(f.nonempty j).ne_empty]

theorem rk_Φ (h : W.Has X) : (M.stages N s i).rk (M.Φ s X i) = (W i.1).rk (X i.1) := (f.rk_values N fun j _ => M.has_spot h i j).trans (f.mean _)
theorem size_eq : (M.stages N s i).size = (W i.1).size := by
  have := f.rk_Φ N (W.has_top (ι := Unit))
  rw [← funext (M.top_eq s N i)] at this
  simpa using ((M.stages N s i).rk_top.symm.trans this).trans (W i.1).rk_top
theorem excess_Phi (h : W.Has X) (h' : W.Has Y) : (M.stages N s i).exc (M.Φ s X i) (M.Φ s Y i) = (W i.1).exc (X i.1) (Y i.1) :=
  (f.stage_excess_values_eq_sum N (fun j _ => M.has_spot h i j) fun j _ => M.has_spot h' i j).trans (f.mean _)
theorem dist_Φ (h : W.Has X) (h' : W.Has Y) : (M.stages N s i).dist (M.Φ s X i) (M.Φ s Y i) = (W i.1).dist (X i.1) (Y i.1) := by
  rw [Stage.dist_eq, Stage.dist_eq, f.excess_Phi N h h', f.excess_Phi N h' h]
theorem ht_Φ (h : W.Fin X) : (M.stages N s i).ht p (M.Φ s X i) = (W i.1).ht p.1 (X i.1) :=
  (f.ht_values N p (fun j _ => M.has_spot h.1 i j) fun j _ => h.piece _ j).trans (f.mean _)
theorem h0_Φ (h : W.Fin X) (h' : W.Fin Y) (l : X ≤ Y) : (M.stages N s i).h0 p (M.Φ s X i) (M.Φ s Y i) t = (W i.1).h0 p.1 (X i.1) (Y i.1) t :=
  (f.h0_values N p t (fun j _ => M.has_spot h.1 i j) (fun j _ => M.has_spot h'.1 i j) (fun j _ => h.piece _ j) (fun j _ => h'.piece _ j) fun j _ => l _ j).trans (f.mean _)
theorem h1_Φ (h : W.Fin X) (h' : W.Fin Y) (l : X ≤ Y) : (M.stages N s i).h1 p (M.Φ s X i) (M.Φ s Y i) t = (W i.1).h1 p.1 (X i.1) (Y i.1) t :=
  (f.h1_values N p t (fun j _ => M.has_spot h.1 i j) (fun j _ => M.has_spot h'.1 i j) (fun j _ => h.piece _ j) (fun j _ => h'.piece _ j) fun j _ => l _ j).trans (f.mean _)
theorem price_slopeTail_Phi (h : W.Fin X) : (M.stages N s i).price p (M.Φ s X i) t = (W i.1).price p.1 (X i.1) t :=
  (f.price_slopeTail_values_eq_average N p t (fun j _ => M.has_spot h.1 i j) fun j _ => h.piece _ j).trans (f.mean _)
theorem defect_eq : (M.stages N s i).defect p = (W i.1).defect p.1 := by
  have l : W.Fin fun n j => (W n j).lo := .of (fun n j => (W n j).fin_lo) W.on_lo
  have u : W.Fin fun n j => (W n j).hi := .of (fun n j => (W n j).fin_hi) W.on_hi
  rw [Stage.defect, Stage.defect, Stage.sum_add, Stage.sum_add]
  have a := f.h0_Φ N p 0 l u fun n j => (W n j).lo_le_hi
  have b := f.h1_Φ N p 0 l u fun n j => (W n j).lo_le_hi
  exact congrArg₂ (· + ·) a b

end Fine

theorem HasDegree.best_Φ (d : M.HasDegree s A) (pos : 0 < A) (h : W.Fin X) {p : U × N} (b : W.Best 𝒰 X p.1) : (M.stages N s).Best (M.ultra 𝒰) (M.Φ s X) p :=
  fun ε e => (b ε e).imp fun t k => ((d.fine pos).and (M.tendsto_fst.eventually k)).mono fun _ f => (f.1.price_slopeTail_Phi N p t h).trans_le f.2

theorem HasDegree.tendsto_size (d : M.HasDegree s A) (pos : 0 < A) (h : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)) :
    Tendsto (fun i => (M.stages N s i).size) (M.ultra 𝒰 : Filter (M.Index I)) (𝓝 1) :=
  (h.comp M.tendsto_fst).congr' ((d.fine pos).mono fun _ f => (f.size_eq N).symm)

end GaussianFoundations.Points.Construction.Flat.Master
