import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {I ι κ : Type} [Finite ι] [Finite κ]

section
variable (v : L.Place) (a : ℝ) (f : Mat ι κ) (X X' Y Y' : L.Sub ι)

theorem rkAt_eq {X : L.Sub ι} (b : Bdl X) : rkAt v a f X = Nat.card κ - tail ((Sheaf.sheaf X).map f) v a := by rw [rkAt, tailOf_eq f b]
@[simp] theorem rkAt_nonneg : 0 ≤ rkAt v a f X := sub_nonneg.2 (tailOf_le_card ..)
theorem rkAt_le_card : rkAt v a f X ≤ Nat.card κ := sub_le_self _ (tailOf_nonneg ..)
theorem rkAt_le_rk : rkAt v a f X ≤ rk (X.map f) := sub_le_comm.1 (le_tailOf ..)
theorem rk_val_le_rkAt : rk ((val v X).map f) ≤ rkAt v a f X := le_sub_comm.1 (tailOf_le_val ..)
theorem rkAt_le_add_excess : rkAt v a f X ≤ rkAt v a f X' + exc X X' := by unfold rkAt; linarith [tailOf_le f X' X v a]
theorem monotone_rkAt : Monotone (rkAt v · f X) := fun _ _ h => sub_le_sub_left (antitone_tailOf f X v h) _

@[gcongr] theorem rkAt_mono {a b : ℝ} {X X' : L.Sub ι} (h : a ≤ b) (l : X ≤ X') : rkAt v a f X ≤ rkAt v b f X' :=
  (monotone_rkAt v f X h).trans (by simpa [excess_eq_zero₂.2 l] using rkAt_le_add_excess v b f X X')

theorem abs_rkAt_sub_le : |rkAt v a f X - rkAt v a f X'| ≤ dist X X' := by
  simpa [rkAt, abs_sub_comm] using abs_tailOf_sub_le f X X' v a

@[fun_prop] theorem continuous_rkAt : Continuous (rkAt v a f) := continuous_const.sub (continuous_tailOf f v a)

@[fun_prop] theorem _root_.Measurable.rkAt {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => rkAt (v x) (a x) f X := by unfold Remote.rkAt; fun_prop

theorem ae_rkAt_zero : ∀ᵐ v : L.Place, rkAt v 0 f X = rk ((val v X).map f) := (ae_tailOf_zero f X).mono fun v h => by simp [rkAt, h]

theorem rkAt_neutral {X : L.Sub ι} (n : Neutral X) : rkAt v a f X = rk (X.map f) :=
  (rkAt_le_rk ..).antisymm (by simpa [← val_map v f n] using rk_val_le_rkAt v a f X)

@[simp] theorem rkAt_perm (g) : rkAt v a f (perm g X) = rkAt v a f X := by
  refine congrFun (Continuous.ext_on Degrees.dense (f := fun X : L.Sub ι => rkAt v a f (perm g X)) (by fun_prop) (continuous_rkAt v a f) fun X b => ?_) X
  simp only [rkAt_eq v a f b, rkAt_eq v a f (Invariant.bdl_perm g b)]
  rw [← tail_move g ((Sheaf.sheaf X).map f), Hom.map_map, Sheaf.move_sheaf]

theorem rk_le_meetAt : rk (X ⊓ Y) ≤ meetAt v a X Y := by
  have := rkAt_le_rk v a (.fst + .snd) (X.prod Y)
  rw [← Lin.Sub.sup_eq_map] at this; unfold meetAt; linarith [rk_sup_add_inf X Y]

theorem meetAt_le_rk_val : meetAt v a X Y ≤ rk (val v X ⊓ val v Y) := by
  have := rk_val_le_rkAt v a (.fst + .snd) (X.prod Y)
  rw [Lax.map_prod, ← Lin.Sub.sup_eq_map] at this; unfold meetAt; linarith [rk_sup_add_inf (val v X) (val v Y), (val v).rk_eq X, (val v).rk_eq Y]

@[simp] theorem meetAt_nonneg : 0 ≤ meetAt v a X Y := (rk_nonneg _).trans (rk_le_meetAt ..)
theorem meetAt_le_left : meetAt v a X Y ≤ rk X := (meetAt_le_rk_val ..).trans ((rk_mono inf_le_left).trans_eq ((val v).rk_eq X))
theorem meetAt_le_right : meetAt v a X Y ≤ rk Y := (meetAt_le_rk_val ..).trans ((rk_mono inf_le_right).trans_eq ((val v).rk_eq Y))
theorem meetAt_le_card : meetAt v a X Y ≤ Nat.card ι := (meetAt_le_left ..).trans (rk_le_card X)
theorem antitone_meetAt : Antitone (meetAt v · X Y) := fun _ _ h => sub_le_sub_left (monotone_rkAt v _ _ h) _

theorem meetAt_le_add_excess : meetAt v a X Y ≤ meetAt v a X' Y' + exc X X' + exc Y Y' := by
  have e : X'.prod Y' ⊓ X.prod Y = (X' ⊓ X).prod (Y' ⊓ Y) := by ext; simp; tauto
  have := rkAt_le_add_excess v a (.fst + .snd) (X'.prod Y') (X.prod Y)
  simp only [excess_eq_rank_sub_rank_inf₂, e, rk_prod, meetAt, inf_comm X', inf_comm Y'] at *; linarith

@[gcongr] theorem meetAt_mono {a b : ℝ} {X X' Y Y' : L.Sub ι} (h : b ≤ a) (x : X ≤ X') (y : Y ≤ Y') : meetAt v a X Y ≤ meetAt v b X' Y' :=
  (antitone_meetAt v X Y h).trans (by simpa [excess_eq_zero₂.2 x, excess_eq_zero₂.2 y] using meetAt_le_add_excess v b X X' Y Y')

theorem abs_meetAt_sub_le : |meetAt v a X Y - meetAt v a X' Y'| ≤ dist X X' + dist Y Y' := by
  have := meetAt_le_add_excess v a X X' Y Y'; have := meetAt_le_add_excess v a X' X Y' Y
  rw [abs_le, dist_eq_excess_add_excess, dist_eq_excess_add_excess]; constructor <;> linarith [exc_nonneg X X', exc_nonneg X' X, exc_nonneg Y Y', exc_nonneg Y' Y]

@[fun_prop] theorem _root_.Continuous.meetAt {α : Type*} [TopologicalSpace α] {X Y : α → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => meetAt v a (X t) (Y t) := by unfold Remote.meetAt Lin.Sub.prod; fun_prop

@[fun_prop] theorem _root_.Measurable.meetAt {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => meetAt (v x) (a x) X Y := by unfold Remote.meetAt; fun_prop

@[simp] theorem meetAt_perm (g) : meetAt v a (perm g X) (perm g Y) = meetAt v a X Y := by simp only [meetAt, ← Lax.map_prod, rkAt_perm, Emb.rk_eq]
end

variable {𝒱 : Ultrafilter I} {v : I → L.Place} {a b : I → ℝ} {l : Filter ℝ} {c h : ℝ} {f : Mat ι κ} {X Y : I → L.Sub ι}

theorem tendsto_limUnder_of_mem {u : I → ℝ} {s t : ℝ} (m : ∀ i, u i ∈ Set.Icc s t) : Tendsto u 𝒱 (𝓝 (limUnder 𝒱 u)) := by
  obtain ⟨x, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒱.map u) (univ_mem' (f := (𝒱 : Filter I)) m)
  exact tendsto_nhds_limUnder ⟨x, h⟩

variable (𝒱 v a f X) in
theorem tendsto_limUnder_rkAt : Tendsto (fun i => rkAt (v i) (a i) f (X i)) 𝒱 (𝓝 (limUnder 𝒱 fun i => rkAt (v i) (a i) f (X i))) :=
  tendsto_limUnder_of_mem fun _ => ⟨rkAt_nonneg .., rkAt_le_card ..⟩

namespace IsReduction
variable [Sited Ω] {red : Point (FieldUltrapower 𝒱 L) Ω} (r : IsReduction v a l red) [HasLim X] [HasLim Y]
include r

variable (f X) in
theorem tendsto_rkAt : Tendsto (fun p : ℝ × I => rkAt (v p.2) (p.1 * a p.2) f (X p.2)) (l.curry 𝒱) (𝓝 (rk ((red (ulim 𝒱 X)).map f))) :=
  tendsto_nhds.2 fun _ o m => ((r f X).eventually (o.mem_nhds m)).mono fun _ m => (tendsto_limUnder_rkAt ..).eventually (o.mem_nhds m)

variable (X Y) in
theorem tendsto_meetAt :
    Tendsto (fun p : ℝ × I => meetAt (v p.2) (p.1 * a p.2) (X p.2) (Y p.2)) (l.curry 𝒱) (𝓝 (rk (red (ulim 𝒱 X) ⊓ red (ulim 𝒱 Y)))) := by
  have s : Tendsto Prod.snd (l.curry (𝒱 : Filter I)) 𝒱 := tendsto_snd.mono_left curry_le_prod
  have := (((tendsto_rk_ultralimit 𝒱 X).add (tendsto_rk_ultralimit 𝒱 Y)).comp s).sub (r.tendsto_rkAt (.fst + .snd) fun i => (X i).prod (Y i))
  rwa [ultralimit_prod₂, Lax.map_prod, ← Lin.Sub.sup_eq_map, ← red.rk_eq (ulim 𝒱 X), ← red.rk_eq (ulim 𝒱 Y), ← rk_sup_add_inf, add_sub_cancel_left] at this

theorem lt_rkAt (k : c < rk ((red (ulim 𝒱 X)).map f)) : ∀ᶠ h in l, ∀ᶠ i in 𝒱, c < rkAt (v i) (h * a i) f (X i) :=
  (r.tendsto_rkAt f X).eventually_const_lt k
theorem rkAt_lt (k : rk ((red (ulim 𝒱 X)).map f) < c) : ∀ᶠ h in l, ∀ᶠ i in 𝒱, rkAt (v i) (h * a i) f (X i) < c :=
  (r.tendsto_rkAt f X).eventually_lt_const k
theorem lt_meetAt (k : c < rk (red (ulim 𝒱 X) ⊓ red (ulim 𝒱 Y))) : ∀ᶠ h in l, ∀ᶠ i in 𝒱, c < meetAt (v i) (h * a i) (X i) (Y i) :=
  (r.tendsto_meetAt X Y).eventually_const_lt k
theorem meetAt_lt (k : rk (red (ulim 𝒱 X) ⊓ red (ulim 𝒱 Y)) < c) : ∀ᶠ h in l, ∀ᶠ i in 𝒱, meetAt (v i) (h * a i) (X i) (Y i) < c :=
  (r.tendsto_meetAt X Y).eventually_lt_const k

theorem le_rk_map (k : ∃ᶠ h in l, ∀ᶠ i in 𝒱, c ≤ rkAt (v i) (h * a i) f (X i)) : c ≤ rk ((red (ulim 𝒱 X)).map f) :=
  ge_of_tendsto_of_frequently (r.tendsto_rkAt f X) ((frequently_curry_iff _).2 (k.mono fun _ k => k.frequently))
theorem rk_map_le (k : ∃ᶠ h in l, ∀ᶠ i in 𝒱, rkAt (v i) (h * a i) f (X i) ≤ c) : rk ((red (ulim 𝒱 X)).map f) ≤ c :=
  le_of_tendsto_of_frequently (r.tendsto_rkAt f X) ((frequently_curry_iff _).2 (k.mono fun _ k => k.frequently))
theorem le_rk_inf (k : ∃ᶠ h in l, ∀ᶠ i in 𝒱, c ≤ meetAt (v i) (h * a i) (X i) (Y i)) : c ≤ rk (red (ulim 𝒱 X) ⊓ red (ulim 𝒱 Y)) :=
  ge_of_tendsto_of_frequently (r.tendsto_meetAt X Y) ((frequently_curry_iff _).2 (k.mono fun _ k => k.frequently))
theorem rk_inf_le (k : ∃ᶠ h in l, ∀ᶠ i in 𝒱, meetAt (v i) (h * a i) (X i) (Y i) ≤ c) : rk (red (ulim 𝒱 X) ⊓ red (ulim 𝒱 Y)) ≤ c :=
  le_of_tendsto_of_frequently (r.tendsto_meetAt X Y) ((frequently_curry_iff _).2 (k.mono fun _ k => k.frequently))

theorem rkAt_lt_of_shallow (s : ∃ᶠ h in l, ∀ᶠ i in 𝒱, b i ≤ h * a i) (k : rk ((red (ulim 𝒱 X)).map f) < c) : ∀ᶠ i in 𝒱, rkAt (v i) (b i) f (X i) < c := by
  obtain ⟨h, s, k⟩ := (s.and_eventually (r.rkAt_lt k)).exists
  filter_upwards [s, k] with i s using (monotone_rkAt _ _ _ s).trans_lt

theorem lt_rkAt_of_deep (s : ∃ᶠ h in l, ∀ᶠ i in 𝒱, h * a i ≤ b i) (k : c < rk ((red (ulim 𝒱 X)).map f)) : ∀ᶠ i in 𝒱, c < rkAt (v i) (b i) f (X i) := by
  obtain ⟨h, s, k⟩ := (s.and_eventually (r.lt_rkAt k)).exists
  filter_upwards [s, k] with i s using (monotone_rkAt _ _ _ s).trans_lt'

theorem lt_meetAt_of_shallow (s : ∃ᶠ h in l, ∀ᶠ i in 𝒱, b i ≤ h * a i) (k : c < rk (red (ulim 𝒱 X) ⊓ red (ulim 𝒱 Y))) :
    ∀ᶠ i in 𝒱, c < meetAt (v i) (b i) (X i) (Y i) := by
  obtain ⟨h, s, k⟩ := (s.and_eventually (r.lt_meetAt k)).exists
  filter_upwards [s, k] with i s using (antitone_meetAt _ _ _ s).trans_lt'

theorem meetAt_lt_of_deep (s : ∃ᶠ h in l, ∀ᶠ i in 𝒱, h * a i ≤ b i) (k : rk (red (ulim 𝒱 X) ⊓ red (ulim 𝒱 Y)) < c) :
    ∀ᶠ i in 𝒱, meetAt (v i) (b i) (X i) (Y i) < c := by
  obtain ⟨h, s, k⟩ := (s.and_eventually (r.meetAt_lt k)).exists
  filter_upwards [s, k] with i s using (antitone_meetAt _ _ _ s).trans_lt
end IsReduction

theorem shallow_of_tendsto (p : ∀ᶠ i in 𝒱, 0 < a i) (t : Tendsto (fun i => b i / a i) 𝒱 (𝓝 0)) : ∃ᶠ h in 𝓝[>] 0, ∀ᶠ i in 𝒱, b i ≤ h * a i :=
  Eventually.frequently <| eventually_nhdsWithin_of_forall fun h k => by
    filter_upwards [p, t.eventually_le_const k] with i p using (div_le_iff₀ p).1

theorem deep_of_pos (p : ∀ᶠ i in 𝒱, 0 < a i) (k : 0 < c) : ∃ᶠ h in 𝓝[>] 0, ∀ᶠ i in 𝒱, h * a i ≤ c * a i :=
  Eventually.frequently <| (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds k)).mono fun h k => p.mono fun i p => by gcongr

theorem shallow_atTop (p : ∀ᶠ i in 𝒱, 0 < a i) (c : ℝ) : ∃ᶠ h in atTop, ∀ᶠ i in 𝒱, c * a i ≤ h * a i :=
  Eventually.frequently <| (eventually_ge_atTop c).mono fun h k => p.mono fun i p => by gcongr

end Maass.Remote
