import Gln.GaussianModel.RankTwo.Points.Balance.PlaneLatticeDependence
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.ChangeOfBasis
import Gln.GaussianModel.RankTwo.Points.Values.Products
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.PetridisInequality

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Filter Topology Finset Balance Grid ValuedField

theorem Balance.finiteDeg_of_rowBound {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {G : Component.Grids K w} {A : P → K.Sub Unit}
    [HasLim A] {b : ℝ} (h : G.RowBound (sampledSystem₂ ⊤ A) b) : FiniteDeg G A (ball 0) := by
  obtain ⟨g, source, kernel⟩ := Samp.exists_perm ⊤ A
  obtain ⟨S, c, -, a⟩ := exists_common_sites ⊤ A
  obtain ⟨u, T, t, e, f⟩ := exists_small_perm g c
  refine ⟨|w.share A ⊤ * b| + 1, fun Θ p => ?_⟩
  filter_upwards [h Θ p 1 one_pos, G.off t] with C h d r
  refine (G.mean.congr fun ω => ?_).trans_le ((h r).trans ?_)
  · rw [wholeLen, ← len_move u]
    simp only [Component.Grid.rowLen, Component.Grid.len, Component.Grid.van, Component.Cone.van, source, kernel, inf_singleton]
    congr 2
    · simp
    have (c : C.γ) := On.fixed ((C.cone ω).on_ker r c) fun s m => f s (Set.disjoint_left.1 d m)
    generalize (univ : Finset C.γ) = t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons c t _ ih => rw [inf_cons, inf_cons, Hom.map_inf, ih]; simp [this, On.congr (a _) e, sup_assoc, sup_comm]
  · rw [show w (sampledSystem₂ ⊤ A).rank = w.share A ⊤ from w.congr (by simp), span_ball]
    nlinarith [le_abs_self (w.share A ⊤ * b), abs_nonneg (w.share A ⊤ * b)]

namespace Far
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [HasModels F] {α ι : Type} [Finite ι] {θ : ℝ}

theorem isPlanar_excMod [Fintype α] (Y : Rules W) {A : F.Pt → F.K.Sub ι} [HasLim A] (m : α → Member)
    (h : ∀ z z', dist (A z) (A z') ≤ ∑ a, dist (F.value Y z (m a)) (F.value Y z' (m a))) (row : FiniteDeg F.grids A (ball 0))
    (column : FiniteDeg F.grids.swap A (ball 0)) (C) (p : 0 < θ) : F.IsPlanar fun z => excMod θ C (A z) := by
  have level {G : Component.Grids F.K F.w} (h : FiniteDeg G A (ball 0)) (C) : Level G fun z => len (ball 0) (lat C ⊔ ball θ ⊔ sub (A z)) :=
    h.level (sup_le (lat_le_ball C) (ball_le_ball p.le)) (by within) .rfl
  have e (C z) : len (ball 0) (lat C ⊔ ball θ ⊔ sub (A z)) = θ * (excMod θ ⊤ (A z) - excMod θ C (A z)) := by
    rw [excMod, excMod, lat_top, len_eq_of_le_left (lat_le_ball C) (sub (A z) ⊔ ball θ), sup_comm (sub _), sup_assoc]; field_simp; ring
  have lip (C z z') : |excMod θ C (A z) - excMod θ C (A z')| ≤ dist (A z) (A z') := by
    have (z z' : F.Pt) : excMod θ C (A z) - excMod θ C (A z') ≤ dist (A z) (A z') := by
      linarith [excMod_triangle (θ := θ) (X := C) (Y := A z') (Z := A z), reducedExcess_le_excess (θ := θ) (X := A z') (Y := A z), excess_le_dist₂ (A z') (A z), dist_comm (A z) (A z')]
    exact abs_sub_le_iff.2 ⟨this z z', dist_comm (A z') _ ▸ this z' z⟩
  have key (C) := F.isPlanar_of_level (g := fun z => len (ball 0) (lat C ⊔ ball θ ⊔ sub (A z)))
    (.of_mem fun _ => ⟨len_nonneg .., len_mono_right _ (le_sup_left (a := lat C ⊔ ball θ))⟩) (by
      simp only [e]
      refine ⟨fun z z' t d => ?_, fun ε q => ?_⟩
      · have := h z z'; simp only [(Prod.mk.inj (F.data_eq_of_tendsto Y t d)).2, dist_self, sum_const_zero, dist_le_zero] at this; simp only [this]
      have c (m : Member) : Continuous fun u => m * .translate u :=
        continuous_induced_rng.2 (.prodMk (by simp; fun_prop) (continuous_pi fun _ => by simp; fun_prop))
      have (a : α) : ∀ᶠ u in 𝓝 1, ∀ z, dist (F.value Y z (m a)) (F.value Y z (m a * .translate u)) < ε / (2 * θ) / (Fintype.card α + 1) :=
        ((c (m a)).tendsto' 1 (m a) (by simp)).eventually (Metric.equicontinuousAt_iff_right.1 (F.equicontinuous_value Y (m a)) _ (by positivity))
      filter_upwards [eventually_all.2 this] with u k z
      have : dist (A (F.translate u z)) (A z) ≤ ε / (2 * θ) := by
        grw [dist_comm, h, sum_le_card_nsmul _ _ _ fun a _ => (F.value_translate Y u z (m a) ▸ k a z).le]
        rw [nsmul_eq_mul, card_univ, mul_div_assoc', div_le_iff₀' (by positivity)]; gcongr; linarith
      grw [← mul_sub, abs_mul, sub_sub_sub_comm, abs_sub, lip, lip, this, abs_of_pos p]; exact le_of_eq (by field_simp; ring)) (level row C) (level column C)
  obtain ⟨φ, _, _, a⟩ := (key ⊥).const_mul θ⁻¹
  obtain ⟨ψ, _, _, b⟩ := (key C).const_mul θ⁻¹
  simp only [e, inv_mul_cancel_left₀ p.ne'] at a b
  have d (C) := bdd_excMod θ (fun _ => C) A
  have := d ⊤; have := d ⊥; have := d C
  refine ⟨fun Λ => φ Λ - ψ Λ, by fun_prop, by fun_prop, le_antisymm ?_ (F.w.nonneg fun _ => abs_nonneg _)⟩
  refine le_trans ?_ (add_nonpos a.le b.le)
  rw [← Weight.map_add]; refine F.w.mono fun z => ?_
  have : excMod θ ⊥ (A z) = 0 := by simp [excMod]
  grind

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) (f : SitedFieldEmbedding S.const.lin F.K)

def FiniteDegrees : Prop := ∀ s, (∃ b, F.grids.RowBound ((F.sample R f).plain s) b) ∧ ∃ a, F.grids.swap.RowBound ((F.sample R f).plain s) a

variable {F R f} (h : F.FiniteDegrees R f)
include h

theorem FiniteDegrees.block [Finite α] (p : α → Equiv.Perm Site) (m : α → Member) (C) (o : 0 < θ) :
    F.IsPlanar fun z => excMod θ C (blockOf (F.value Y.toRules z) p m) := by
  have := Fintype.ofFinite α
  have i (m) : HasLim (F.value Y.toRules · m) := .of_on Y.countable fun _ => F.on_member ..
  have fin {G : Component.Grids F.K F.w} (h : ∀ s, ∃ b, G.RowBound ((F.sample R f).plain s) b) :
      FiniteDeg G (fun z => blockOf (F.value Y.toRules z) p m) (ball 0) := FiniteDeg.sigma (A := fun a z => perm (p a) (F.value Y.toRules z (m a))) fun a => by
    obtain ⟨b, h⟩ := h {m a}
    refine finiteDeg_of_rowBound (b := b) ?_
    convert h
    simp only [Sample.plain, Multiset.map_singleton, Multiset.prod_singleton]
    exact (sample_eq_iff.2 ⟨p a, by simp, by simp⟩).symm
  have : HasLim fun z => blockOf (F.value Y.toRules z) p m := by unfold blockOf; infer_instance
  exact F.isPlanar_excMod Y.toRules m (fun z z' => by simp [blockOf, dist_sigma]) (fin fun s => (h s).1) (fin fun s => (h s).2) C o

theorem FiniteDegrees.share (s) (J : Samp F.K.Res F.Pt) (i : J.IsSub (((F.sample R f).plain s).map red)) : F.IsPlanar fun z => 2 ^ s.card * J.rank z := by
  obtain ⟨k, u, v⟩ : ∃ (k : _) (u : Fin k → Member), univ.val.map u = s := ⟨_, s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, s.coe_toList]⟩
  have e : (sampledSystem₂ ⊤ fun z => Stable.prodKer S u (F.value Y.toRules z)) = (F.sample R f).plain s := by
    rw [← v, Stable.sample_values_lemma2 S u (F.sample R f).on_value, Sample.plain, Multiset.map_map]; rfl
  obtain ⟨⟨b, row⟩, a, column⟩ := h s
  have (m : Member) : HasLim (F.value Y.toRules · m) := .of_on Y.countable fun _ => F.on_member ..
  have : HasLim fun z => Stable.prodKer S u (F.value Y.toRules z) := by unfold Stable.prodKer; infer_instance
  rw [← e] at i row column
  rw [Samp.map_sampled_of_le _ fun _ => le_top] at i
  obtain ⟨C, -, -, rfl⟩ := i.exists_off Set.countable_empty (by simp) (by simp)
  obtain ⟨C, rfl⟩ := red_surjective C
  refine (IsPlanar.of_tendsto (f := fun n z => excMod (1 / (n + 1)) C (Stable.prodKer S u (F.value Y.toRules z))) (fun n => ?_) (fun n => ?_)
    (fun n => bdd_excMod ..) (by fun_prop) fun z => ?_).const_mul _
  · exact F.isPlanar_excMod Y.toRules u (fun z z' => (dist_finsetSup ..).trans (by simp)) (finiteDeg_of_rowBound row) (finiteDeg_of_rowBound column) C
      Nat.one_div_pos_of_nat
  · exact ValuedLimit.Definable.measurable_excMod (.const C) (.finsetSup (fun _ => (F.definable_value ..).perm _) _)
  · simpa using! (tendsto_excMod_zero ..).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, 
      .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)

end Far
end RankTwoForms.Points
