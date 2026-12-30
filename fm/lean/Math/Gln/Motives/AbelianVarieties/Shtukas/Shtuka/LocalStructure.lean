import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Locality
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.CountableMorphismBound
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfColourDefs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Marks
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Scaling Real

variable {W : HeightedPlaceSystem} {I : Index} {R O M M' : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
  {V : I → GalRep R O} {tr : O →ₗ[R] R} {s Δ : I → ℝ} {p n t t' : I → ℕ} {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'}

namespace Loc

theorem dist_of_same {Ω : I → Type} {y z : ∀ i, W.Flag (Ω i)} (h : (W.generic I).Same y z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i) := by
  obtain ⟨c, h⟩ := (h ε hε).exists
  refine h.mono fun i h => le_of_eq_of_le ?_ h
  exact (congrArg₂ dist (FiniteCoverTheory.Flags.push_id (y i)) (FiniteCoverTheory.Flags.push_id (z i))).symm

omit [Module.Free R M] [Module.Finite R M] in
theorem sees_marks (H : Horizon W V p n) (i : I) (y : W.Flag (Res R M (n i))) :
    (H.K i).Sees (hmarks W (V i) (H.g i) y) := fun g hg v => by simp only [hmarks, H.sees i g hg v]

variable [HeightAverageLaws]

omit [Module.Free R M] in
theorem low_marks (hV : Small V tr) (H : Horizon W V p n) {y : ∀ i, W.Flag (Res R M (n i))} (l : W.Low y s) {m : I → ℝ}
    (hm : I.HasSize m 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in I.𝒰, ∃ z : AlgebraicPrime → W.Flag (Res R (O ⊗[R] M) (n i)), (H.K i).Sees z ∧
      ∀ v, W.height (z v) ≤ .ofReal (s i / m i) ∧ dist (hmarks W (V i) (H.g i) (y i) v) (z v) ≤ ε * √(I.U i) := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  obtain ⟨z, e, h⟩ := l.dil (Module.finrank R O) _ (hm.mul₀ I.hasSize_sqrt)
  filter_upwards [dist_of_same e hε, h] with i e h
  refine ⟨_, sees_comp (H.sees i) fun g => GalRep.mark W ((V i).ρ g) (z i), fun v => ⟨?_, ?_⟩⟩
  · refine (W.height_along _ _).trans (h.trans_eq ?_)
    rw [← div_div, div_mul_cancel₀ _ (I.sqrt_pos i).ne']
  · have u := (V i).isUnit (H.mem i v)
    rwa [hmarks, ← GalRep.mark_dil u, GalRep.dist_mark u]

theorem close_marks [HasCore W] (hV : Small V tr) (H : Horizon W V p n) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s)
    (hn : I.Modulus n) (ht : t ≤ n) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ i in I.𝒰, ∀ u, |u - log (s i)| ≤ δ * I.U i →
      ∀ σ ∈ (V i).G, dist (W.move (twist M (V i) (n i) σ).toEquiv
        (horizontal W (H.w i) (hmarks W (V i) (H.g i) (Y i (n i) (t i))) (exp u) σ))
        (tensor W V s Y i (n i) (t i)) ≤ ε * √(I.U i) := by
  obtain ⟨δ, δ0, h⟩ := I.overspill (α := fun _ => ℝ × GalQ) (w := fun i x => exp |x.1 - log (s i)|) (a := 0)
    (P := fun i x => x.2 ∈ (V i).G → dist (W.move (twist M (V i) (n i) x.2).toEquiv
        (horizontal W (H.w i) (hmarks W (V i) (H.g i) (Y i (n i) (t i))) (exp x.1) x.2))
        (tensor W V s Y i (n i) (t i)) ≤ ε * √(I.U i)) fun x hx => Ultrafilter.eventually_imp.2 fun hσ => by
    have k := (Index.Negligible.hasSize hx (.of_forall fun i => one_le_exp (abs_nonneg _))).tendsto
    have sz : I.HasSize (fun i => exp (x i).1 / s i) 0 := by
      refine (Index.HasSize.of_log (f := fun i => (x i).1 - log (s i)) ?_).congr
        (.of_forall fun i => by rw [exp_sub, exp_log (hs i)])
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 (k.congr fun i => by simp [abs_div, abs_of_pos (I.U_pos i)])
    have l : W.LowLattice Y fun i => exp (x i).1 := ⟨hY.toIsLattice, fun n t a b => (hY.low n t a b).mono
      (.of_forall fun _ => exp_pos _) (sz.inv₀.sizeLE.congr (.of_forall fun _ => inv_div _ _))⟩
    exact dist_of_same ((H.same (σ := fun i => (x i).2) (fun _ => exp_pos _) l ht hσ).trans
      ((HasCore.core hV hs hY).scale (fun i => exp (x i).1) sz n t hn ht)) hε
  exact ⟨δ, δ0, h.mono fun i h u hu σ => h (u, σ) (by simpa using hu)⟩

variable [StateTheory] [HasCore W] [HasHorizon W] [W.HasScaling]

theorem mor (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hY' : W.LowLattice Y' s) (hp : Good V p)
    (hΔ : I.HasSize (Δ / s) 0) (hn : I.Modulus n) (ht : t ≤ n) (ht' : t' ≤ n) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ f : I → M →ₗ[R] M',
      ((W.fibre I ω Δ).Mor (fun i => Y i (n i) (t i)) (fun i => Y' i (n i) (t' i)) fun i => Res.map (n i) (f i)) →
      (W.fibre I ω Δ).Mor (fun i => tensor W V s Y i (n i) (t i)) (fun i => tensor W V s Y' i (n i) (t' i))
        fun i => Res.map (n i) ((f i).lTensor O) := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  obtain ⟨H⟩ := HasHorizon.horizon (W := W) hV hp hn
  have a := (hY.box n t hn ht).toState
  have a' := (hY'.box n t' hn ht').toState
  have D : Data W p s
      (fun i v => W.oplus (hmarks W (V i) (H.g i) (Y i (n i) (t i)) v) (hmarks W (V i) (H.g i) (Y' i (n i) (t' i)) v))
      (fun i => W.oplus (tensor W V s Y i (n i) (t i)) (tensor W V s Y' i (n i) (t' i))) (fun i => (V i).G)
      fun i σ => (twist M (V i) (n i) σ).toEquiv.prodCongr (twist M' (V i) (n i) σ).toEquiv := by
    refine ⟨H.K, H.w, H.C, H.size, H.marks, hp.moderate, hs, fun i => (V i).isOpen_G.measurableSet, ?_,
      fun i g hg v => congrArg₂ W.oplus (sees_marks H i _ g hg v) (sees_marks H i _ g hg v), fun v => ?_,
      fun m hm ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨C, h⟩ := hV.degree
      refine ⟨(C + 1 : ℝ)⁻¹, by positivity, h.mono fun i h => ?_⟩
      have := (finiteIndex_of_isOpen (V i).isOpen_G).index_ne_zero
      rw [haar_subgroup (V i).isOpen_G]
      exact inv_anti₀ (by positivity) (by exact_mod_cast h.trans C.le_succ)
    · exact Index.Tame.oplus (S := fun _ => W.toSystem)
        ((Index.Tame.along (S := fun _ => W.toSystem) a.tame _).dil (.of_forall fun _ => le_rfl))
        ((Index.Tame.along (S := fun _ => W.toSystem) a'.tame _).dil (.of_forall fun _ => le_rfl))
    · filter_upwards [low_marks hV H (hY.low n t hn ht) (hm.const_mul two_pos) (half_pos hε),
        low_marks hV H (hY'.low n t' hn ht') (hm.const_mul two_pos) (half_pos hε), hm.pos]
        with i ⟨z, k, h⟩ ⟨z', k', h'⟩ m0
      have := hs i
      refine ⟨fun v => W.oplus (z v) (z' v), fun g hg v => congrArg₂ W.oplus (k g hg v) (k' g hg v), fun v =>
        ⟨(W.height_oplus _ _).trans ((add_le_add (h v).1 (h' v).1).trans_eq ?_),
          (W.dist_oplus_le _ _ _ _).trans (by linarith [(h v).2, (h' v).2])⟩⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; ring
    · obtain ⟨δ, δ0, h⟩ := close_marks hV H hs hY hn ht (half_pos hε)
      obtain ⟨δ', δ0', h'⟩ := close_marks hV H hs hY' hn ht' (half_pos hε)
      refine ⟨min δ δ', lt_min δ0 δ0', ?_⟩
      filter_upwards [h, h', H.marks] with i h h' m u hu σ hσ
      have U := I.U_nonneg i
      have sd := (m (Ω := Unit) (D := fun _ => clip 0 (-1) 0) (H := 0) le_rfl (fun _ _ _ => rfl)
        (fun _ => clip_mem_Icc_const _ (by norm_num)) fun _ => (W.height_clip_le₂ _ _ _).trans (by simp [W.height_zero])).sees_d
      rw [horizontal_eq_avg sd, W.avg_oplus (sees_smul (sees_marks H i _) σ).marks (sees_smul (sees_marks H i _) σ).marks,
        W.move_oplus]
      exact (W.dist_oplus_le _ _ _ _).trans ((add_le_add (h u (hu.trans (by gcongr; exact min_le_left _ _)) σ hσ)
        (h' u (hu.trans (by gcongr; exact min_le_right _ _)) σ hσ)).trans_eq (by ring))
  filter_upwards [D.locality hΔ] with ω h f m
  refine h (fun i => shear (Res.map (n i) ((f i).lTensor O))) (fun i σ hσ x => Prod.ext rfl ?_) fun v => ?_
  · change twist M' (V i) (n i) σ x.2 + Res.map _ _ (twist M (V i) (n i) σ x.1) = twist M' (V i) (n i) σ (x.2 + _)
    rw [map_add]
    simp only [twist_apply _ _ _ hσ, Res.map_map, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  · have u : ∀ᶠ i in I.𝒰, IsUnit ((V i).ρ (H.g i (v i))) := .of_forall fun i => (V i).isUnit (H.mem i _)
    exact (m.mark ((W.generic_finer _).state a) ((W.generic_finer _).state a') hn hn u u
      (.of_forall fun i => GalRep.lTensor_comp_markHom _ _ _)).smul _

end Loc

theorem local_of [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] [HasCore W] [HasHorizon W] [W.HasScaling] (hV : Small V tr)
    (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) : Local W V s Y := by
  intro M' _ _ _ _ Y' p Δ hY' hp hΔ
  have := hV.free; have := hV.finite
  have L := Adic.one_lt_real R
  have Δ0 : ∀ᶠ i in I.𝒰, 0 < Δ i := hΔ.pos.mono fun i => (div_pos_iff_of_pos_right (hs i)).1
  have low {P : Type} [AddCommGroup P] [Module R P] [Module.Finite R P] {Z : I → W.Boxes R P} (h : W.LowLattice Z s) : W.LowLattice Z Δ :=
    ⟨h.toIsLattice, fun n t a b => (h.low n t a b).mono Δ0 (hΔ.inv₀.sizeLE.congr (.of_forall fun _ => inv_div _ _))⟩
  have all := fun k q q' : ℚ => eventually_imp_distrib_left.2 fun a : (q : ℝ) ≤ k => eventually_imp_distrib_left.2
    fun b : (q' : ℝ) ≤ k => Loc.mor hV hs hY hY' hp hΔ (Index.modulus_digits L k) (I.digits_mono L a) (I.digits_mono L b)
  simp only [← eventually_countable_forall (ι := ℚ)] at all
  filter_upwards [all, (W.load_above p Δ0).isLattice (low (HasCore.core hV hs hY).low),
    (W.load_above p Δ0).isLattice (low (HasCore.core hV hs hY').low)] with ω h l l' f a b
  refine Loc.bdd_of_rat l l' fun k q q' q0 q0' qk qk' le => h k q q' qk qk' f ?_
  exact b _ _ _ (Index.modulus_digits L k) (I.digits_mono L qk) (I.digits_mono L qk')
    (((Index.hasSize_digits L q0).div (Index.hasSize_digits L q0')).sizeLE.mono (by linarith))

end ShtukaTheory.Shtuka
