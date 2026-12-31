import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Notation
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct

variable {I : Index} {R O O' M M' : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Ring O'] [Algebra R O']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {W : HeightedPlaceSystem}

namespace GalRep

variable (R M) in
abbrev markHom (n : ℕ) (z : O) : Res R M n →+ Res R (O ⊗[R] M) n := Res.map n (TensorProduct.mk R O M z)

theorem markHom_congr {n : ℕ} {z z' : O} (h : Res.mk R n z = Res.mk R n z') : markHom R M n z = markHom R M n z' := by
  obtain ⟨u, e⟩ := Res.mk_eq_mk.1 h
  exact Res.map_eq_map.2 fun x => ⟨u ⊗ₜ x, by simp [← sub_tmul, ← e, smul_tmul']⟩

theorem mark_eq_of_mk_eq {n : ℕ} {z z' : O} (h : Res.mk R n z = Res.mk R n z') (y : W.Flag (Res R M n)) :
    mark W z y = mark W z' y := congrArg (W.along · y) (markHom_congr h)

theorem rTensor_comp_markHom (n : ℕ) (f : O →ₗ[R] O') (z : O) :
    (Res.map n (f.rTensor M)).comp (markHom R M n z) = markHom R M n (f z) := Res.hom_ext fun _ => rfl

theorem lTensor_comp_markHom (n : ℕ) (f : M →ₗ[R] M') (z : O) :
    (Res.map n (f.lTensor O)).comp (markHom R M n z) = (markHom R M' n z).comp (Res.map n f) := Res.hom_ext fun _ => rfl

theorem contr_comp_markHom (n : ℕ) (l : O →ₗ[R] R) (z : O) :
    (Res.map n (contr M l)).comp (markHom R M n z) = Res.map n (l z • .id) := Res.hom_ext fun _ => rfl

variable [Module.Free R O] [Nontrivial O]

theorem markHom_split {z : O} (hz : IsUnit z) (n : ℕ) :
    ∃ r : Res R (O ⊗[R] M) n →+ Res R M n, ∀ x, r (markHom R M n z x) = x := by
  obtain ⟨u, rfl⟩ := hz
  let b := Module.Free.chooseBasis R O
  obtain ⟨k⟩ := b.index_nonempty
  refine ⟨Res.map n (contr M (b.coord k ∘ₗ .mulLeft R (b k * ↑u⁻¹))), Res.mk_surjective.forall.2 fun x => ?_⟩
  simp

variable [Module.Finite R O] [Module.Finite R M]

theorem exists_mark {z : O} (hz : IsUnit z) (n : ℕ) : ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Finite Γ)
    (e : Res R M n × Γ ≃+ Res R (O ⊗[R] M) n), (∀ x, e (x, 0) = markHom R M n z x) ∧
    ∀ y : W.Flag (Res R M n), mark W z y = W.move e.toEquiv (GaussianFoundations.Flag.map y (W.inlFlagMap₃ Γ)) := by
  obtain ⟨r, hr⟩ := markHom_split (R := R) (M := M) hz n
  set j := markHom R M n z
  let f := r.prod (QuotientAddGroup.mk' j.range)
  have hj (x) : f (j x) = (x, 0) := Prod.ext (hr x) ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩)
  have bij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun a h => ?_, fun ⟨x, q⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := (QuotientAddGroup.eq_zero_iff a).1 congr($h.2)
      rw [hj] at h
      rw [show x = 0 from congr($h.1), map_zero]
    · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨a + j (x - r a), by rw [map_add, hj]; simp [f]⟩
  have h : ∃ e : Res R M n × (Res R (O ⊗[R] M) n ⧸ j.range) ≃+ Res R (O ⊗[R] M) n, ∀ x, e (x, 0) = j x :=
    ⟨(AddEquiv.ofBijective f bij).symm, fun x => (AddEquiv.symm_apply_eq _).2 (hj x).symm⟩
  exact ⟨_, _, inferInstance, h.choose, h.choose_spec, fun y => by rw [← System.pushforward_inl_eq_map_inlFlagMap]; exact dite_eq_left h⟩

section
variable {z : O} (hz : IsUnit z) {n : ℕ} (y y' : W.Flag (Res R M n))
include hz

theorem dist_mark : dist (mark W z y) (mark W z y') = dist y y' := by
  obtain ⟨Γ, _, _, e, -, h⟩ := exists_mark (W := W) (R := R) (M := M) hz n
  rw [h, h, System.dist_move]
  exact (W.embed_inl _ Γ).dist_map y y'

theorem mark_dil (t : ℝ) : mark W z ((t : ℝ) • y) = ((t : ℝ) • mark W z y) := by
  obtain ⟨Γ, _, _, e, -, h⟩ := exists_mark (W := W) (R := R) (M := M) hz n
  rw [h, h, ← System.move_dil]
  exact congrArg _ (GaussianFoundations.Flag.map_smul y _ t)

theorem mark_clip_comm (a b : ℝ) : mark W z (clip y a b) = clip (mark W z y) a b := by
  obtain ⟨Γ, _, _, e, -, h⟩ := exists_mark (W := W) (R := R) (M := M) hz n
  rw [h, h, ← System.move_truncate]
  exact congrArg _ (FiniteCoverTheory.Flags.map_clip (W.inlFlagMap₃ Γ) y a b)

theorem mark_zero : mark W z (0 : W.Flag (Res R M n)) = 0 := by
  simpa only [dil_nonpos le_rfl] using mark_dil hz (0 : W.Flag (Res R M n)) 0

theorem size_mark : ‖mark W z y‖ = ‖y‖ := by
  rw [FiniteCoverTheory.Flags.norm_eq_dist, ← mark_zero hz, dist_mark hz, FiniteCoverTheory.Flags.norm_eq_dist]

theorem len_mark : GaussianFoundations.Flag.mean (mark W z y) = GaussianFoundations.Flag.mean y := by
  obtain ⟨Γ, _, _, e, -, h⟩ := exists_mark (W := W) (R := R) (M := M) hz n
  rw [h, System.len_move]
  exact (W.embed_inl _ Γ).toIsSpec.mean y

end
end GalRep

open GalRep

theorem Shtuka.sample_res [Module.Free R M] [Module.Finite R M] {n : I → ℕ} (hn : I.Modulus n) :
    I.Sample fun i => Res R M (n i) := by
  obtain ⟨C, h⟩ := hn
  refine ⟨C * (Module.finrank R M * Real.log (Adic.L R)), fun b hb => h.mono fun i h => ?_⟩
  have L := Real.log_nonneg (Adic.one_lt_real R).le
  rw [Nat.abs_cast, Res.card, Nat.cast_pow, ← Real.exp_log (Adic.pos_real R), ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg (Module.finrank R M).cast_nonneg L), I.U_pos i]

variable [Module.Free R O] [Module.Finite R O] [Nontrivial O] [Module.Free R O'] [Module.Finite R O'] [Nontrivial O']
  [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M'] {n n' : I → ℕ}
  {y : ∀ i, W.Flag (Res R M (n i))} {y' : ∀ i, W.Flag (Res R M' (n' i))}
  {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, W.Flag (X i)}

namespace Fibre
variable [StateTheory] {φ : W.Fibre I} {z : I → O} {z' : I → O'}

theorem State.mark (h : φ.State y) (hn : I.Modulus n) (hz : ∀ᶠ i in I.𝒰, IsUnit (z i)) :
    φ.State fun i => mark W (z i) (y i) :=
  h.along (Shtuka.sample_res hn) (hz.mono fun _ h => markHom_split h _)

theorem State.mor_mark (h : φ.State y) (hn : I.Modulus n) (hz : ∀ᶠ i in I.𝒰, IsUnit (z i)) :
    φ.Mor y (fun i => GalRep.mark W (z i) (y i)) fun i => markHom R M (n i) (z i) :=
  h.mor_along (Shtuka.sample_res hn) (hz.mono fun _ h => markHom_split h _)

theorem State.mark_mor (h : φ.State y) (hn : I.Modulus n) (hz : ∀ᶠ i in I.𝒰, IsUnit (z i)) (hY : φ.State Y)
    {f : ∀ i, Res R (O ⊗[R] M) (n i) →+ X i} (m : φ.Mor y Y fun i => (f i).comp (markHom R M (n i) (z i))) :
    φ.Mor (fun i => GalRep.mark W (z i) (y i)) Y f :=
  h.along_mor (Shtuka.sample_res hn) (hz.mono fun _ h => markHom_split h _) hY m

theorem Mor.mark {g} (m : φ.Mor y y' g) (h : φ.State y) (h' : φ.State y') (hn : I.Modulus n) (hn' : I.Modulus n')
    (hz : ∀ᶠ i in I.𝒰, IsUnit (z i)) (hz' : ∀ᶠ i in I.𝒰, IsUnit (z' i))
    {f : ∀ i, Res R (O ⊗[R] M) (n i) →+ Res R (O' ⊗[R] M') (n' i)}
    (e : ∀ᶠ i in I.𝒰, (f i).comp (markHom R M (n i) (z i)) = (markHom R M' (n' i) (z' i)).comp (g i)) :
    φ.Mor (fun i => mark W (z i) (y i)) (fun i => mark W (z' i) (y' i)) f :=
  h.mark_mor hn hz (h'.mark hn' hz') <| ((h'.mor_mark hn' hz').comp m h h' (h'.mark hn' hz')).of_eq (e.mono fun _ => .symm)

theorem State.move_mark (h : φ.State y) (hn : I.Modulus n) (hz : ∀ᶠ i in I.𝒰, IsUnit (z i))
    (hz' : ∀ᶠ i in I.𝒰, IsUnit (z' i)) (f : ∀ i, Res R (O ⊗[R] M) (n i) ≃+ Res R (O' ⊗[R] M) (n i))
    (e : ∀ᶠ i in I.𝒰, ∀ x, f i (markHom R M (n i) (z i) x) = markHom R M (n i) (z' i) x) :
    φ.Same (fun i => W.move (f i).toEquiv (GalRep.mark W (z i) (y i))) fun i => GalRep.mark W (z' i) (y i) := by
  have a := h.mark hn hz
  have b := h.mark hn hz'
  have m := h.self.mark (f := fun i => (f i).toAddMonoidHom) h h hn hn hz hz' (e.mono fun i e => AddMonoidHom.ext e)
  have m' := h.self.mark (f := fun i => (f i).symm.toAddMonoidHom) h h hn hn hz' hz
    (e.mono fun i e => AddMonoidHom.ext fun x => (f i).symm_apply_eq.2 (e x).symm)
  exact Mor.same ((m.comp (a.move_mor f) (a.move f) a b).ext fun i => (f i).apply_symm_apply)
    (((a.mor_move f).comp m' b a (a.move f)).ext fun i => (f i).apply_symm_apply) (a.move f) b

theorem State.rk_mark (h : φ.State y) (hn : I.Modulus n) (hz : ∀ᶠ i in I.𝒰, IsUnit (z i)) :
    φ.rk (fun i => GalRep.mark W (z i) (y i)) (fun _ => .id _) = φ.rk y fun _ => .id _ := by
  have a := h.mark hn hz
  obtain ⟨r, hr⟩ := Filter.skolem.1 (hz.mono fun i h => markHom_split (R := R) (M := M) h (n i))
  have m := h.mark_mor (f := r) hn hz h (h.self.of_eq (hr.mono fun i e => AddMonoidHom.ext fun x => (e x).symm))
  apply le_antisymm
  · have z0 := state_zero (φ := φ) (Shtuka.sample_res (R := R) (M := O ⊗[R] M) hn)
    have b := h.oplus z0
    have k := h.mark_mor (f := fun i => (r i).prod (.id _ - (markHom R M (n i) (z i)).comp (r i))) hn hz b
      ((h.mor_inl z0).of_eq (hr.mono fun i e => AddMonoidHom.ext fun x => by simp [e x]))
    have l := k.rk_le a b fun _ => (AddMonoidHom.id _).prodMap (.id _)
    rw [h.rk_prodMap z0, show φ.rk (fun i => (0 : W.Flag (Res R (O ⊗[R] M) (n i)))) (fun _ => .id _) = 0 by simp [rk],
      add_zero] at l
    refine (a.rk_mono (.of_forall fun i x hx => ?_)).trans l
    obtain ⟨e, e'⟩ : r i x = 0 ∧ x - markHom R M (n i) (z i) (r i x) = 0 := Prod.ext_iff.1 hx
    simpa [e] using e'
  · refine (h.rk_mono (hr.mono fun i e x hx => ?_)).trans ((h.mor_mark hn hz).rk_le h a _)
    exact (e x).symm.trans (congr(r i $hx).trans (map_zero _))

end Fibre

namespace Shtuka

variable (R) in
structure UnitMarks (w : I → Weight) (u : I → AlgebraicPrime → O) (n : I → ℕ) : Prop where
  unit : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → IsUnit (u i v)
  marks : ∀ᶠ i in I.𝒰, (w i).Marks fun v => Res.mk R (n i) (u i v)

variable (W) in
abbrev avgMarks (w : I → Weight) (s : I → ℝ) (c : ℝ) (u : I → AlgebraicPrime → O) (y : ∀ i, W.Flag (Res R M (n i))) (i : I) :
    W.Flag (Res R (O ⊗[R] M) (n i)) := W.avg (w i) (s i) fun v => ((c : ℝ) • mark W (u i v) (y i))

theorem marks_mark {w : Weight} {u : AlgebraicPrime → O} {n : ℕ} (h : w.Marks fun v => Res.mk R n (u v)) (y : W.Flag (Res R M n)) :
    w.Marks fun v => mark W (u v) y :=
  h.imp fun _ h g hg v hv => mark_eq_of_mk_eq (h g hg v hv) y

theorem nearly_marked (w : I → Weight) : ∀ᶠ v in I.nearly fun i => (w i).law, ∀ᶠ i in I.𝒰, (w i).d (v i) ≠ 0 :=
  Index.nearly_of_ae (p := fun i v => (w i).d v ≠ 0) <| .of_forall fun i =>
    (ae_withDensity_iff (w i).simple.loc.measurable.ennreal_ofReal).2 (.of_forall fun v h e => h (by simp [e]))

variable [HeightAverageLaws]

theorem size_avg_mark_le {w : Weight} {u : AlgebraicPrime → O} {n : ℕ} (h : w.Marks fun v => Res.mk R n (u v))
    (hu : ∀ v, w.d v ≠ 0 → IsUnit (u v)) (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (y : W.Flag (Res R M n)) :
    ‖W.avg w s fun v => ((c : ℝ) • mark W (u v) y)‖ ≤ c * ‖y‖ := by
  rcases le_or_gt s 0 with hs | hs
  · rw [Preworld.avg, dil_nonpos (inv_nonpos.2 hs), FiniteCoverTheory.Flags.norm_eq_dist, dist_self]
    exact mul_nonneg hc (GaussianFoundations.Flag.norm_nonneg _)
  rw [FiniteCoverTheory.Flags.norm_eq_dist, ← W.avg_zero (w := w) (s := s)]
  exact W.dist_avg_le hs ((marks_mark h y).comp _) (.const _) fun v hv => by
    rw [← FiniteCoverTheory.Flags.norm_eq_dist, GaussianFoundations.Flag.norm_smul _ hc, size_mark (hu v hv)]

namespace UnitMarks
variable {w : I → Weight} {u : I → AlgebraicPrime → O} {u' : I → AlgebraicPrime → O'} {s : I → ℝ} {c : ℝ}

theorem nearly (h : UnitMarks R w u n) : ∀ᶠ v in I.nearly fun i => (w i).law, ∀ᶠ i in I.𝒰, IsUnit (u i (v i)) :=
  (nearly_marked w).mono fun _ e => (h.unit.and e).mono fun _ e => e.1 _ e.2

theorem marking (h : UnitMarks R w u n) (t : I.Tame y) (c : ℝ) : W.Marking w fun i v => ((c : ℝ) • mark W (u i v) (y i)) :=
  ⟨h.marks.mono fun i h => (marks_mark h (y i)).comp _, fun v _ =>
    (t.along (S := fun _ => W.toSystem) fun i => markHom R M (n i) (u i (v i))).dil (t := fun _ => c) (.of_forall fun _ => le_rfl)⟩

variable [StateTheory]

theorem state (h : UnitMarks R w u n) (hy : (W.generic I).State y) (hn : I.Modulus n) (hs : ∀ᶠ i in I.𝒰, 0 < s i)
    (hc : 0 < c) : (W.generic I).State (avgMarks W w s c u y) := by
  obtain ⟨b, hb, m⟩ := hy.whole
  refine (h.marking hy.tame c).state_avg (b := c * b) hs (mul_pos hc hb) ?_
  filter_upwards [h.nearly] with v hv
  have st := hy.mark (z := fun i => u i (v i)) hn hv
  refine ⟨st.smul hc.le, ?_⟩
  have a := Fibre.state_whole (φ := W.generic I) (sample_res (R := R) (M := O ⊗[R] M) hn) hb.le
  have a' := Fibre.state_whole (φ := W.generic I) (sample_res (R := R) (M := M) hn) hb.le
  have j := Fibre.whole_mor (φ := W.generic I) (le_refl b) fun i => markHom R M (n i) (u i (v i))
  have j' := (j.comp m hy a' a).of_eq (g := fun i => (AddMonoidHom.id _).comp (markHom R M (n i) (u i (v i))))
    (.of_forall fun i => by rw [AddMonoidHom.comp_id, AddMonoidHom.id_comp])
  have k := (hy.mark_mor (z := fun i => u i (v i)) (f := fun _ => .id _) hn hv a j').smul c
  simpa only [System.dil_whole _ _ hc.le, mul_neg] using k

theorem rk_id (h : UnitMarks R w u n) (hy : (W.generic I).State y) (hn : I.Modulus n) (hs : ∀ᶠ i in I.𝒰, 0 < s i)
    (hc : 0 ≤ c) : (W.generic I).rk (avgMarks W w s c u y) (fun _ => .id _) = c * (W.generic I).rk y fun _ => .id _ :=
  (h.marking hy.tame c).rk_avg_id hs <| h.nearly.mono fun v hv =>
    ⟨(hy.mark hn hv).smul hc, by rw [(hy.mark hn hv).rk_smul hc, hy.rk_mark hn hv]⟩

theorem mor (h : UnitMarks R w u n) (h' : UnitMarks R w u' n') (hy : (W.generic I).State y)
    (hy' : (W.generic I).State y') (hn : I.Modulus n) (hn' : I.Modulus n') (hs : ∀ᶠ i in I.𝒰, 0 < s i) {g}
    (m : (W.generic I).Mor y y' g) {f : ∀ i, Res R (O ⊗[R] M) (n i) →+ Res R (O' ⊗[R] M') (n' i)}
    (e : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 →
      (f i).comp (markHom R M (n i) (u i v)) = (markHom R M' (n' i) (u' i v)).comp (g i)) :
    (W.generic I).Mor (avgMarks W w s c u y) (avgMarks W w s c u' y') f := by
  refine (h.marking hy.tame c).mor_avg (h'.marking hy'.tame c) hs ?_
  filter_upwards [h.nearly, h'.nearly, nearly_marked w] with v a b d
  exact (m.mark hy hy' hn hn' a b ((e.and d).mono fun _ e => e.1 _ e.2)).smul c

omit [HeightAverageLaws] [StateTheory] in
theorem map (h : UnitMarks R w u n) (f : I → O →ₗ[R] O') (hf : ∀ᶠ i in I.𝒰, ∀ z, IsUnit z → IsUnit (f i z)) :
    UnitMarks R w (fun i v => f i (u i v)) n :=
  ⟨(h.unit.and hf).mono fun _ e v d => e.2 _ (e.1 v d), h.marks.mono fun i m => m.comp (Res.map (n i) (f i))⟩

theorem move (h : UnitMarks R w u n) (hy : (W.generic I).State y) (hn : I.Modulus n) (hs : ∀ᶠ i in I.𝒰, 0 < s i)
    (f : I → O →ₗ[R] O') (hf : ∀ᶠ i in I.𝒰, ∀ z, IsUnit z → IsUnit (f i z))
    (e : ∀ i, Res R (O ⊗[R] M) (n i) ≃+ Res R (O' ⊗[R] M) (n i))
    (he : ∀ᶠ i in I.𝒰, ∀ x, e i x = Res.map (n i) ((f i).rTensor M) x) :
    (W.generic I).Same (fun i => W.move (e i).toEquiv (avgMarks W w s c u y i))
      (avgMarks W w s c (fun i v => f i (u i v)) y) := by
  have a := h.marking hy.tame c
  have b : W.Marking w fun i v => W.move (e i).toEquiv ((c : ℝ) • mark W (u i v) (y i)) :=
    ⟨a.marks.mono fun _ m => m.comp _, fun v d => (a.tame v d).move (S := fun _ => W.toSystem) _⟩
  refine .trans (.of_eq (a.marks.mono fun i m => (W.avg_move _ m).symm)) (b.same_avg ((h.map f hf).marking hy.tame c) hs ?_)
  filter_upwards [h.nearly, (h.map f hf).nearly] with v p q
  simp only [System.move_dil]
  exact (hy.move_mark hn p q e (he.mono fun i he x => (he _).trans congr($(rTensor_comp_markHom _ _ _) x))).smul c

theorem _root_.ShtukaTheory.Shtuka.marking_const (t : I.Tame Y) (w : I → Weight) : W.Marking w fun i _ => Y i :=
  ⟨.of_forall fun _ => .const _, fun _ _ => t⟩

theorem mor_const [∀ i, Finite (X i)] (h : UnitMarks R w u n) (hy : (W.generic I).State y) (hY : (W.generic I).State Y)
    (hn : I.Modulus n) (hs : ∀ᶠ i in I.𝒰, 0 < s i) (l : W.Light Y s) {f : ∀ i, Res R (O ⊗[R] M) (n i) →+ X i}
    (m : ∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Mor y Y fun i => (f i).comp (markHom R M (n i) (u i (v i)))) :
    (W.generic I).Mor (avgMarks W w s c u y) (fun i => ((c : ℝ) • Y i)) f := by
  refine ((h.marking hy.tame c).mor_avg (marking_const (hY.tame.dil (t := fun _ => c) (.of_forall fun _ => le_rfl)) w) hs ?_).congr
    (.refl _) ((l.dil c).avg_const hs)
  filter_upwards [h.nearly, m] with v a m
  exact (hy.mark_mor hn a hY m).smul c

end UnitMarks
end Shtuka
end ShtukaTheory
