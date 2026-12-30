import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Boxes
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Marks
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive}

namespace Means
variable [StateTheory] [HeightAverageLaws] {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)] {y y' : ∀ i, W.Flag (Y i)}

theorem state_in (h : (W.generic I).State y) (φ : W.Fibre I) : φ.State y := (W.generic_finer φ).state h

theorem state_add_generic (h : (W.generic I).State y) (k : (W.generic I).State y') :
    (W.generic I).State fun i => (y i + y' i) := h.sum k (Fibre.isSum_self _ y y') (h.tame.tame_add₃ k.tame)

theorem generic_rank_add (h : (W.generic I).State y) (k : (W.generic I).State y') :
    (W.generic I).rk (fun i => (y i + y' i)) (fun _ => .id _) =
      (W.generic I).rk y (fun _ => .id _) + (W.generic I).rk y' fun _ => .id _ := h.rk_sum_id k (Fibre.isSum_self _ y y')

theorem generic_mor_add (h : (W.generic I).State y) (k : (W.generic I).State y') :
    (W.generic I).Mor y (fun i => (y i + y' i)) fun _ => .id _ := by
  simpa using h.self.sum k.zero h h (Fibre.state_zero h.sample) k (Fibre.isSum_self _ y fun _ => 0) (Fibre.isSum_self _ y y')

variable [NoisesExist]

theorem dim_in (h : (W.generic I).State y) (φ : W.Fibre I) : dim (φ.N y) = (W.generic I).rk y fun _ => .id _ :=
  (state_in h φ).dim_N.trans ((W.generic_finer φ).rk_id h)

theorem N_add_eq_sup (h : (W.generic I).State y) (k : (W.generic I).State y') {φ : W.Fibre I} (d : φ.N y ⊓ φ.N y' = ⊥) :
    (φ.N fun i => (y i + y' i)) = φ.N y ⊔ φ.N y' := by
  have s := state_in (state_add_generic h k) φ
  have a := state_in h φ
  have b := state_in k φ
  refine ((a.def_N.sup b.def_N).eq_of_dim_le s.def_N (sup_le ((a.N_le_iff s).2 ((W.generic_finer φ).mor (generic_mor_add h k)))
    ((b.N_le_iff s).2 ((W.generic_finer φ).mor (by simpa only [FiniteCoverTheory.Flags.coneAdd_comm₂] using generic_mor_add k h)))) ?_).symm
  have := HasDim.modular a.def_N b.def_N
  rw [d, HasDim.dim_bot, add_zero] at this
  rw [this, dim_in (state_add_generic h k), dim_in h, dim_in k, generic_rank_add h k]

omit [HeightAverageLaws] in
theorem N_along {Y' : I → Type} [∀ i, AddCommGroup (Y' i)] [∀ i, Finite (Y' i)] {φ : W.Fibre I} {j : ∀ i, Y i →+ Y' i}
    (h : φ.State y) (sm : I.Sample Y') (r : ∀ i, Y' i →+ Y i) (e : ∀ᶠ i in I.𝒰, ∀ x, r i (j i x) = x) :
    (φ.N fun i => W.along (j i) (y i)) = (φ.N y).map (φ.hom j) := by
  have sp : ∀ᶠ i in I.𝒰, ∃ r : Y' i →+ Y i, ∀ x, r (j i x) = x := e.mono fun _ e => ⟨_, e⟩
  have s := h.along sm sp
  have z : φ.State (X := Y') fun _ => 0 := Fibre.state_zero sm
  refine le_antisymm (fun x hx => ⟨φ.hom r x, ?_, ?_⟩) (AddSubgroup.map_le_iff_le_comap.2 ((h.mor_iff s).1 (h.mor_along sm sp)))
  · exact (s.mor_iff h).1 (h.along_mor sm sp h (h.self.of_eq (e.mono fun _ e => AddMonoidHom.ext fun x => (e x).symm))) x hx
  · have := (s.mor_iff z).1 (h.along_mor (f := fun i => (j i).comp (r i) - .id _) sm sp z
      (Fibre.Mor.zero.of_eq (e.mono fun _ e => AddMonoidHom.ext fun x => by simp [e]))) x hx
    rwa [z.def_N.eq_bot (by simp [z.dim_N, Fibre.rk]), AddSubgroup.mem_bot, Fibre.hom_sub, sub_eq_zero, Fibre.hom_id,
      ← Fibre.hom_hom] at this

end Means

namespace Setting
open Means
variable (S : Setting W I m) {B Out : Type} [AddCommGroup B] [Module ℤ_[2] B] [AddCommGroup Out] [Module ℤ_[2] Out]
  (e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out)

theorem dir_mk (i : I) (z : S.A) (x : B) : S.dir e i z (Res.mk ℤ_[2] (S.n i) x) = Res.mk ℤ_[2] (S.n i) (e (z ⊗ₜ x)) := rfl

def dirHom (i : I) : S.A →+ Res ℤ_[2] B (S.n i) →+ Res ℤ_[2] Out (S.n i) :=
  .mk' (S.dir e i) fun _ _ => Res.hom_ext fun _ => by simp only [AddMonoidHom.add_apply, dir_mk, add_tmul, map_add]; rfl

def back (i : I) (l : S.A →ₗ[ℤ_[2]] ℤ_[2]) : Res ℤ_[2] Out (S.n i) →+ Res ℤ_[2] B (S.n i) :=
  Res.map (S.n i) ((TensorProduct.lid ℤ_[2] B).toLinearMap ∘ₗ l.rTensor B ∘ₗ e.symm.toLinearMap)

theorem back_dir (i : I) (l : S.A →ₗ[ℤ_[2]] ℤ_[2]) (z : S.A) (x) : S.back e i l (S.dir e i z x) = l z • x := by
  obtain ⟨x, rfl⟩ := Res.mk_surjective x
  simp [back, dir_mk]

theorem exists_dual (z : S.A) : ∃ f : S.A →ₗ[ℤ_[2]] ℤ_[2], (IsUnit z.1 → f z = 1) ∧ ∀ l, f (S.unit l) = 0 := by
  let b := Module.Free.chooseBasis ℤ_[2] m.O
  obtain ⟨k⟩ := b.index_nonempty
  exact ⟨b.coord k ∘ₗ LinearMap.mulLeft ℤ_[2] (b k * Ring.inverse z.1) ∘ₗ .fst _ _ _, fun h => by simp [Ring.inverse_mul_cancel _ h], by simp [unit]⟩

variable [StateTheory] [HeightAverageLaws] [NoisesExist] [Module.Finite ℤ_[2] B] [Module.Free ℤ_[2] Out] [Module.Finite ℤ_[2] Out]
  {y : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))} {z : I → S.A}

structure Partial (y : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))) (z : I → S.A) (L : List (Fin S.k))
    (Y : ∀ i, W.Flag (Res ℤ_[2] Out (S.n i))) : Prop where
  state : (W.generic I).State Y
  rk : (W.generic I).rk Y (fun _ => .id _) = (L.length + 1) * (W.generic I).rk y fun _ => .id _
  N (φ : W.Fibre I) : φ.N Y = (φ.N y).map (φ.hom fun i => S.dir e i (z i)) ⊔
    ⨆ l ∈ L, (φ.N y).map (φ.hom fun i => S.dir e i (S.unit l))

theorem partial_nil (h : (W.generic I).State y) (f : I → S.A →ₗ[ℤ_[2]] ℤ_[2]) (one : ∀ᶠ i in I.𝒰, f i (z i) = 1) :
    S.Partial e y z [] fun i => W.along (S.dir e i (z i)) (y i) := by
  have sm : I.Sample fun i => Res ℤ_[2] Out (S.n i) := Shtuka.sample_res S.modulus
  have r : ∀ᶠ i in I.𝒰, ∀ x, S.back e i (f i) (S.dir e i (z i) x) = x := one.mono fun i o x => by rw [back_dir, o, one_smul]
  have s := h.along sm (r.mono fun _ r => ⟨_, r⟩)
  refine ⟨s, ?_, fun φ => by simpa using N_along (state_in h φ) sm _ r⟩
  rw [← s.dim_N, N_along h sm _ r, (h.def_N.dim_map_eq_iff _).2 fun x _ z => Fibre.hom_injective
    (r.mono fun _ r => Function.LeftInverse.injective r) (z.trans (map_zero _).symm), h.dim_N]
  simp

theorem partial_foldr (h : (W.generic I).State y) (hz : ∀ᶠ i in I.𝒰, IsUnit (z i).1) {L : List (Fin S.k)} (nd : L.Nodup) :
    S.Partial e y z L fun i =>
      L.foldr (fun l acc => (W.along (S.dir e i (S.unit l)) (y i) + acc : GaussianFoundations.Flag _)) (W.along (S.dir e i (z i)) (y i)) := by
  choose f one zero using fun i => S.exists_dual (z i)
  induction L with
  | nil => exact S.partial_nil e h f (hz.mono one)
  | cons l L ih =>
    rw [List.nodup_cons] at nd
    have ih := ih nd.2
    let g (i) : S.A →ₗ[ℤ_[2]] ℤ_[2] := LinearMap.proj l ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2]) - (z i).2 l • f i
    have hg (i l') : g i (S.unit l') = if l = l' then 1 else 0 := by
      simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, zero]
      simp [unit, Pi.single_apply]
    have p := S.partial_nil e (z := fun _ => S.unit l) h g (.of_forall (by simp [hg]))
    refine ⟨state_add_generic p.state ih.state, (generic_rank_add p.state ih.state).trans ?_, fun φ => (N_add_eq_sup p.state ih.state ?_).trans ?_⟩
    · rw [p.rk, ih.rk]; simp; ring
    · rw [p.N, ih.N, eq_bot_iff]
      refine (inf_le_inf_left _ (a := (φ.hom fun i => S.back e i (g i)).ker) (sup_le ?_ (iSup₂_le fun l' hl => ?_))).trans ?_
      · rintro _ ⟨x, -, rfl⟩
        exact (Fibre.hom_hom ..).trans (Fibre.hom_eq_zero (hz.mono fun i u => AddMonoidHom.ext fun x => by
          simp [back_dir, g, one i u]) _)
      · rintro _ ⟨x, -, rfl⟩
        have : l ≠ l' := fun a => nd.1 (a ▸ hl)
        exact (Fibre.hom_hom ..).trans (Fibre.hom_eq_zero (.of_forall fun i => AddMonoidHom.ext fun x => by
          simp [back_dir, hg, this]) _)
      · simp only [List.not_mem_nil, iSup_false, iSup_bot, sup_bot_eq]
        rintro _ ⟨⟨x, -, rfl⟩, k⟩
        have : x = 0 := by
          rw [← show φ.hom _ _ = 0 from k, Fibre.hom_hom, Fibre.hom_ext (f' := fun _ => .id _) (by simp [back_dir, hg]), Fibre.hom_id]
        simp [this]
    · rw [p.N, ih.N]
      simp only [List.not_mem_nil, iSup_false, iSup_bot, sup_bot_eq, List.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      exact sup_left_comm ..

variable (h : (W.generic I).State y) (hz : ∀ᶠ i in I.𝒰, IsUnit (z i).1)
include h hz

theorem state_mark : (W.generic I).State fun i => S.mark e i (z i) (y i) :=
  (S.partial_foldr e h hz (List.nodup_finRange _)).state

theorem rk_mark : (W.generic I).rk (fun i => S.mark e i (z i) (y i)) (fun _ => .id _) =
    (S.k + 1) * (W.generic I).rk y fun _ => .id _ :=
  (S.partial_foldr e h hz (List.nodup_finRange _)).rk.trans (by simp)

theorem N_mark (φ : W.Fibre I) : (φ.N fun i => S.mark e i (z i) (y i)) =
    (φ.N y).map (φ.hom fun i => S.dir e i (z i)) ⊔ ⨆ l, (φ.N y).map (φ.hom fun i => S.dir e i (S.unit l)) :=
  ((S.partial_foldr e h hz (List.nodup_finRange _)).N φ).trans (by simp)

theorem mor_mark_vec : (W.generic I).Mor y (fun i => S.mark e i (z i) (y i)) fun i => S.dir e i (z i) :=
  (h.mor_iff (S.state_mark e h hz)).2 fun x hx => S.N_mark e h hz _ ▸ AddSubgroup.mem_sup_left ⟨x, hx, rfl⟩

theorem mor_mark_unit (l) : (W.generic I).Mor y (fun i => S.mark e i (z i) (y i)) fun i => S.dir e i (S.unit l) :=
  (h.mor_iff (S.state_mark e h hz)).2 fun x hx => S.N_mark e h hz _ ▸ AddSubgroup.mem_sup_right
    (AddSubgroup.mem_iSup_of_mem l ⟨x, hx, rfl⟩)

theorem mark_mor {φ : W.Fibre I} {Y : I → Type} [∀ i, AddCommGroup (Y i)] {T : ∀ i, W.Flag (Y i)}
    {f : ∀ i, Res ℤ_[2] Out (S.n i) →+ Y i} (t : φ.State T) (a : φ.Mor y T fun i => (f i).comp (S.dir e i (z i)))
    (b : ∀ l, φ.Mor y T fun i => (f i).comp (S.dir e i (S.unit l))) : φ.Mor (fun i => S.mark e i (z i) (y i)) T f := by
  refine ((state_in (S.state_mark e h hz) φ).mor_iff t).2 (show _ ≤ (φ.N T).comap (φ.hom f) from ?_)
  simp only [(state_in h φ).mor_iff t, ← Fibre.hom_hom] at a b
  simp only [S.N_mark e h hz, sup_le_iff, iSup_le_iff, AddSubgroup.map_le_iff_le_comap]
  exact ⟨a, b⟩

end Setting
end ShtukaTheory.Positive
