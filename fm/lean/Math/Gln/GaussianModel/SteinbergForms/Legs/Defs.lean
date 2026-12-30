import Gln.GaussianModel.MaassForms.TwoLegs.Square.Kernels
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology

abbrev remote (Z : Flow) : Filter Z := comap Z.pos atTop

instance (Z : Flow) : (remote Z).NeBot := NeBot.comap_of_surj inferInstance fun t => ⟨_, Z.pos_real t⟩

theorem tendsto_real_remote (Z : Flow) : Tendsto Z.real atTop (remote Z) := tendsto_comap_iff.2 (tendsto_id.congr (by simp))

theorem tendsto_mul_remote {Z : Flow} (a b : Z) : Tendsto (a * · * b) (remote Z) (remote Z) := tendsto_comap_iff.2 <| by
  simpa [Function.comp_def, Z.pos_mul] using tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ (tendsto_comap (f := Z.pos)))

variable {L Ω Ω' : Lin} [World L] {Θ : Integers.Theta L} {Z Z' : Flow} {N : Cover Θ Z} {M : Cover Θ Z'} {ι : Type} [Finite ι] {X Y : L.Sub ι}

structure Legs (N : Cover Θ Z) (Ω : Lin) [Sited Ω] where
  fst : PartialFieldEmb N.field Ω
  snd : PartialFieldEmb N.field Ω
  tendsto {ι : Type} [Finite ι] {X Y : L.Sub ι} : N.field X → N.field Y → Tendsto (fun z => rk (X ⊓ N.act z Y)) (remote Z) (𝓝 (rk (fst X ⊓ snd Y)))

namespace Legs
section
variable [Sited Ω] [Sited Ω'] (E : Legs N Ω)

def field : SubField Ω := E.fst.range ⊔ E.snd.range

theorem fst_mem (x : N.field X) : E.field (E.fst X) := SubField.sup_left (E.fst.range_self x)
theorem snd_mem (x : N.field X) : E.field (E.snd X) := SubField.sup_right (E.snd.range_self x)

theorem field_le {k : SubField Ω} : E.field ≤ k ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → k (E.fst X) ∧ k (E.snd X) :=
  ⟨fun h _ _ _ x => ⟨h (E.fst_mem x), h (E.snd_mem x)⟩, fun h => sup_le (E.fst.range_le.2 fun _ _ _ x => (h x).1) (E.snd.range_le.2 fun _ _ _ x => (h x).2)⟩

theorem snd_neutral (x : Neutral X) : E.snd X = E.fst X := by
  have m := N.act.constants_le x
  have h := E.tendsto m m
  simp only [N.act.const _ x, inf_idem, tendsto_const_nhds_iff] at h
  exact (eq_of_le_of_rk_le inf_le_right (by rw [← h, E.snd.rk_eq m])).symm.trans (eq_of_le_of_rk_le inf_le_left (by rw [← h, E.fst.rk_eq m]))

@[simps] def map (j : SitedFieldEmbedding Ω Ω') : Legs N Ω' := ⟨j.compPartialFieldEmb E.fst, j.compPartialFieldEmb E.snd, fun x y => by
  simpa only [SitedFieldEmbedding.compPartialFieldEmb_apply, ← Hom.map_inf, Emb.rk_eq] using E.tendsto x y⟩

@[simps] def restrict [HasCopies L] (l : M.field ≤ N.field) : Legs M Ω := ⟨E.fst.restrict l, E.snd.restrict l, fun {_ _ X Y} x y => by
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts N M l
  have e : remote Z' = (remote Z).map f := by
    rw [remote, remote, show Z.pos = Z'.pos ∘ f from funext fun z => (r.pos_eq z).symm, ← Filter.comap_comap, map_comap_of_surjective r.surjective]
  simpa [e, Function.comp_def, r.act_eq _ y] using E.tendsto (l x) (l y)⟩

def shift (u : Z × Z) : Legs N Ω := ⟨E.fst.comp (N.act u.1) fun _ _ _ => N.act.mem _, E.snd.comp (N.act u.2) fun _ _ _ => N.act.mem _, fun {_ _ X Y} x y =>
  ((E.tendsto (N.act.mem u.1 x) (N.act.mem u.2 y)).comp (tendsto_mul_remote u.2⁻¹ u.1)).congr fun z => by
    rw [Function.comp, ← N.act.mul_apply _ _ y, mul_assoc, mul_inv_cancel_left, N.act.mul_apply _ _ y, ← (N.act u.1).map_inf x (N.act.mem z y),
      (N.act u.1).rk_eq (N.field.inf x (N.act.mem z y))]⟩

@[simp] theorem shift_fst (u) : (E.shift u).fst X = E.fst (N.act u.1 X) := rfl
@[simp] theorem shift_snd (u) : (E.shift u).snd X = E.snd (N.act u.2 X) := rfl

theorem ext {k k' : SubField Ω} (σ : PartialFieldEmb k Ω') (τ : PartialFieldEmb k' Ω') (l : E.field ≤ k) (l' : E.field ≤ k')
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → σ (E.fst X) = τ (E.fst X) ∧ σ (E.snd X) = τ (E.snd X)) {A : Ω.Sub ι} (a : E.field A) : σ A = τ A :=
  (PartialFieldEmb.equalizer_apply.1 (E.field_le.2 (fun _ _ _ x => ⟨PartialFieldEmb.equalizer_apply.2 ⟨⟨l (E.fst_mem x), l' (E.fst_mem x)⟩, (h x).1⟩,
    PartialFieldEmb.equalizer_apply.2 ⟨⟨l (E.snd_mem x), l' (E.snd_mem x)⟩, (h x).2⟩⟩) a)).2

variable [Complete Ω'] (E' : Legs N Ω')

theorem exists_transfer : ∃ τ : PartialFieldEmb E.field Ω', ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → τ (E.fst X) = E'.fst X ∧ τ (E.snd X) = E'.snd X := by
  obtain ⟨τ, a, b⟩ := PartialFieldEmb.exists_sup (E'.fst.comp E.fst.symm fun _ _ _ => E.fst.symm_mem) (E'.snd.comp E.snd.symm fun _ _ _ => E.snd.symm_mem) (by
    rintro ι _ _ _ ⟨Y, y, rfl⟩ ⟨X, x, rfl⟩
    rw [PartialFieldEmb.comp_apply, PartialFieldEmb.comp_apply, E.snd.symm_apply_apply y, E.fst.symm_apply_apply x, inf_comm, inf_comm (E.snd Y)]
    exact tendsto_nhds_unique (E'.tendsto x y) (E.tendsto x y))
  exact ⟨τ, fun _ _ _ x => ⟨(a (E.fst.range_self x)).trans (by simp [x]), (b (E.snd.range_self x)).trans (by simp [x])⟩⟩

def transfer : PartialFieldEmb E.field Ω' := (E.exists_transfer E').choose

@[simp] theorem transfer_fst (x : N.field X) : E.transfer E' (E.fst X) = E'.fst X := ((E.exists_transfer E').choose_spec x).1
@[simp] theorem transfer_snd (x : N.field X) : E.transfer E' (E.snd X) = E'.snd X := ((E.exists_transfer E').choose_spec x).2

theorem transfer_mem {A : Ω.Sub ι} (a : E.field A) : E'.field (E.transfer E' A) :=
  ((E.field_le (k := (E.transfer E').preimage E'.field)).2 (fun _ _ _ x =>
    ⟨⟨E.fst_mem x, by simpa [x] using E'.fst_mem x⟩, E.snd_mem x, by simpa [x] using E'.snd_mem x⟩) a).2

variable [Complete Ω]

def act : PAction (Z × Z) E.field :=
  have mem {ι : Type} [Finite ι] (u) {A : Ω.Sub ι} (a : E.field A) : E.field (E.transfer (E.shift u) A) :=
    (E.shift u).field_le.2 (fun _ _ _ x => ⟨E.fst_mem (N.act.mem _ x), E.snd_mem (N.act.mem _ x)⟩) (E.transfer_mem _ a)
  { toFun u := E.transfer (E.shift u)
    mem := mem
    one_apply := E.ext _ (.refl E.field) le_rfl le_rfl fun _ _ _ x => by simp [x, N.act.one_apply]
    mul_apply u v _ := E.ext _ ((E.transfer (E.shift v)).comp (E.transfer (E.shift u)) fun _ _ _ => mem u) le_rfl le_rfl fun _ _ _ x => by
      simp only [PartialFieldEmb.comp_apply, transfer_fst _ _ x, transfer_snd _ _ x, shift_fst, shift_snd, transfer_fst _ _ (N.act.mem _ x), transfer_snd _ _ (N.act.mem _ x)]
      exact ⟨congrArg _ (N.act.mul_apply _ _ x), congrArg _ (N.act.mul_apply _ _ x)⟩
    continuous a := (PartialFieldEmb.continuity_apply.1 (E.field_le.2 (fun _ _ _ x =>
      ⟨PartialFieldEmb.continuity_apply.2 ⟨E.fst_mem x, by simpa [x] using E.fst.continuous (fun _ => N.act.mem _ x) ((N.act.continuous x).comp continuous_fst)⟩,
        PartialFieldEmb.continuity_apply.2 ⟨E.snd_mem x, by simpa [x] using E.snd.continuous (fun _ => N.act.mem _ x) ((N.act.continuous x).comp continuous_snd)⟩⟩) a)).2 }

@[simp] theorem act_fst (u) (x : N.field X) : E.act u (E.fst X) = E.fst (N.act u.1 X) := E.transfer_fst _ x
@[simp] theorem act_snd (u) (x : N.field X) : E.act u (E.snd X) = E.snd (N.act u.2 X) := E.transfer_snd _ x
end

@[simps] def ultra (N : Cover Θ Z) [HasCopies L] {I : Type} (𝒰 : Ultrafilter I) (z : I → Z) (h : Tendsto z 𝒰 (remote Z)) : Legs N (FieldUltrapower 𝒰 L) where
  fst := (udiag 𝒰 L).toPartialFieldEmb _
  snd := .ulim 𝒰 fun i => N.act (z i)
  tendsto {_ _ X Y} x y := by
    obtain ⟨e, t⟩ := Maass.Legs.Square.exists_tendsto_excess N x y
    have t : Tendsto (fun z => rk (X ⊓ N.act z Y)) (remote Z) (𝓝 (rk X - e)) := by simpa [excess_eq_rank_sub_rank_inf₂] using t.const_sub (rk X)
    have := PartialFieldEmb.hasLim (fun i => N.act (z i)) y
    rwa [SitedFieldEmbedding.toPartialFieldEmb_apply, PartialFieldEmb.ultralimit_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf, rk_ultralimit_eq (t.comp h)]

variable (N) [HasCopies L]

def along : Legs N (FieldUltrapower (hyperfilter ℕ) L) :=
  ultra N _ (fun n : ℕ => Z.real n) (((tendsto_real_remote Z).comp tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop)
end Legs

variable (N) [HasCopies L]

def LegField : Lin := (Legs.along N).field.lin

instance : Tensor (LegField N) := inferInstanceAs (Tensor (SubField.lin _))
instance : Complete (LegField N) := inferInstanceAs (Complete (SubField.lin _))

def legs : Legs N (LegField N) :=
  let E := Legs.along N
  ⟨E.field.toLin.comp E.fst fun _ _ _ => E.fst_mem, E.field.toLin.comp E.snd fun _ _ _ => E.snd_mem, fun x y => by
    convert E.tendsto x y using 2
    let j : PartialFieldEmb E.field (LegField N) := E.field.toLin
    exact (congrArg rk (j.map_inf (E.fst_mem x) (E.snd_mem y)).symm).trans (j.rk_eq (E.field.inf (E.fst_mem x) (E.snd_mem y)))⟩

@[simp] theorem legs_field : (legs N).field = ⊤ := by
  let E := Legs.along N
  let j : SitedFieldEmbedding (LegField N) _ := E.field.incl
  have l : E.field ≤ (legs N).field.image j := E.field_le.2 fun _ _ _ x =>
    ⟨⟨_, (legs N).fst_mem x, E.field.incl_toLin (E.fst_mem x)⟩, _, (legs N).snd_mem x, E.field.incl_toLin (E.snd_mem x)⟩
  refine top_unique fun ι _ A _ => ?_
  obtain ⟨B, b, e⟩ := l (E.field.incl_mem A)
  exact j.eq_iff.1 e ▸ b

variable {N}

def Legs.emb [Sited Ω] [Complete Ω] (E : Legs N Ω) : SitedFieldEmbedding (LegField N) Ω := ((legs N).transfer E).after (.id _) (by simp)

@[simp] theorem Legs.emb_fst [Sited Ω] [Complete Ω] (E : Legs N Ω) (x : N.field X) : E.emb ((legs N).fst X) = E.fst X := transfer_fst _ _ x
@[simp] theorem Legs.emb_snd [Sited Ω] [Complete Ω] (E : Legs N Ω) (x : N.field X) : E.emb ((legs N).snd X) = E.snd X := transfer_snd _ _ x

@[simp] theorem Legs.range_emb [Sited Ω] [Complete Ω] (E : Legs N Ω) : E.emb.range = E.field :=
  le_antisymm (E.emb.range_le.2 fun _ _ _ => transfer_mem _ _ (by simp)) (E.field_le.2 fun _ _ _ x => ⟨⟨_, trivial, E.emb_fst x⟩, _, trivial, E.emb_snd x⟩)

def Tends {I : Type} (l : Filter I) (z : I → Z) (A : I → L.Sub ι) (B : (LegField N).Sub ι) : Prop :=
  ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (X : L.Sub (κ ⊕ ι)) (Y : L.Sub κ), N.field X ∧ N.field Y ∧
    dist B (((legs N).fst X).relImage ((legs N).snd Y)) < ε ∧ ∀ᶠ i in l, dist (A i) (X.relImage (N.act (z i) Y)) < ε

end SteinbergForms
