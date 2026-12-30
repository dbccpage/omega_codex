import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.DefinableDimension
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.TestSubgroups

noncomputable section

open FontaineMazurTheory.Traces Function AddSubgroup

namespace FontaineMazurTheory.Fine.Elements

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β)
  {A B C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, Finite (B i)] [∀ i, AddCommGroup (C i)] {Z Z' : ∀ i, (P i).Point (A i)} {W : ∀ i, (P i).Point (B i)}
  {ι : ∀ i, A i →+ B i}

theorem _root_.FontaineMazurTheory.Fine.Scale.Arrow.map_mem {E : Elements S β} {θ : ∀ i, A i → B i} (h : S.Arrow θ Z W)
    (f : ∀ i, A i →+ B i) {x} (mem : x ∈ E.group Z) (e : ∀ i a, θ i a = f i a := by intros; first | rfl | simp) :
    E.map f x ∈ E.group W := E.map_mem_group f (h.congr e) mem

theorem group_mono (h : S.Arrow (fun _ a => a) Z Z') : E.group Z ≤ E.group Z' := fun x mem => by
  simpa using h.map_mem (fun _ => .id _) mem

theorem group_sum_of_arrow (h : S.Arrow (fun _ a => a) Z Z) (k : S.Arrow (fun _ a => a) W W) :
    (E.group fun i => (P i).sum (Z i) (W i)) = E.prod (E.group Z) (E.group W) := by
  refine le_antisymm (fun x mem => ⟨h.fst.map_mem (fun _ => .fst _ _) mem, k.snd.map_mem (fun _ => .snd _ _) mem⟩)
    fun x mem => ?_
  rw [← E.pair_fst_snd x]
  exact add_mem ((h.prod .zero).map_mem (fun _ => .inl _ _) mem.1)
    ((Scale.Arrow.zero.prod k).map_mem (fun _ => .inr _ _) mem.2)

@[simp] theorem group_sum [h : S.IsCrudeSubgroup₂ Z] [k : S.IsCrudeSubgroup₂ W] :
    (E.group fun i => (P i).sum (Z i) (W i)) = E.prod (E.group Z) (E.group W) := E.group_sum_of_arrow h.self k.self

theorem group_relabel (h : S.Arrow (fun _ a => a) Z Z) (e : ∀ i, A i ≃+ B i) :
    (E.group fun i => (P i).relabel (e i).toEquiv (Z i)) = (E.group Z).map (E.map fun i => (e i : A i →+ B i)) :=
  le_antisymm (fun x mem => ⟨_, (h.relabel_left fun i => (e i).toEquiv).map_mem (fun i => (e i).symm) mem,
    E.map_map_eq_self (by simp) x⟩)
    (map_le_iff_le_comap.2 fun _ mem => (h.relabel_right fun i => (e i).toEquiv).map_mem _ mem)

theorem group_eq_of_dist (h : S.Arrow (fun _ a => a) Z Z) (k : S.Short fun i => dist (Z i) (Z' i)) :
    E.group Z = E.group Z' := le_antisymm (E.group_mono (h.near_right k)) (E.group_mono (h.near_left k))

variable (ι W) in
def groupOn : AddSubgroup (E.El A) := (E.group W).comap (E.map ι)

@[simp] theorem mem_groupOn {x} : x ∈ E.groupOn W ι ↔ E.map ι x ∈ E.group W := .rfl

@[simp] theorem groupOn_id : (E.groupOn Z fun _ => .id _) = E.group Z := by ext; simp

variable [S.Moderate A]

instance [h : S.IsCrudeSubgroupOn ι W] : E.IsDef (E.groupOn W ι) := ⟨(E.group' h).1⟩

instance [h : S.IsCrudeSubgroup₂ Z] : E.IsDef (E.group Z) := by
  have := h.on fun _ => .id _
  rw [← groupOn_id]; infer_instance

theorem dim_groupOn (h : S.IsCrudeSubgroupOn ι W) (inj : ∀ i, Injective (ι i)) :
    E.dim (E.groupOn W ι) = E.value fun i => (β i).pair ((P i).subgroupPointNoise (ι i).range) (W i) :=
  (E.group' h).2.trans (by simp [fun i => (AddMonoidHom.ker_eq_bot_iff _).2 (inj i)])

theorem dim_groupOn_inf_ker (h : S.IsCrudeSubgroupOn ι W) (inj : ∀ i, Injective (ι i)) (f : ∀ i, A i →+ C i) :
    E.dim (E.groupOn W ι ⊓ (E.map f).ker) =
      E.value fun i => (β i).pair ((P i).subgroupPointNoise ((f i).ker.map (ι i))) (W i) := by
  have k := E.dim_groupOn (h.of_range (fun i => (ι i).comp (f i).ker.subtype) fun _ a => ⟨a, rfl⟩)
    fun i => (inj i).comp (subtype_injective _)
  have e := E.dim_comap (E.groupOn W ι) (E.map fun i => (f i).ker.subtype)
  rw [(AddMonoidHom.ker_eq_bot_iff _).2 (E.map_injective fun _ => subtype_injective _), dim_bot, add_zero,
    E.range_map_eq_ker (g := f) (by simp), inf_comm] at e
  simp only [AddMonoidHom.range_comp, range_subtype] at k
  rw [← e, ← k]
  congr 1; ext; simp

variable (Z Z') [h : S.IsCrudeSubgroup₂ Z] [S.IsCrudeSubgroup₂ Z']

theorem dim_group_inf_ker (f : ∀ i, A i →+ C i) :
    E.dim (E.group Z ⊓ (E.map f).ker) = E.value fun i => (β i).pair ((P i).noise (f i)) (Z i) := by
  simpa [Points.subgroupPointNoise_ker] using E.dim_groupOn_inf_ker (h.on fun _ => .id _) (fun _ => injective_id) f

theorem dim_group_inf_range [∀ i, Finite (C i)] [S.Moderate C] (f : ∀ i, C i →+ A i) :
    E.dim (E.group Z ⊓ (E.map f).range) = E.value fun i => (β i).pair ((P i).subgroupPointNoise (f i).range) (Z i) := by
  rw [E.range_map_eq_ker (g := fun i => QuotientAddGroup.mk' (f i).range) (by simp), dim_group_inf_ker]
  rfl

theorem dim_group_inf_group : E.dim (E.group Z ⊓ E.group Z') =
    E.value fun i => (β i).pair ((P i).noise fun a : A i × A i => a.2 - a.1) ((P i).sum (Z i) (Z' i)) := by
  refine Eq.trans ?_ (E.dim_group_inf_ker (fun i => (P i).sum (Z i) (Z' i)) fun i => .snd (A i) _ - .fst _ _)
  refine .symm (E.dim_eq_of_bijOn _ _ E.fst ?_ ?_ ?_) <;>
    simp [E.forall_pair, E.exists_pair, sub_eq_zero] <;> aesop

theorem group_eq_of_gap (k : S.Short fun i => (β i).gap (Z i) (Z' i)) : E.group Z = E.group Z' := by
  have small := k.mul (g := fun i => ‖(P i).noise fun a : A i × A i => a.2 - a.1‖) <|
    (Scale.Moderate.bounded (S := S) (A := fun i => A i × A i)).mono fun i =>
      ((P i).norm_noise_sq (isUniform_addMonoidHom (AddMonoidHom.snd (A i) _ - AddMonoidHom.fst _ _))).trans_le
        (sub_le_self _ (logRange_nonneg _))
  have a : E.dim (E.group Z ⊓ E.group Z) = E.dim (E.group Z ⊓ E.group Z') := by
    simp only [dim_group_inf_group]
    exact E.value_eq small fun i => ((β i).abs_pair_sub_le_gap ..).trans <| (mul_comm ..).trans_le <|
      mul_le_mul_of_nonneg_right ((β i).gap_sum_right_le ..) (EuclideanCone.norm_nonneg _)
  have b : E.dim (E.group Z ⊓ E.group Z') = E.dim (E.group Z' ⊓ E.group Z') := by
    simp only [dim_group_inf_group]
    exact E.value_eq small fun i => ((β i).abs_pair_sub_le_gap ..).trans <| (mul_comm ..).trans_le <|
      mul_le_mul_of_nonneg_right ((β i).gap_sum_left_le ..) (EuclideanCone.norm_nonneg _)
  rw [inf_idem] at a b
  exact (E.eq_of_le_of_dim_le inf_le_left a.le).symm.trans (E.eq_of_le_of_dim_le inf_le_right b.ge)

theorem group_eq_of_short_disagreement (k : S.Short fun i => (β i).dis (Z i) (Z' i)) : E.group Z = E.group Z' :=
  E.group_eq_of_gap Z Z' (k.mono (fun i => (β i).gap_nonneg ..) fun i => (β i).gap_le_localDistance ..)

variable [∀ i, (β i).IsLocal]

theorem dim_group : E.dim (E.group Z) = -E.value fun i => (P i).mass (Z i) := by
  have e i : (AddMonoidHom.id (A i)).range = ⊤ := AddMonoidHom.range_eq_top.2 surjective_id
  simpa [e] using E.dim_groupOn (h.on fun _ => .id _) fun _ => injective_id

theorem dim_map_group (f : ∀ i, A i →+ C i) :
    E.dim ((E.group Z).map (E.map f)) = -E.value fun i => (β i).pair ((P i).info (f i)) (Z i) := by
  have k := (E.map' f (IsDef.out (X := E.group Z))).2
  simp only [dim_group_inf_ker, dim_group, Points.Pairing.noise_pair_infoSubWhole_eq_sub_mass, Scale.Ruler.value_sub] at k
  linarith

@[simp] theorem group_zero : (E.group fun i => (0 : (P i).Point (A i))) = ⊥ :=
  (E.dim_nonpos_iff _).1 (by simp [dim_group])

theorem group_subgroupPointNoise_ker [S.Moderate C] (f : ∀ i, A i →+ C i) :
    (E.group fun i => (P i).subgroupPointNoise (f i).ker) = (E.map f).ker := by
  refine E.eq_of_le_of_dim_le ((E.le_iff_dim_le ..).2 ?_) ?_ <;>
    simp [dim_group, dim_group_inf_ker, dim_ker_map, ← Points.subgroupPointNoise_ker, Points.norm_subgroupPointNoise_sq]

end FontaineMazurTheory.Fine.Elements
