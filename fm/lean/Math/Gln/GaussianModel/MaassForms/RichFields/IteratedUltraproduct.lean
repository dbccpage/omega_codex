import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {I J ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] {L : Lin}

variable (𝒰) in
theorem FieldUltraproduct.exists_fEmb [Sited L] (Λ : ∀ {ι : Type} [Finite ι], (∀ i, (K i).Sub ι) → L.Sub ι)
    (inf : ∀ {ι : Type} [Finite ι] (X Y : ∀ i, (K i).Sub ι) [HasLim X] [HasLim Y], Λ (fun i => X i ⊓ Y i) = Λ X ⊓ Λ Y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ∀ i, (K i).Sub ι) [HasLim X], Λ (fun i => (X i).map f) = (Λ X).map f)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ∀ i, (K i).Sub κ) [HasLim X], Λ (fun i => (X i).comap f) = (Λ X).comap f)
    (copy : ∀ {ι : Type} [Finite ι] g (X : ∀ i, (K i).Sub ι) [HasLim X], Λ (fun i => perm g (X i)) = perm g (Λ X))
    (rank : ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], rk (Λ X) = rk (ulim 𝒰 X)) :
    ∃ σ : SitedFieldEmbedding (FieldUltraproduct 𝒰 K) L, ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], σ (ulim 𝒰 X) = Λ X := by
  have l {ι : Type} [Finite ι] (X Y : ∀ i, (K i).Sub ι) [HasLim X] [HasLim Y] (e : ulim 𝒰 X = ulim 𝒰 Y) : Λ X ≤ Λ Y := by
    rw [← excess_eq_zero₂, excess_eq_rank_sub_rank_inf₂, ← inf, rank, rank]; simp [e]
  obtain ⟨φ, h⟩ : ∃ φ : ∀ {ι : Type} [Finite ι], (FieldUltraproduct 𝒰 K).Sub ι → L.Sub ι,
      ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], φ (ulim 𝒰 X) = Λ X := by
    choose R s e using fun (ι : Type) [Finite ι] (Y : (FieldUltraproduct 𝒰 K).Sub ι) => exists_ultralimit_eq Y
    exact ⟨fun Y => Λ (R _ Y), fun X _ => le_antisymm (l _ _ (e ..)) (l _ _ (e ..).symm)⟩
  refine ⟨⟨⟨.mk' φ (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, fun g X => ?_⟩, h⟩ <;> obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  · obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; rw [← ultralimit_inf, h, h, h, inf]
  · rw [← ultralimit_map₂, h, h, map]
  · rw [← ultralimit_comap, h, h, comap]
  · exact (congrArg rk (h X)).trans (rank X)
  · change φ _ = perm g (φ _); rw [← ultralimit_perm, h, h, copy]

section
variable {𝒱 : Ultrafilter J} {f : J → I} (K)

theorem FieldUltraproduct.exists_reindex (t : Tendsto f 𝒱 𝒰) : ∃ σ : SitedFieldEmbedding (FieldUltraproduct 𝒰 K) (FieldUltraproduct 𝒱 fun j => K (f j)),
    ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], σ (ulim 𝒰 X) = ulim 𝒱 fun j => X (f j) := by
  have {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X] := HasLim.comp X f
  exact exists_fEmb 𝒰 (fun X => ulim 𝒱 fun j => X (f j)) (fun X Y _ _ => @ultralimit_inf _ _ _ _ _ _ _ _ (this X) (this Y))
    (fun m X _ => have := this X; ultralimit_map₂ _ m) (fun m X _ => have := this X; ultralimit_comap _ m) (fun g X _ => have := this X; ultralimit_perm _ g)
    fun X _ => have := this X; rk_ultralimit_eq ((tendsto_rk_ultralimit 𝒰 X).comp t)

def FieldUltraproduct.reindex (t : Tendsto f 𝒱 𝒰) : SitedFieldEmbedding (FieldUltraproduct 𝒰 K) (FieldUltraproduct 𝒱 fun j => K (f j)) := (exists_reindex K t).choose

@[simp] theorem FieldUltraproduct.reindex_ultralimit (t : Tendsto f 𝒱 𝒰) (X : ∀ i, (K i).Sub ι) [HasLim X] :
    reindex K t (ulim 𝒰 X) = ulim 𝒱 fun j => X (f j) := (exists_reindex K t).choose_spec X

@[simp] theorem FieldUltraproduct.reindex_ultrapowerDiagonal [Tensor L] (t : Tendsto f 𝒱 𝒰) (X : L.Sub ι) : reindex (fun _ => L) t (udiag 𝒰 L X) = udiag 𝒱 L X :=
  reindex_ultralimit _ t fun _ => X

end

variable {𝒱 : I → Ultrafilter J} {M : I → J → Lin} [∀ i j, Tensor (M i j)]

variable (𝒰 𝒱) in
def uiter : Ultrafilter (I × J) := 𝒰.bind fun i => (𝒱 i).map (i, ·)

@[simp] theorem eventually_uiter {p : I × J → Prop} : (∀ᶠ x in uiter 𝒰 𝒱, p x) ↔ ∀ᶠ i in 𝒰, ∀ᶠ j in 𝒱 i, p (i, j) := .rfl

theorem tendsto_fst_uiter : Tendsto Prod.fst (uiter 𝒰 𝒱 : Filter (I × J)) (𝒰 : Filter I) :=
  tendsto_iff_eventually.2 fun _ h => eventually_uiter.2 (h.mono fun _ h => .of_forall fun _ => h)

theorem tendsto_uiter {T : Type*} [TopologicalSpace T] {f : I × J → T} {g : I → T} {c : T} (h : ∀ i, Tendsto (fun j => f (i, j)) (𝒱 i) (𝓝 (g i)))
    (t : Tendsto g 𝒰 (𝓝 c)) : Tendsto f (uiter 𝒰 𝒱) (𝓝 c) :=
  tendsto_nhds.2 fun _ o m => (t.eventually_mem (o.mem_nhds m)).mono fun i m => h i (o.mem_nhds m)

instance [Unbounded (𝒰 : Filter I)] : Unbounded (uiter 𝒰 𝒱 : Filter (I × J)) := .of_tendsto tendsto_fst_uiter

instance [u : ∀ i, Unbounded (𝒱 i : Filter J)] : Unbounded (uiter 𝒰 𝒱 : Filter (I × J)) := by
  choose N h using fun i => (u i).out
  exact ⟨fun p => N p.1 p.2, tendsto_atTop.2 fun n => eventually_uiter.2 (.of_forall fun i => (h i).eventually_ge_atTop n)⟩

theorem HasLim.inner (X : ∀ p : I × J, (M p.1 p.2).Sub ι) [HasLim X] (i : I) : HasLim (K := M i) fun j => X (i, j) := .comp X (i, ·)

theorem HasLim.outer (𝒱 : I → Ultrafilter J) (X : ∀ p : I × J, (M p.1 p.2).Sub ι) [HasLim X] : HasLim fun i => ulim (𝒱 i) (K := M i) fun j => X (i, j) :=
  let ⟨_, c, o⟩ := exists_on X; .of_on c fun i => have := inner X i; on_ultralimit (.of_forall fun j => o (i, j))

namespace FieldUltraproduct

variable (𝒰 𝒱 M) in
theorem exists_iterate : ∃ σ : SitedFieldEmbedding (FieldUltraproduct (uiter 𝒰 𝒱) fun p => M p.1 p.2) (FieldUltraproduct 𝒰 fun i => FieldUltraproduct (𝒱 i) (M i)),
    ∀ {ι : Type} [Finite ι] (X : ∀ p : I × J, (M p.1 p.2).Sub ι) [HasLim X],
      σ (ulim _ X) = ulim 𝒰 fun i => ulim (𝒱 i) (K := M i) fun j => X (i, j) := by
  refine exists_fEmb (K := fun p : I × J => M p.1 p.2) _ (fun X => ulim 𝒰 fun i => ulim (𝒱 i) (K := M i) fun j => X (i, j)) (fun X Y _ _ => ?_) (fun f X _ => ?_) (fun f X _ => ?_)
    (fun g X _ => ?_) fun X _ => ?_ <;> have := HasLim.inner X <;> have := HasLim.outer 𝒱 X
  · have := HasLim.inner Y; have := HasLim.outer 𝒱 Y; simp
  iterate 3 simp
  exact (rk_ultralimit_eq (tendsto_uiter (fun i => tendsto_rk_ultralimit (𝒱 i) (K := M i) fun j => X (i, j)) (tendsto_rk_ultralimit 𝒰 _))).symm

variable (𝒰 𝒱 M) in
def iterate : SitedFieldEmbedding (FieldUltraproduct (uiter 𝒰 𝒱) fun p => M p.1 p.2) (FieldUltraproduct 𝒰 fun i => FieldUltraproduct (𝒱 i) (M i)) := (exists_iterate 𝒰 𝒱 M).choose

@[simp] theorem iterate_ultralimit (X : ∀ p : I × J, (M p.1 p.2).Sub ι) [HasLim X] :
    iterate 𝒰 𝒱 M (ulim _ X) = ulim 𝒰 fun i => ulim (𝒱 i) (K := M i) fun j => X (i, j) := (exists_iterate 𝒰 𝒱 M).choose_spec X

variable [∀ i j, Complete (M i j)] {F : ∀ i j, SubField (M i j)}

theorem image_iterate : (SubField.uprod (uiter 𝒰 𝒱) fun p => F p.1 p.2).image (iterate 𝒰 𝒱 M) = .uprod 𝒰 fun i => .uprod (𝒱 i) (F i) := by
  ext ι _ Z; constructor
  · rintro ⟨_, ⟨X, _, x, rfl⟩, rfl⟩
    exact ⟨_, .outer 𝒱 X, fun i => ⟨_, .inner X i, fun j => x (i, j), rfl⟩, (iterate_ultralimit X).symm⟩
  rintro ⟨Y, _, y, rfl⟩
  obtain ⟨S, c, o⟩ := HasLim.exists_on Y
  choose X _ x o e using fun i => exists_ultralimit_mem_on (y i) (o i)
  have : HasLim fun p : I × J => X p.1 p.2 := .of_on c fun _ => o ..
  exact ⟨_, ⟨_, this, fun _ => x .., rfl⟩, by simp [e]⟩

theorem surjective_iterate : (iterate 𝒰 𝒱 M).Surjective := fun Z => by
  have := image_iterate (𝒰 := 𝒰) (𝒱 := 𝒱) (M := M) (F := fun _ _ => ⊤)
  simp only [SubField.uprod_top] at this
  exact (this.ge (X := Z) trivial).imp fun _ h => h.2

variable (𝒰 𝒱 M) in
def flatten : SitedFieldEmbedding (FieldUltraproduct 𝒰 fun i => FieldUltraproduct (𝒱 i) (M i)) (FieldUltraproduct (uiter 𝒰 𝒱) fun p => M p.1 p.2) :=
  ((iterate 𝒰 𝒱 M).exists_lift (.id _) fun _ _ _ => (SitedFieldEmbedding.range_apply _).2 (surjective_iterate _)).choose

@[simp] theorem iterate_flatten (Y : (FieldUltraproduct 𝒰 fun i => FieldUltraproduct (𝒱 i) (M i)).Sub ι) : iterate 𝒰 𝒱 M (flatten 𝒰 𝒱 M Y) = Y :=
  ((iterate 𝒰 𝒱 M).exists_lift (.id _) fun _ _ _ => (SitedFieldEmbedding.range_apply _).2 (surjective_iterate _)).choose_spec Y

@[simp] theorem flatten_iterate (Y : (FieldUltraproduct (uiter 𝒰 𝒱) fun p => M p.1 p.2).Sub ι) : flatten 𝒰 𝒱 M (iterate 𝒰 𝒱 M Y) = Y :=
  (iterate 𝒰 𝒱 M).eq_iff.1 (iterate_flatten _)

@[simp] theorem flatten_ultralimit (X : ∀ i j, (M i j).Sub ι) [HasLim fun p : I × J => X p.1 p.2] :
    flatten 𝒰 𝒱 M (ulim 𝒰 fun i => ulim (𝒱 i) (X i)) = ulim _ fun p : I × J => X p.1 p.2 :=
  (iterate 𝒰 𝒱 M).eq_iff.1 (by rw [iterate_flatten, iterate_ultralimit])

@[simp] theorem uprod_iterate {Y : (FieldUltraproduct (uiter 𝒰 𝒱) fun p => M p.1 p.2).Sub ι} :
    SubField.uprod 𝒰 (fun i => .uprod (𝒱 i) (F i)) (iterate 𝒰 𝒱 M Y) ↔ SubField.uprod _ (fun p : I × J => F p.1 p.2) Y := by
  rw [← image_iterate]; simp

theorem uprod_flatten {Y : (FieldUltraproduct 𝒰 fun i => FieldUltraproduct (𝒱 i) (M i)).Sub ι} :
    SubField.uprod _ (fun p : I × J => F p.1 p.2) (flatten 𝒰 𝒱 M Y) ↔ SubField.uprod 𝒰 (fun i => .uprod (𝒱 i) (F i)) Y := by
  rw [← uprod_iterate, iterate_flatten]

end FieldUltraproduct
end Maass
