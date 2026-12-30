import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Multiplicativity

noncomputable section
namespace SteinbergRankThree.Lam.IsProduct
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ I : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂} {j₁ : Cocycle σ P₁ Γ₁}
  {j₂ : Cocycle σ P₂ Γ₂} {ρ₂ : σ → H₂ → P₂ → ℝ≥0} (h : IsProduct e L L₁ L₂) (T : L₂.Source j₂) {r : L.Fun} {s : L₁.Fun}

def encode : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L₁.Fun := ∑ w ∈ T.points, L₁.left (T.inv w) ∘ₗ h.slice w

variable {T} (d : Disjoint T.sites L₁.allSites)
include d

theorem _root_.SteinbergRankThree.Lam.Label.Source.isOff : IsOff L₁.allSites T.sec := fun w => (T.on_sec w).mono d.subset_compl_right

theorem encode_apply (r y) : h.encode T r y = ∑ w ∈ T.points, T.inv w * r (e.leaf.pair y w) := by
  simp [encode, (Cuts.off ((T.on_inv _).mono d.subset_compl_right)).left_apply]

theorem encode_tens {t : L₂.Fun} (o : IsOff L₁.allSites t) (s y) : h.encode T (h.tens t s) y = T.code t * s y := by
  simp [h.encode_apply d, h.tens_apply o, T.code_apply, Finset.sum_mul, mul_assoc]

theorem encode_sec (f : T.proj = 1) (s) : h.encode T (h.tens T.sec s) = s := Jets.Fun.ext fun y => by
  rw [h.encode_tens d (T.isOff d), ← Label.Source.proj, f, one_mul]

variable [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] [IsLamination P₂ Γ₂ H₂]

theorem sec_encode (m : r ∈ L.sections (e.cocycle j₁ j₂)) : h.tens T.sec (h.encode T r) = r := Jets.Fun.ext fun z => by
  simpa [h.tens_apply (T.isOff d), h.encode_apply d] using congr($(T.generates ((h.mem_sections.1 m).2 (e.leaf.fst z))) (e.leaf.snd z))

theorem exists_encode_mem (f : IsNefApproximable j₂ ρ₂) :
    ∃ t, ∀ {j₁ ρ₁}, IsNefApproximable j₁ ρ₁ → ∀ r ∈ L.lat (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂), h.encode T r ∈ L₁.lat j₁ (bulk t * ρ₁) := by
  obtain ⟨n, v, o, g⟩ := L₂.exists_openLat f (L₁.countable.union (Finset.countable_toSet _)) h.disjoint.symm
  obtain ⟨t, l⟩ := (eventually_all.2 fun k => (tendsto_rpow_atTop_of_base_gt_one _ Torus.one_lt).eventually_ge_atTop ‖T.code (v k)‖).exists
  refine ⟨t, fun {j₁ ρ₁} k r m => ?_⟩
  rw [h.kunneth k f o g] at m
  refine (iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun s m => ?_ : _ ≤ (L₁.lat j₁ (bulk t * ρ₁)).comap ((h.encode T).restrictScalars _)) m
  have u := T.on_code d.subset_compl_right (o k)
  exact Set.mem_of_eq_of_mem (s := L₁.lat j₁ _) (Jets.Fun.ext fun y => (h.encode_tens d (o k) s y).trans ((Cuts.off u).left_apply ..).symm)
    (L₁.left_mem_lat (Cuts.avoids_self u) (l k) m)

theorem exists_sec_mem (w : IsMetric ρ₂) (k : j₂.Keeps ρ₂) :
    ∃ t, ∀ {j₁ ρ₁}, IsNefApproximable j₁ ρ₁ → ∀ s ∈ L₁.lat j₁ ρ₁, h.tens T.sec s ∈ L.lat (e.cocycle j₁ j₂) (bulk t * e.weight ρ₁ ρ₂) := by
  obtain ⟨t, m⟩ := (L₂.mem_T_iff_lat w.1 (Akin.refl _ 1 one_pos)).1 ((L₂.T_eq_sections w k).ge T.sec_mem)
  refine ⟨t, fun f s n => ?_⟩
  convert h.tens_mem_lat (T.isOff d) f.near ((IsNefApproximable.bulk (Γ := Γ₂) t).near.mul w.1.near) n m using 2
  exact funext₃ fun _ _ _ => mul_left_comm ..

theorem scalar_sec (c : Sect P₁ Γ₁ H₁) {w} (p : 0 < w) (s) : (e.proj.sect c).scalar L.toCuts w (h.tens T.sec s) = h.tens T.sec (c.scalar L₁.toCuts w s) :=
  (h.lifts_scalar (c.isScalar p)).tens (T.isOff d) (Label.mem_sections.1 T.sec_mem).1 s

theorem symbol_sec {S} (c : Symbol K S) {g : Equiv.Perm Site} (k : Disjoint (g '' S) L.allSites) (k' : Disjoint (g '' S) T.sites) {y} (f : IsFn ⊥ y) (s) :
    c.act L.toJets g (fun z => y (e.leaf.fst z)) (h.tens T.sec s) = h.tens T.sec (c.act L₁.toJets g y s) := h.ext fun w => by
  rw [h.slice_symbol c k f, h.slice_tens (T.isOff d), h.slice_tens (T.isOff d)]
  exact congr($((c.commute_left (S := L₁.allSites ∪ g '' S) ((T.on_sec w).mono (d.union_right k'.symm).subset_compl_right) Set.subset_union_left
    Set.subset_union_right (k.mono_right h.subset) y).symm.eq) s)

end SteinbergRankThree.Lam.IsProduct
