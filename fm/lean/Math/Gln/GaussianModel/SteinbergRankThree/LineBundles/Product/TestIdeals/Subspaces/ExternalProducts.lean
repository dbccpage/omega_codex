import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Subspaces.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Basic
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Kernels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Equiv Function MeasureTheory MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {g : Perm Site}

namespace Label.Source

variable {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] [IsLamination P₂ Γ₂ H₂] {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H}
  {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂} {j : Cocycle σ P Γ} {j₁ : Cocycle σ P₁ Γ₁} {j₂ : Cocycle σ P₂ Γ₂}
  (T : L.Source j) (T₁ : L₁.Source j₁) (T₂ : L₂.Source j₂)

theorem sub_of_copy {f} (h : IsCopy f g L L₁) (e : T₁.sec = h.equiv T.sec) (s : T₁.space = perm g T.space) (A) :
    T₁.sub (h.equiv.sub A) = perm g (T.sub A) := by
  have r (a : Bop K) : (Bop.val (g • a)).range = perm g (Bop.val a).range := by simp
  have m (a : Bop K) : g • a ∈ (h.equiv.sub A).comap T₁.decode ↔ a ∈ A.comap T.decode := by
    rw [Submodule.mem_comap, Submodule.mem_comap, ← h.equiv.mem_sub]; simp [e]
  rw [sub_eq, sub_eq, Hom.map_inf, s]
  refine congrArg _ (eq_of_forall_ge_iff fun X => ?_)
  rw [← perm_perm_inv g X, (perm g).le_iff, opSpan_le_iff, opSpan_le_iff, (MulAction.surjective g).forall]
  simp only [m, r, (perm g).le_iff]

private theorem slices_mem (h : IsProduct e L L₁ L₂) (d : Disjoint T₂.sites T₁.sites) (k : ∀ y w, T.sec (e.leaf.pair y w) = T₁.sec y * T₂.sec w) (ρ x) :
    (∀ w, h.slice w (T.decode x) ∈ L₁.T j₁ ρ) ↔ T₁.decode (T₂.proj * x) ∈ L₁.T j₁ ρ := by
  have s (w) : h.slice w (T.decode x) = T₁.decode (T₂.sec w * x) := by ext1; simp [k, mul_assoc]
  have l {a x : Bop K} (o : a.On T₂.sites) (m : T₁.decode x ∈ L₁.T j₁ ρ) : T₁.decode (a * x) ∈ L₁.T j₁ ρ := by
    have v : L₁.Avoids a := ⟨_, o, d.mono_right (Set.union_subset T₁.label_subset T₁.chart_subset)⟩
    have : T₁.decode (a * x) = L₁.left a (T₁.decode x) := by ext1 z; simp [v.off.left_apply, mul_assoc, (o.commute (T₁.on_sec z) d).left_comm]
    obtain ⟨t, b⟩ := a.exists_divisible
    rw [← span_lat] at m
    refine this ▸ (Submodule.span_le (p := (L₁.T j₁ ρ).comap (L₁.left a))).2 (fun s m => ?_) m
    exact mem_T_iff_dilate.2 ⟨t, by simpa [← mul_assoc, ← bulk_add] using (dilate_mem_lat (t := t)).2 (left_mem_lat v (Bop.norm_le_iff.2 b) m)⟩
  simp only [s]
  refine ⟨fun m => ?_, fun m w => ?_⟩
  · simp only [proj, code_apply, Finset.sum_mul, map_sum, mul_assoc]; exact sum_mem fun w _ => l (T₂.on_inv w) (m w)
  · have : T₂.sec w * T₂.proj = T₂.sec w := congr($T₂.proj_smul_sec w)
    simpa only [← mul_assoc, this] using l (T₂.on_sec w) m

theorem sub_of_product (h : IsProduct e L L₁ L₂) (d : Disjoint T₁.sites T₂.sites) (k : ∀ z, T.sec z = T₁.sec (e.leaf.fst z) * T₂.sec (e.leaf.snd z))
    (s : T.space = T₁.space ⊓ T₂.space) {ρ₁ ρ₂} (f : IsNefApproximable j₁ ρ₁) (w : IsNearWeight ρ₂) :
    T.sub (L.T (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂)) = T₁.sub (L₁.T j₁ ρ₁) ⊓ T₂.sub (L₂.T j₂ ρ₂) := by
  have : (L.T (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂)).comap T.decode =
      ((L₁.T j₁ ρ₁).comap T₁.decode).comap (T₂.proj • .id) ⊓ ((L₂.T j₂ ρ₂).comap T₂.decode).comap (T₁.proj • .id) := SetLike.ext fun x =>
    (h.mem_T f w).trans (and_congr (slices_mem T T₁ T₂ h d.symm (by simp [k]) ρ₁ x)
      (slices_mem T T₂ T₁ h.symm d (fun w y => by simpa [k] using ((T₁.on_sec y).commute (T₂.on_sec w) d).eq) ρ₂ x))
  have p {a : Bop K} (i : a * a = a) {x} : x ∈ (Bop.val a).range → Bop.val a x = x := by
    rw [Lin.Map.mem_image]; rintro ⟨y, -, rfl⟩; exact congr($((map_mul ..).symm.trans (congrArg Bop.val i)) y)
  rw [sub_eq, sub_eq, sub_eq, this, opSpan_inf, opSpan_comap, opSpan_comap, s]
  ext x
  have a : x ∈ T₁.space → _ := p T₁.proj_mul_proj
  have b : x ∈ T₂.space → _ := p T₂.proj_mul_proj
  by_cases m : x ∈ T₁.space <;> by_cases n : x ∈ T₂.space <;> simp [a, b, m, n]

end Label.Source

theorem Framing.isCopy_self (F : Framing K) (e : ∀ s ∈ F.source.sites, g s = s) : IsCopy g F F :=
  ⟨.fixed _ fun s m => e s (F.allSites_le m), rfl, (Site.image_of_fix e).symm, fun z => ((F.source.on_sec z).fixed e).symm, (On.fixed F.source.on_space e).symm⟩

namespace DisjointFramings

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (T : DisjointFramings K A) (U : DisjointFramings K B)

theorem sec_eq_prod (z) : T.source.sec z = .prod .univ fun a => (T a).source.sec (z a) := T.apart.tensor_apply (Label.Source.separate _ T.disjoint) z

theorem sub_ideal_copy {T T' : DisjointFramings K A} (h : ∀ a, (T a).IsCopy g (T' a)) (r) : T'.source.sub (T'.ideal r) = perm g (T.source.sub (T.ideal r)) := by
  have c : IsCopy _ g T.label T'.label := .power (.refl A) T.apart T'.apart fun a => (h a).label
  rw [← T.source.sub_of_copy T'.source c, ideal, ideal, c.sub_T]
  · simp only [cocycle, DisjointFramings.metric, (h _).w]; rfl
  · ext1 z; rw [c.equiv_apply, sec_eq_prod, sec_eq_prod, Bop.perm_prod]; exact Bop.prod_congr fun a _ => (h a).sec _
  · simp [space_eq, (h _).space, ← Finset.inf_univ_eq_iInf]

theorem on_sub_ideal (r) : On T.source.sites (T.source.sub (T.ideal r)) := (on_iff T.source.countable).2 fun _ e =>
  (sub_ideal_copy (fun a => (T a).isCopy_self fun s m => e s (Set.mem_iUnion.2 ⟨a, m⟩)) r).symm

theorem sub_ideal_mul (W : DisjointFramings K C) (u : A ⊕ B ≃ C) (e₁ : ∀ a, T a = W (u (.inl a))) (e₂ : ∀ b, U b = W (u (.inr b))) {r : Sheaf σ A} {s : Sheaf σ B}
    (h : r.Wide fun a => (T a).w) (k : s.Wide fun b => (U b).w) :
    W.source.sub (W.ideal (r.along (u ∘ .inl) * s.along (u ∘ .inr))) = T.source.sub (T.ideal r) ⊓ U.source.sub (U.ideal s) := by
  obtain ⟨v, a, h⟩ := h
  obtain ⟨w, b, k⟩ := k
  have p : IsProduct _ W.label T.label U.label :=
    isProduct_power u W.apart T.apart U.apart (fun a => congrArg _ (e₁ a)) fun b => congrArg _ (e₂ b)
  refine .trans (congrArg _ (congrArg₂ _ ?_ ?_)) (W.source.sub_of_product T.source U.source p ?_ (fun z => ?_) ?_
    ((h.isWide a).isGood (h.keeps_mul _)).isNefApproximable_of_isGood (k.isWide b).1.near)
  · ext; simp [cocycle, ← u.prod_comp, e₁, e₂]
  · funext i g z
    simp only [Factors.weight, DisjointFramings.metric, piWeight, ← u.prod_comp, Fintype.prod_sum_type, e₁, e₂]; exact mul_mul_mul_comm ..
  · exact Set.disjoint_iUnion_left.2 fun a => Set.disjoint_iUnion_right.2 fun b => by beta_reduce; rw [e₁, e₂]; exact W.disjoint (by simp)
  · rw [sec_eq_prod, sec_eq_prod, sec_eq_prod, Bop.prod_halves u W.disjoint fun c => (W c).source.on_sec _]
    exact congrArg₂ _ (Bop.prod_congr fun a _ => by rw [e₁]; rfl) (Bop.prod_congr fun b _ => by rw [e₂]; rfl)
  · rw [space_eq, space_eq, space_eq, ← u.iInf_comp, iInf_sum]
    exact congrArg₂ _ (iInf_congr fun a => by rw [e₁]) (iInf_congr fun b => by rw [e₂])

end DisjointFramings
end SteinbergRankThree.Lam
