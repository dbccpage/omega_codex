import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.PermutationInvariance
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.GaussianProducts
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.SectionsOfCopies

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite Function Jets
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P' Γ' H' : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H']
  {f : Map P' Γ' H' P Γ H} {g : Equiv.Perm Site} {L : Label K P Γ H} {L' : Label K P' Γ' H'} {𝕜 : Coef} {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0}

namespace Map

section
variable (f)

@[simp] theorem cocycle_apply (γ i z) : f.cocycle j γ i z = j (f.hom γ) i (f.leaf z) := rfl
@[simp] theorem weight_apply (i x z) : f.weight ρ i x z = ρ i (f.base x) (f.leaf z) := rfl
@[simp] theorem id_cocycle : (Map.id (H := H)).cocycle j = j := rfl
@[simp] theorem id_weight : (Map.id (Γ := Γ)).weight ρ = ρ := rfl
@[simp] theorem cocycle_line (μ : Line P Γ H) (w) : f.cocycle (μ.cocycle (σ := σ) w) = (f.line μ).cocycle w := rfl
@[simp] theorem weight_line (μ : Line P Γ H) (w) : f.weight (μ.weight (σ := σ) w) = (f.line μ).weight w := rfl
@[simp] theorem cocycle_character [TatePeriod] (u : Character P Γ) (w) : f.cocycle (u.cocycle (σ := σ) w) = (f.character u).cocycle w := rfl
@[simp] theorem weight_character [TatePeriod] (u : Character P Γ) (w) : f.weight (u.weight (σ := σ) w) = (f.character u).weight w := rfl

theorem smul_preimage (γ : Γ') (Z) : γ • f.base ⁻¹' Z = f.base ⁻¹' (f.hom γ • Z) := by ext; simp [Set.mem_smul_set_iff_inv_smul_mem, base_smul]

theorem isScalar {α : Type} {Z : α → Set H} {θ : α → σ → P → Cl} (h : IsScalar Z θ) : IsScalar (fun a => f.base ⁻¹' Z a) fun a i z => θ a i (f.leaf z) where
  measurable a := f.measurable (h.measurable a)
  isMult a := (h.isMult a).comp f.isFn
  coef := h.coef.imp fun _ h a => (h a).mono fun _ h => h.comp (f.isFn.mono bot_le)
  small R t c := let ⟨R', r⟩ := f.isFn.exists_mapsTo R
    (h.small R' t (c.image f.continuous)).mono fun _ k ⟨x, a, b⟩ => (k ⟨_, a, x, b, rfl⟩).mono fun _ k _ m => k _ (r m)

end

namespace IsIso
variable (h : f.IsIso)
include h

theorem exists_inverse : ∃ ψ : P → P', IsFn ⊥ ψ ∧ (∀ z, f.leaf (ψ z) = z) ∧ ∀ z, ψ (f.leaf z) = z := by
  choose ψ e using h.leaf.2
  exact ⟨ψ, h.isFn (by simpa only [e] using isFn_id), e, fun _ => h.leaf.1 (e _)⟩

theorem exists_preimage {Z'} (m : MeasurableSet Z') : ∃ Z, MeasurableSet Z ∧ f.base ⁻¹' Z = Z' := by
  choose ψ e using h.base.2
  exact ⟨ψ ⁻¹' Z', h.measurable (by simpa only [e] using measurable_id') m, Set.ext fun x => (congrArg (· ∈ Z') (h.base.1 (e _))).to_iff⟩

theorem sec_eq (𝕜 R) (ρ : P → ℝ≥0) :
    (Sec 𝕜 (region P' R) fun z => ρ (f.leaf z) : Set (P' → Cl)) = (fun (θ : P → Cl) z => θ (f.leaf z)) '' Sec 𝕜 (region P R) ρ := by
  obtain ⟨ψ, k, a, b⟩ := h.exists_inverse
  refine Set.Subset.antisymm (fun θ m => ⟨fun z => θ (ψ z), ⟨m.1.comp (k.mono bot_le), fun z n => ?_⟩, by simp only [b]⟩) ?_
  · simpa only [a] using m.2 (ψ z) (by rwa [← h.mem_region, a])
  · rintro _ ⟨θ, m, rfl⟩; exact ⟨m.1.comp (f.isFn.mono bot_le), fun z n => m.2 _ (h.mem_region.2 n)⟩

end IsIso

end Map

namespace IsCopy
variable (h : IsCopy f g L L') {s : L.Fun}
include h

theorem spanned_iff {α β X : Type} (u : β ≃ α) (p : α → P) (p' : β → P') (e : ∀ b, f.leaf (p' b) = p (u b)) {Λ : σ → Set X} {θ : σ → X → α → P → Cl}
    (o : ∀ᶠ i in σ.𝒰, ∀ x ∈ Λ i, ∀ a, ∃ 𝕜, IsFn 𝕜 (θ i x a)) {s : α → Bop K} :
    Spanned L'.chart (fun i => (fun x b => L'.jet i (p' b) fun y => θ i x (u b) (f.leaf y)) '' Λ i) (fun b => g • s (u b)) ↔
      Spanned L.chart (fun i => (fun x a => L.jet i (p a) (θ i x a)) '' Λ i) s := by
  obtain ⟨r, c, j⟩ := h.jets
  replace o : ∀ᶠ i in σ.𝒰, ∀ x ∈ Λ i, (fun b => L'.jet i (p' b) fun y => θ i x (u b) (f.leaf y)) = fun b => L.jet i (p (u b)) (θ i x (u b)) ∘ r i :=
    o.mono fun i o x m => funext₂ fun b v => (o x m (u b)).elim fun _ o => e b ▸ j _ _ o ..
  have k {Λ} : Spanned (L.chart.move g) Λ (fun a => g • s a) ↔ Spanned L.chart Λ s := forall₄_congr fun A q _ _ => by
    conv_rhs => rw [← Bop.norm_perm g]; simp only [Finset.smul_sum, smul_mul', perm_ordOp]
  rw [← k]
  trans Spanned (L.chart.move g) (fun i => (fun x b => L.jet i (p (u b)) (θ i x (u b))) '' Λ i) fun b => g • s (u b)
  · rw [← Spanned.rename c]; simp only [Set.image_image]
    exact ⟨(·.mono (o.mono fun _ o => (Set.image_congr o).le)), (·.mono (o.mono fun _ o => (Set.image_congr o).ge))⟩
  · refine ⟨fun k => ?_, fun k => k.comp u (.of_forall (by rintro i _ ⟨x, m, rfl⟩; exact ⟨x, m, rfl⟩))⟩
    rw [show (fun a => g • s a) = fun a => g • s (u (u.symm a)) by simp]
    exact k.comp u.symm (.of_forall (by rintro i _ ⟨x, m, rfl⟩; exact ⟨x, m, by simp⟩))

theorem in_iff {R} (ρ : σ → P → ℝ≥0) (s : P → Bop K) :
    L'.In (fun i => Sec 𝕜 (region P' R) fun z => ρ i (f.leaf z)) (fun z => g • s (f.leaf z)) ↔ L.In (fun i => Sec 𝕜 (region P R) (ρ i)) s := by
  simp only [In, h.iso.sec_eq, Set.image_image]
  exact h.spanned_iff (.ofBijective _ h.iso.leaf) id id (fun _ => rfl) (θ := fun _ x _ => x) (.of_forall fun _ _ m _ => ⟨_, m.1⟩)

theorem bdd_iff {R t} (s : P → Bop K) : L'.Bdd R t (fun z => g • s (f.leaf z)) ↔ L.Bdd R t s := h.in_iff (fun i _ => size t i) s

def toFun : L.Fun →+ L'.Fun := .mk' (fun s => .mk _ fun R => (s.exists_bdd R).imp fun _ => (h.bdd_iff s).2) fun _ _ => Fun.ext fun _ => smul_add g ..

theorem bijective : Bijective h.toFun := by
  refine ⟨fun s t e => Fun.ext (h.iso.leaf.2.forall.2 fun z => MulAction.injective g (DFunLike.congr_fun e z)), fun s => ?_⟩
  obtain ⟨ψ, -, -, e⟩ := h.iso.exists_inverse
  exact ⟨.mk (fun z => g⁻¹ • s (ψ z)) (by simpa [← h.bdd_iff, e] using s.exists_bdd), Fun.ext fun z => (smul_inv_smul g _).trans (congrArg s (e z))⟩

@[irreducible] def equiv : SiteEquiv K L.Fun L'.Fun g := ⟨.ofBijective _ h.bijective, fun _ _ => Fun.ext fun _ => smul_mul' g ..⟩

@[simp] theorem equiv_apply (s z) : h.equiv s z = g • s (f.leaf z) := by unfold equiv; rfl

theorem continuous : Continuous h.equiv := continuous_of_bdd fun R => ⟨R, 0, fun s t b => by rwa [funext (h.equiv_apply s), h.bdd_iff, add_zero]⟩

theorem chart_sites : (L'.chart.sites : Set Site) = g '' L.chart.sites := by rw [h.jets.choose_spec.1.sites]; simp

theorem off {a} (o : L.Off a) : L'.Off (g • a) := fun q => by
  obtain ⟨e, c, -⟩ := h.jets
  have k := ordOp_renames (K := K) c fun i => (q i).submatrix (e i).symm (e i).symm
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id, ← perm_ordOp] at k
  exact k ▸ (o _).map (MulSemiringAction.toRingHom _ _ g)

theorem conj_left {a} (o : L.Off a) : h.equiv.conj (L.left a) = L'.left (g • a) :=
  (SiteEquiv.conj_eq _).2 fun s => Fun.ext fun z => by simp only [equiv_apply, o.left_apply, (h.off o).left_apply, smul_mul']

theorem conj_only {Z} (m : MeasurableSet Z) : h.equiv.conj (L.only Z) = L'.only (f.base ⁻¹' Z) :=
  (SiteEquiv.conj_eq _).2 fun s => Fun.ext fun z => by simp only [equiv_apply, Cuts.only_apply, h.cut m, smul_mul']

theorem conj_only_univ : h.equiv.conj (L.only .univ) = L'.only .univ := h.conj_only .univ

theorem conj_app {A A'} (o : IsOper A) (o' : IsOper A') (e : ∀ i θ, A' i (fun z => θ (f.leaf z)) = fun z => A i θ (f.leaf z)) :
    h.equiv.conj (L.app A) = L'.app A' := (SiteEquiv.conj_eq _).2 fun s => by
  refine (DFunLike.coe_injective (Takes.app_eq ((takes_app o s).imp fun 𝕜 k R => (k R).imp fun t k => ?_) o')).symm
  have b (i : σ) := h.iso.sec_eq 𝕜 R fun _ => size t i
  simp only [Jets.Lies, b, Set.image_image] at k ⊢
  obtain ⟨𝕜', l⟩ := o.linear
  convert (h.spanned_iff (.prodCongr (.refl (Fin 2)) (.ofBijective _ h.iso.leaf)) Prod.snd Prod.snd (fun _ => rfl) (θ := fun i x a => ![x, A i x] a.1) ?_).2 k using 1
  · exact funext fun i => Set.image_congr fun x _ => funext (by simp [Prod.forall, Fin.forall_fin_two, e])
  · exact funext (by simp [Prod.forall, Fin.forall_fin_two])
  · refine l.mono fun i l x m ⟨a, _⟩ => ?_
    fin_cases a; exacts [⟨_, m.1⟩, ⟨_, (l (𝕜 ⊔ 𝕜') le_sup_right).isFn (m.1.mono le_sup_left)⟩]

theorem conj_mul {θ} (m : IsMult θ) : h.equiv.conj (L.mul θ) = L'.mul fun i z => θ i (f.leaf z) := h.conj_app m.isOper (m.comp f.isFn).isOper fun _ _ => rfl

theorem conj_times (F) : h.equiv.conj (L.times F) = L'.times fun i z => F i (f.leaf z) := by
  by_cases n : IsNearMult F
  · obtain ⟨θ, m, e⟩ := n
    rw [times_eq m e, times_eq (m.comp f.isFn) (e.comp f.isFn), h.conj_mul m]
  · obtain ⟨ψ, k, e, -⟩ := h.iso.exists_inverse
    have n' : ¬IsNearMult fun i z => F i (f.leaf z) := fun m => n (by simpa only [e] using m.comp k)
    simp only [times, n, n', dite_false, map_zero]

theorem conj_fine {Q : Type} [Monoid Q] (u : P → Q) (θ) : h.equiv.conj (L.fineMul u θ) = L'.fineMul (fun z => u (f.leaf z)) θ := h.conj_times _

theorem leOver_iff : L'.LeOver 𝕜 (h.equiv s) (f.weight ρ) ↔ L.LeOver 𝕜 s ρ := forall_congr' fun R => by
  have a {Z} (m : MeasurableSet Z) (τ) := h.in_iff (𝕜 := 𝕜) (R := R) τ fun z => L.cut Z * s z
  simp +contextual only [smul_mul', ← h.cut, ← h.equiv_apply] at a
  have b (Z) (τ : σ → P → ℝ≥0) (i) : (∀ x ∈ f.base ⁻¹' Z ∩ L'.window, ∀ z ∈ region P' R, f.weight ρ i x z ≤ τ i (f.leaf z)) ↔
      ∀ x ∈ Z ∩ L.window, ∀ z ∈ region P R, ρ i x z ≤ τ i z := by
    simp only [h.iso.base.2.forall, h.iso.leaf.2.forall, h.iso.mem_region, h.window]; rfl
  refine ⟨fun k Z τ m l => (a m τ).1 (k _ _ (f.measurable m) (l.mono fun i => (b Z τ i).2)), fun k Z τ m l => ?_⟩
  obtain ⟨Z, n, rfl⟩ := h.iso.exists_preimage m
  obtain ⟨ψ, -, -, e⟩ := h.iso.exists_inverse
  obtain ⟨τ, rfl⟩ : ∃ τ' : σ → P → ℝ≥0, (fun i z => τ' i (f.leaf z)) = τ := ⟨fun i z => τ i (ψ z), by simp only [e]⟩
  exact (a n τ).2 (k _ _ n (l.mono fun i => (b Z τ i).1))

theorem le_iff : L'.Le (h.equiv s) (f.weight ρ) ↔ L.Le s ρ := by
  constructor <;> exact fun k => ⟨by simpa [← h.conj_only_univ] using k.1, by simpa only [leOver_iff] using k.2⟩

variable [IsFoliation P Γ H] [IsFoliation P' Γ' H']

theorem conj_scalar {α : Type} {Z : α → Set H} {θ} (m : IsScalar Z θ) :
    h.equiv.conj (L.scalar Z θ) = L'.scalar (fun a => f.base ⁻¹' Z a) fun a i z => θ a i (f.leaf z) := (SiteEquiv.conj_eq _).2 fun s => by
  lamination_instances P Γ H; lamination_instances P' Γ' H'
  refine (((m.hasSum s).map h.equiv h.continuous).congr_fun fun a => ?_).unique ((f.isScalar m).hasSum _)
  rw [← h.conj_only (m.measurable a), ← h.conj_mul (m.isMult a), SiteEquiv.conj_apply, SiteEquiv.conj_apply]; rfl

theorem conj_sect (t : Sect P Γ H) {w} (p : 0 < w) : h.equiv.conj (t.scalar L.toCuts w) = (f.sect t).scalar L'.toCuts w := h.conj_scalar (t.isScalar p)

theorem conj_push (γ) : h.equiv.conj (L.push (f.hom γ)) = L'.push γ :=
  (SiteEquiv.conj_eq _).2 fun s => Fun.ext fun z => by simp only [equiv_apply, Label.push_apply, h.move, f.leaf_smul, map_inv, smul_mul']

theorem conj_act (j γ) : h.equiv.conj (L.act j (f.hom γ)) = L'.act (f.cocycle j) γ := by
  rw [Label.act, map_mul, h.conj_mul (j.isMult _), conj_push]; rfl

theorem mem_sections : h.equiv s ∈ L'.sections (f.cocycle j) ↔ s ∈ L.sections j := by
  lamination_instances P Γ H
  simp only [Label.mem_sections, h.iso.hom.forall, ← h.conj_act, ← h.conj_only_univ, h.window, f.smul_preimage,
    ← h.conj_only (L.isOpen_window.smul (f.hom _)).measurableSet, SiteEquiv.conj_apply, EmbeddingLike.apply_eq_iff_eq]

theorem sub_sections (j) : h.equiv.sub (L.sections j) = L'.sections (f.cocycle j) := (SiteEquiv.sub_eq _).2 fun _ => h.mem_sections

theorem mem_T : h.equiv s ∈ L'.T (f.cocycle j) (f.weight ρ) ↔ s ∈ L.T j ρ := by
  lamination_instances P Γ H; lamination_instances P' Γ' H'
  simp only [Label.T, Submodule.mem_inf, Cuts.mem_span_le]
  exact and_congr h.mem_sections (exists_congr fun t => h.le_iff (ρ := fun i x z => size t i * ρ i x z))

theorem sub_T (j ρ) : h.equiv.sub (L.T j ρ) = L'.T (f.cocycle j) (f.weight ρ) := (SiteEquiv.sub_eq _).2 fun _ => h.mem_T

theorem mem_lat : h.equiv s ∈ L'.lat (f.cocycle j) (f.weight ρ) ↔ s ∈ L.lat j ρ :=
  and_congr h.mem_sections (exists_congr fun t => and_congr_right' (h.le_iff (ρ := fun i x z => size t i * ρ i x z)))

theorem lat_lat (j ρ) : h.equiv.lat (L.lat j ρ) = L'.lat (f.cocycle j) (f.weight ρ) := (SiteEquiv.lat_eq _).2 fun _ => h.mem_lat

end IsCopy

end SteinbergRankThree.Bundles
