import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.OrdinarySections
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ExternalProduct

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal Pointwise
open Matrix Kronecker Jets

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂}
  {j₁ : Cocycle σ P₁ Γ₁} {j₂ : Cocycle σ P₂ Γ₂} {ρ₁ : σ → H₁ → P₁ → ℝ≥0} {ρ₂ : σ → H₂ → P₂ → ℝ≥0}
  {𝕜 : Coef} {R : ℕ} {a : Bop K}

@[simps] def Halves.equiv {X X₁ X₂ : Type} (e : Halves X X₁ X₂) : X ≃ X₁ × X₂ := ⟨fun x => (e.fst x, e.snd x), fun p => e.pair p.1 p.2, e.pair_eta, fun _ => by simp⟩

theorem Cuts.off {L : Cuts K P H} (o : a.On L.allSitesᶜ) : L.Off a := .of_on o (disjoint_compl_left.mono_right Set.subset_union_right)

namespace IsProduct
variable (h : IsProduct e L L₁ L₂) {r : L.Fun} {s : L₁.Fun} {t t' : L₂.Fun} {f : P → Cl} {f₁ : P₁ → Cl} {f₂ : P₂ → Cl} {w : P₂}

def idx (i : σ) : Halves (L.Idx i) (L₁.Idx i) (L₂.Idx i) := h.jets.choose i

include h in
theorem charts : Disjoint L₁.chart.sites L₂.chart.sites := Finset.disjoint_coe.1 (h.disjoint.mono Set.subset_union_right Set.subset_union_right)

include h in
theorem subset : L₁.allSites ⊆ L.allSites := h.allSites ▸ Set.subset_union_left

theorem renames : L.chart.Renames (L₁.chart.tens L₂.chart h.charts) fun i => (h.idx i).equiv :=
  ⟨h.chart, fun _ _ _ _ _ => by rw [Chart.joins_tens]; exact h.jets.choose_spec.1 ..⟩

theorem jet_outer (a : IsFn 𝕜 f₁) (b : IsFn 𝕜 f₂) (i z v) :
    L.jet i z (e.leaf.outer f₁ f₂) v = L₁.jet i (e.leaf.fst z) f₁ ((h.idx i).fst v) * L₂.jet i (e.leaf.snd z) f₂ ((h.idx i).snd v) :=
  h.jets.choose_spec.2 𝕜 _ _ a b i z v

section
variable (p : ∀ i, Matrix (L₁.Idx i) (L₁.Idx i) Cl) (q : ∀ i, Matrix (L₂.Idx i) (L₂.Idx i) Cl)

def kron (i : σ) : Matrix (L.Idx i) (L.Idx i) Cl := (p i ⊗ₖ q i).submatrix (h.idx i).equiv (h.idx i).equiv

theorem kron_mulVec (i x v) : (h.kron p q i *ᵥ x) v = (p i *ᵥ fun a => (q i *ᵥ fun b => x ((h.idx i).pair a b)) ((h.idx i).snd v)) ((h.idx i).fst v) := by
  rw [kron, submatrix_mulVec_equiv]; simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem kron_outer (a : IsFn 𝕜 f₁) (b : IsFn 𝕜 f₂) (i y w v) : (h.kron p q i *ᵥ L.jet i (e.leaf.pair y w) (e.leaf.outer f₁ f₂)) v =
    (p i *ᵥ L₁.jet i y f₁) ((h.idx i).fst v) * (q i *ᵥ L₂.jet i w f₂) ((h.idx i).snd v) := by
  rw [kron_mulVec]
  simp only [h.jet_outer a b, Halves.fst_pair, Halves.snd_pair, mulVec, dotProduct]
  rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p q}

theorem ordinary_kron (a : Ordinary p) (b : Ordinary q) : Ordinary (h.kron p q) := (a.kronecker b).submatrix ..

theorem ordOp_kron (a : Ordinary p) (b : Ordinary q) : ordOp K L.chart (h.kron p q) = ordOp K L₁.chart p * ordOp K L₂.chart q :=
  (ordOp_renames h.renames _).trans (ordOp_kronecker (h := a) (k := b) ..)

end

variable (e L₂) in
def across (i : σ) (w : P₂) (u : L₂.Idx i) : (P → Cl) →ₗ[Cl] P₁ → Cl := e.leaf.contract (.proj u ∘ₗ L₂.jetMap i w)

theorem jetMap_mem (m : 𝕜.Has w) (k : IsFn ⊥ f₂) (i u) : L₂.jetMap i w f₂ u ∈ 𝕜 := L₂.jetMap_eq k i w ▸ (k.mono bot_le).coeff_mem m _

theorem isFn_across (m : 𝕜.Has w) (k : IsFn 𝕜 f) (i u) : IsFn 𝕜 (across e L₂ i w u f) := e.leaf.isFn_contract k fun _ k => jetMap_mem m k i u

theorem jet_across (m : 𝕜.Has w) (k : IsFn 𝕜 f) (i y v u) : L.jet i (e.leaf.pair y w) f ((h.idx i).pair v u) = L₁.jet i y (across e L₂ i w u f) v := by
  rw [L.jet_eq k, L₁.jet_eq (isFn_across m k i u)]
  refine e.leaf.induction k (fun c _ _ _ a b => ?_) (by simp +contextual)
  simp only [map_smul, Pi.smul_apply]; congr 1
  simp [across, jetMap_eq _ a, jetMap_eq _ b, jetMap_eq _ (e.leaf.isFn_outer a b), h.jet_outer a b, mul_comm]

theorem across_mem (m : 𝕜.Has w) (n : w ∈ region P₂ R) {t i} (k : f ∈ Sec 𝕜 (region P R) fun _ => size t i) (u) :
    across e L₂ i w u f ∈ Sec 𝕜 (region P₁ R) fun _ => size (t + Fintype.card (Var P₂) * (R + 1)) i := ⟨isFn_across m k.1 i u, fun y r => by
  obtain ⟨_, o⟩ := e.leaf.exists_isFn_right k.1 y
  refine (nnnorm_le_pi_nnnorm (L₂.jetMap i w fun w => f (e.leaf.pair y w)) u).trans ?_
  rw [L₂.jetMap_eq o, size_add]; exact L₂.jet_le ⟨o, fun _ n => k.2 _ (e.leaf.pair_mem r n)⟩ n⟩

include h in
theorem lies_slice {κ : Type} {Λ} {s : κ → _} (k : L.Lies Λ s) {Λ' : σ → Set (κ → P₁ → Cl)} (m : 𝕜.Has w)
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ i, (∀ k, IsFn 𝕜 (f k)) ∧ ∀ u, (fun k => across e L₂ i w u (f k)) ∈ Λ' i) :
    L₁.Lies Λ' fun k y => s k (e.leaf.pair y w) := fun A q o b => by
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun a m => ?_)) <| Spanned.test k A (fun a => (a.1, e.leaf.pair a.2 w))
    (fun a => h.kron (q a) fun _ => 1) (fun a m => h.ordinary_kron (o a m) .one) ?_
  · rw [h.ordOp_kron (o a m) .one, L₂.chart_one, mul_one]
  filter_upwards [l, b] with i l b
  rintro _ ⟨f, n, rfl⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_
  simpa [kron_mulVec, h.jet_across m ((l f n).1 _)] using (norm_le_pi_norm _ ((h.idx i).fst v)).trans (b _ ⟨_, (l f n).2 ((h.idx i).snd v), rfl⟩)

@[simp] theorem slice_apply (w r y) : h.slice w r y = r (e.leaf.pair y w) := by
  rw [slice]
  refine Classical.epsilon_spec (p := fun Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L₁.Fun => ∀ s y, Φ s y = s (e.leaf.pair y w))
    ⟨⟨⟨fun s => .mk (fun y => s (e.leaf.pair y w)) fun R => ?_, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ r y
  obtain ⟨⟨𝕜, m⟩, R', n⟩ := And.intro (Coef.eventually_has w).exists (exists_region w)
  obtain ⟨t, b⟩ := s.exists_bdd (R ⊔ R')
  refine ⟨t + Fintype.card (Var P₂) * ((R ⊔ R' : ℕ) + 1), .mono (In.bdd (𝕜 := 𝕜) ?_) (le_sup_left (b := R')) le_rfl⟩
  refine ((h.lies_slice (In.lies b) m (.of_forall ?_)).apply ()).mono (.of_forall fun _ => Set.image_preimage_subset ..)
  rintro i _ ⟨f, k, rfl⟩
  exact ⟨fun _ => k.1.mono bot_le, across_mem m (region_mono le_sup_right n) ⟨k.1.mono bot_le, k.2⟩⟩

theorem ext {r r' : L.Fun} (k : ∀ w, h.slice w r = h.slice w r') : r = r' := Fun.ext fun z => by simpa using congr($(k (e.leaf.snd z)) (e.leaf.fst z))

theorem slices_injective : Function.Injective h.slices := fun _ _ k => h.ext (congrFun k)

theorem slice_left (o : a.On L.allSitesᶜ) (w r) : h.slice w (L.left a r) = L₁.left a (h.slice w r) := Fun.ext fun _ => by
  simp [(L.off o).left_apply, (L₁.off (o.mono (compl_le_compl h.subset))).left_apply]

theorem slice_app {A A₁} (o : IsOper A) (o₁ : IsOper A₁)
    (E : ∀ᶠ i in σ.𝒰, ∀ f₁ f₂, IsFn ⊥ f₁ → IsFn ⊥ f₂ → A i (e.leaf.outer f₁ f₂) = e.leaf.outer (A₁ i f₁) f₂) (w r) :
    h.slice w (L.app A r) = L₁.app A₁ (h.slice w r) := by
  obtain ⟨𝕜₀, k⟩ := takes_app o r
  obtain ⟨𝕜, ⟨m, l⟩, ⟨p, -⟩, q, -⟩ := (((Coef.eventually_has w).and (eventually_ge_atTop 𝕜₀)).and (o₁.eventually.and o.eventually)).exists
  obtain ⟨R', n⟩ := exists_region w
  refine DFunLike.coe_injective (Takes.app_eq ⟨𝕜, fun R => ?_⟩ o₁).symm
  obtain ⟨t, k⟩ := k (R ⊔ R')
  use t + Fintype.card (Var P₂) * ((R ⊔ R' : ℕ) + 1)
  convert h.lies_slice k m ?_ using 1
  · funext k y; fin_cases k <;> exact h.slice_apply ..
  filter_upwards [p, q, E] with i p q E
  rintro _ ⟨f, k, rfl⟩
  have o := k.1.mono l
  refine ⟨Fin.forall_fin_two.2 ⟨o, q.isFn o⟩, fun u => ⟨_, across_mem (e := e) m (region_mono le_sup_right n) ⟨o, k.2⟩ u |>.imp_right
    fun k z n => k z (region_mono le_sup_left n), funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)⟩⟩
  change A₁ i (across e L₂ i w u f) = across e L₂ i w u (A i f)
  refine e.leaf.induction o (fun c n _ _ a b => ?_) fun _ _ a b c d => ?_
  · simp only [q.smul n ((e.leaf.isFn_outer a b).mono bot_le), E _ _ a b, map_smul, across, LeafHalves.contract_outer, smul_smul]
    exact p.smul (mul_mem n (jetMap_mem m b i u)) (a.mono bot_le)
  · rw [q.add a b, map_add, map_add, p.add (isFn_across m a i u) (isFn_across m b i u), c, d]

theorem slice_mul {f} (m : IsMult f) (w r) : h.slice w (L.mul (fun i z => f i (e.leaf.fst z)) r) = L₁.mul f (h.slice w r) :=
  h.slice_app (m.comp e.leaf.isFn_fst).isOper m.isOper (.of_forall fun _ _ _ _ _ => funext fun _ => (mul_assoc ..).symm) w r

include h in
theorem in_tens {s t} {ρ₁ : σ → P₁ → ℝ≥0} {ρ₂ : σ → P₂ → ℝ≥0} {τ : σ → P → ℝ≥0} (o : IsOff L₁.allSites t) (a : L₁.In (fun i => Sec 𝕜 (region _ R) (ρ₁ i)) s)
    (b : L₂.In (fun i => Sec 𝕜 (region _ R) (ρ₂ i)) t) (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ρ₁ i (e.leaf.fst z) * ρ₂ i (e.leaf.snd z) ≤ τ i z) :
    L.In (fun i => Sec 𝕜 (region _ R) (τ i)) fun z => t (e.leaf.snd z) * s (e.leaf.fst z) := by
  refine ((Spanned.rename h.symm.renames).2 (Spanned.mul b a h.symm.charts (fun w => (o w).mono (compl_le_compl Set.subset_union_right)) fun y => ?_)).comp
    (fun z => (e.leaf.snd z, e.leaf.fst z)) (l.mono ?_)
  · obtain ⟨𝕜', m, l⟩ := ((Coef.eventually_has y).and (eventually_ge_atTop 𝕜)).exists
    refine ⟨𝕜', .of_forall ?_⟩; rintro i _ ⟨f, h, rfl⟩ u; exact (h.1.mono l).coeff_mem m _
  · rintro i l _ ⟨_, ⟨_, ⟨g, b, rfl⟩, _, ⟨f, a, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, Sec_mono .rfl (fun z m => (mul_comm ..).trans_le (l z m)) (e.symm.leaf.products_le (e.symm.leaf.outer_mem b a)), funext₂ (h.symm.jet_outer b.1 a.1 i)⟩

theorem tens_apply (o : IsOff L₁.allSites t) (s z) : h.tens t s z = t (e.leaf.snd z) * s (e.leaf.fst z) := by
  rw [tens]
  refine Classical.epsilon_spec (p := fun Φ : L₁.Fun →ₗ[(Bop K)ᵐᵒᵖ] L.Fun => ∀ s z, Φ s z = t (e.leaf.snd z) * s (e.leaf.fst z))
    ⟨⟨⟨fun s => .mk (fun z => t (e.leaf.snd z) * s (e.leaf.fst z)) fun R => ?_, fun _ _ => Fun.ext fun _ => mul_add ..⟩,
      fun _ _ => Fun.ext fun _ => (mul_assoc ..).symm⟩, fun _ _ => rfl⟩ s z
  obtain ⟨⟨u, a⟩, v, b⟩ := And.intro (s.exists_bdd R) (t.exists_bdd R)
  exact ⟨u + v, h.in_tens o a b (by simp [size_add])⟩

theorem slice_tens (o : IsOff L₁.allSites t) (w s) : h.slice w (h.tens t s) = L₁.left (t w) s := Fun.ext fun _ => by
  simp [h.tens_apply o, (L₁.off (o w)).left_apply]

theorem symm_slice_tens (o : IsOff L₁.allSites t) (y s) : h.symm.slice y (h.tens t s) = op (s y) • t := Fun.ext fun _ => by simp [h.tens_apply o]

theorem tens_add (o : IsOff L₁.allSites t) (o' : IsOff L₁.allSites t') : h.tens (t + t') = h.tens t + h.tens t' := by
  ext : 2; simp [h.tens_apply o, h.tens_apply o', h.tens_apply (t := t + t') fun w => (o w).add (o' w), add_mul]

theorem tens_smul (o : IsOff L₁.allSites t) (p : a.On L₁.allSitesᶜ) (s) : h.tens (op a • t) s = h.tens t (L₁.left a s) := Fun.ext fun _ => by
  simp [h.tens_apply o, h.tens_apply (t := op a • t) fun w => (o w).mul p, (L₁.off p).left_apply, mul_assoc]

theorem left_tens (o : IsOff L₁.allSites t) (p : a.On L.allSitesᶜ) (s) : L.left a (h.tens t s) = h.tens (L₂.left a t) s := Fun.ext fun _ => by
  have k := (L₂.off (p.mono (compl_le_compl h.symm.subset))).left_apply t
  rw [(L.off p).left_apply, h.tens_apply o, h.tens_apply fun w => k w ▸ (p.mono (compl_le_compl h.subset)).mul (o w), k, mul_assoc]

theorem tens_comm (o : IsOff L₁.allSites t) (p : IsOff L₂.allSites s) (c : ∀ y w, Commute (s y) (t w)) : h.symm.tens s t = h.tens t s :=
  Fun.ext fun _ => by rw [h.tens_apply o, h.symm.tens_apply p]; exact c ..

end IsProduct
end SteinbergRankThree.Lam
