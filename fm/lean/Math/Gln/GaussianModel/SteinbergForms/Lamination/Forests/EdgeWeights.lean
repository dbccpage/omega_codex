import Gln.GaussianModel.SteinbergForms.Lamination.NormalCrossings
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.InvariantFamilies
import Gln.GaussianModel.SteinbergForms.HalfSpace.GraphIdeals
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [Datum] {σ : Scale} {V ι : Type}

def graphSpread : ℝ≥0 := (nef_graphs m (Fin 2)).choose_spec.choose ⊔ (ℓ ^ 4 + 1)

def graphTwist : ℕ := (nef_graphs m (Fin 2)).choose + 1

namespace Edge
variable (e : Edge V) (p : Fin 2 → ℕ) {U : Set Gd} {k : ℕ} {C : Set (V → LeafGroup)} {θ : Fin 2 → (V → Hs₂) → ℝ≥0} {g : V → LeafGroup}

structure Bears (U : Set Gd) (k : ℕ) : Prop where
  pos : 0 < k
  compact : IsCompact U
  cover : ∃ l : List (Set Gd), l.length = k ∧ (∀ A ∈ l, Sparse graphSpread A) ∧ ∀ u ∈ U, ∃ A ∈ l, u ∈ A
  apart : Sparse graphSpread U ∨ ∃ x, e.start = .inr x

theorem bears_of_sparse (c : IsCompact U) (s : Sparse graphSpread U) : e.Bears U 1 := ⟨one_pos, c, ⟨[U], by simpa⟩, .inl s⟩

def leaves (U : Set Gd) (θ : Fin 2 → (V → Hs₂) → ℝ≥0) : Set (V → LeafGroup) := {g | ∃ δ, e.dist δ = θ ∧ e.addr δ g ∈ U}

def ends (j : Fin 2) (z : V → Hs₂) : ℝ≥0 := canon (e.start.elim z Prod.snd j) * canon (z e.tip j)

def twist (z : V → Hs₂) : ℝ≥0 := ∏ j, e.ends j z ^ (graphTwist * p j)

theorem exists_smul (γ : V → Γ) (δ) : ∃ ε, (e.dist ε = fun j z => e.dist δ j (γ • z)) ∧ ∀ g, e.addr ε g = e.addr δ (γ • g) := by
  refine ⟨(γ e.tip).1⁻¹ * δ * (e.start.elim γ 1 : Γ), funext₂ fun j z => ?_, fun g => ?_⟩
  · rw [dist, ← gap_smul (unitMat (γ e.tip).1 j)]; unfold dist base
    cases e.start <;> simp [smul_eq_unitMat, mul_smul]
  · unfold addr; cases e.start <;> simp [shift, smul_G, mul_assoc]

variable {e} in
theorem smul_mem_leaves {γ : V → Γ} : γ • g ∈ e.leaves U θ → g ∈ e.leaves U fun j z => θ j (γ • z) := by
  rintro ⟨δ, rfl, h⟩; obtain ⟨ε, a, b⟩ := e.exists_smul γ δ; exact ⟨ε, a, b g ▸ h⟩

theorem lt_one_of_ne {δ z} (h : (univ.sup fun j => e.dist δ j z ^ p j) ≠ 1) (j) : e.dist δ j z < 1 := (e.dist_le_one δ j z).lt_of_ne fun k =>
  h ((Finset.sup_le fun _ _ => pow_le_one' (e.dist_le_one ..) _).antisymm (Finset.le_sup_of_le (mem_univ j) (by simp [k])))

variable [Fintype V]

theorem measurable_leaves (h : MeasurableSet U) (θ) : MeasurableSet (e.leaves U θ) :=
  Measurable.setOf (.exists fun δ => .and measurable_const (h.mem.comp (e.continuous_addr δ).measurable))

theorem isFn_ends : ∃ 𝕜, IsFn 𝕜 fun z : V → Hs₂ => (e.start.elim z Prod.snd, z e.tip) := e.exists_isFn.imp fun _ h => h.prodMk (isFn_apply _)

theorem nef_ends {𝕜} (f : IsFn 𝕜 fun z : V → Hs₂ => e.start.elim z Prod.snd) (j) : Nef 𝕜 (e.ends j) :=
  ((nef_canon_apply 𝕜 j).comp f).mul ((nef_canon_apply 𝕜 j).comp (isFn_apply _))

theorem nef_dist {𝕜} (f : IsFn 𝕜 fun z : V → Hs₂ => e.start.elim z Prod.snd) (δ j) : Nef 𝕜 fun z => e.ends j z * e.dist δ j z := by
  have a := (isFn_apply j).comp f
  convert ((isFn_algebraMap (unitMat δ j).1.det).mul ((Hs.isFn_factor_inv a (unitMat δ j)).pow (m + 1))).nef.mul
    ((nef_gap 𝕜).comp ((Hs.isFn_smul a (unitMat δ j)).prodMk (show IsFn 𝕜 fun z : V → Hs₂ => z e.tip j from (isFn_apply (A := fun _ => Hs m) j).comp (isFn_apply (A := fun _ => Hs₂) e.tip)))) using 2 with z
  have := Hs.det_pos (unitMat δ j); have := Hs.factor_pos (unitMat δ j) (e.start.elim z Prod.snd j)
  simp only [ends, dist, base, Pi.mul_apply, Pi.smul_apply', canon_smul, nnnorm_mul, nnnorm_pow, nnnorm_inv, nnnorm_algebraMap', inv_pow]; field_simp

theorem finite_near (c : IsCompact U) (k : IsCompact C) (R) :
    ∃ E : Finset D'ˣ, ∀ g ∈ C, ∀ z ∈ region _ R, ∀ δ, e.addr δ g ∈ U → (∀ j, e.dist δ j z < 1) → δ ∈ E := by
  obtain ⟨R', r⟩ := e.exists_isFn.choose_spec.exists_mapsTo R
  have : Continuous fun g : V → LeafGroup => e.start.elim g Prod.fst := by cases e.start <;> dsimp <;> fun_prop
  refine ⟨(finite_units ((k.prod c).image (f := fun p => LeafGroup.toTranslationGroup (p.1 e.tip) * p.2 * (LeafGroup.toTranslationGroup (e.start.elim p.1 Prod.fst))⁻¹)
    (.mul (by fun_prop) (LeafGroup.continuous_groupInclusion.comp this.fst').inv)) (R' ⊔ (4 + R))).toFinset, fun g a z b δ u l => (Set.Finite.mem_toFinset _).2
      ⟨⟨(g, _), ⟨a, u⟩, by simp [addr, shift, mul_assoc]⟩, _, region_mono le_sup_left (r b), region_mono le_sup_right (mem_region_pi.2 fun j => ?_)⟩⟩
  rw [mem_region_iff_height, pow_add]
  exact (height_le_spread (z e.tip j) _).trans (mul_le_mul' (spread_le_of_gap ((gap_comm ..).trans_lt (l j))) (mem_region_iff_height.1 (mem_region_pi.1 (mem_region_pi.1 b _) j)))

theorem finite_leaves (c : IsCompact U) (k : IsCompact C) (R) :
    ∃ E : Finset _, ↑E ⊆ Set.range e.dist ∧ ∀ g ∈ C, ∀ z ∈ region _ R, ∀ θ ∉ E, g ∈ e.leaves U θ → (univ.sup fun j => θ j z ^ p j) = 1 := by
  classical
  obtain ⟨E, h⟩ := e.finite_near c k R
  refine ⟨E.image e.dist, by simp, ?_⟩
  rintro g a z b _ n ⟨δ, rfl, u⟩
  exact by_contra fun l => n (mem_image_of_mem _ (h g a z b δ u (e.lt_one_of_ne p l)))

theorem finite_support (c : IsCompact U) {A : Set _} (l : ∀ θ ∈ A, g ∈ e.leaves U θ) (z) :
    (A ∩ mulSupport fun θ : Fin 2 → _ → ℝ≥0 => univ.sup fun j => θ j z ^ p j).Finite :=
  let ⟨R, r⟩ := exists_region z; let ⟨E, _, h⟩ := e.finite_leaves p c (isCompact_singleton (x := g)) R
  E.finite_toSet.subset fun θ k => by_contra fun n => k.2 (h g rfl z r θ n (l θ k.1))

variable {p} (pos : ∀ j, 0 < p j)
include pos

theorem semi_of_sparse : ∃ 𝕜, ∀ U, Sparse graphSpread U → ∀ g (A : Set _), (∀ θ ∈ A, g ∈ e.leaves U θ) → ∀ R,
    SemiNef 𝕜 (region _ R) fun z => e.twist p z * ∏ᶠ θ ∈ A, univ.sup fun j => θ j z ^ p j := e.isFn_ends.imp fun 𝕜 f U s g A l R => by
  choose! δ a b using l
  obtain ⟨R', r⟩ := f.exists_mapsTo R
  obtain ⟨N, q, h⟩ := (nef_graphs m (Fin 2)).choose_spec.choose_spec ((fun θ => unitMat (δ θ)) '' A) (Set.forall_mem_image.2 fun x u =>
    Set.forall_mem_image.2 fun y v n z => (s _ _ (b x u) (b y v) (ne_of_apply_ne _ n) z).imp fun _ => le_sup_left.trans) p pos R'
  refine (SemiNef.mul (.of_nefOn (Nef.prod (s := univ) (fun j _ => (e.nef_ends (isFn_fst.comp f) j).pow (p j)) R))
    (σ := fun z => (∏ j, e.ends j z ^ ((nef_graphs m (Fin 2)).choose * p j)) *
      ∏ᶠ γ ∈ (fun θ => unitMat (δ θ)) '' A, univ.sup fun j => gap (γ j • e.start.elim z Prod.snd j) (z e.tip j) ^ p j)
    ⟨N, q, (h.mono bot_le).comp f r⟩).congr fun z _ => ?_
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, ← mul_assoc]; congr 1
  · rw [← prod_mul_distrib]; exact prod_congr rfl fun j _ => by rw [graphTwist]; ring
  rw [finprod_mem_image fun x u y v h => by rw [← a x u, ← a y v]; unfold dist base; rw [show unitMat (δ x) = _ from h]]
  exact finprod_mem_congr rfl fun θ u => by conv_rhs => rw [← a θ u]; unfold dist base; simp only [Pi.smul_apply']

variable {e}

theorem Bears.semi (h : e.Bears U k) (A) :
    ∃ 𝕜, ∀ R g, SemiNef 𝕜 (region _ R) fun z => e.twist p z ^ k * spanWeight p (e.leaves U) A g z := (e.semi_of_sparse pos).imp fun 𝕜 s R g => by
  obtain ⟨l, rfl, a, b⟩ := h.cover
  have c := h.compact
  unfold spanWeight
  have : ∀ θ ∈ {θ | θ ∈ A ∧ g ∈ e.leaves U θ}, g ∈ e.leaves U θ ∧ ∃ B ∈ l, g ∈ e.leaves B θ := fun θ ⟨_, δ, x, y⟩ =>
    ⟨⟨δ, x, y⟩, (b _ y).imp fun _ h => ⟨h.1, δ, x, h.2⟩⟩
  generalize {θ | θ ∈ A ∧ g ∈ e.leaves U θ} = A at *
  clear b h
  induction l generalizing A with
  | nil => exact .of_nefOn (NefOn.one.congr fun _ _ => by simp [show A = ∅ by simpa [Set.ext_iff] using this])
  | cons B l ih =>
    refine ((s B (a B (by simp)) g (A ∩ {θ | g ∈ e.leaves B θ}) (fun _ h => h.2) R).mul (ih (by grind) (A \ {θ | g ∈ e.leaves B θ}) (by grind))).congr fun z _ => ?_
    rw [Pi.mul_apply, mul_mul_mul_comm, finprod_mem_inter_mul_sdiff' _ (e.finite_support p c (fun θ h => (this θ h).1) z), ← pow_succ']; rfl

theorem Bears.exists_le (h : e.Bears U k) (θ) (c : IsCompact C) :
    ∃ η > 0, ∀ g ∈ C, ∀ z, η ≤ spanWeight p (e.leaves U) {θ} g z ⊔ spanWeight p (e.leaves U) {θ}ᶜ g z := by
  classical
  suffices ∃ η > 0, ∀ g ∈ C, g ∈ e.leaves U θ → ∀ z, (univ.sup fun j => θ j z ^ p j) < η → η ≤ spanWeight p (e.leaves U) {θ}ᶜ g z by
    obtain ⟨η, q, h⟩ := this
    refine ⟨η ⊓ 1, by positivity, fun g a z => ?_⟩
    rw [spanWeight]; by_cases b : g ∈ e.leaves U θ
    · rw [show {x | x ∈ ({θ} : Set _) ∧ g ∈ e.leaves U x} = {θ} by grind, finprod_mem_singleton]
      exact inf_le_of_left_le (le_max_iff.2 ((le_or_gt ..).imp_right (h g a b z)))
    · rw [show {x | x ∈ ({θ} : Set _) ∧ g ∈ e.leaves U x} = ∅ by grind, finprod_mem_empty]; exact inf_le_of_right_le le_sup_left
  by_cases x : θ ∈ Set.range e.dist; swap; exact ⟨1, one_pos, fun g _ ⟨δ, a, _⟩ => (x ⟨δ, a⟩).elim⟩
  obtain ⟨δ, rfl⟩ := x
  obtain s | ⟨x, s⟩ := h.apart
  · refine ⟨1, one_pos, fun g _ ⟨δ', a, b⟩ z l => (finprod_mem_eq_one_of_forall_eq_one ?_).ge⟩
    rintro _ ⟨n, ε, rfl, u⟩
    obtain ⟨j, far⟩ := s _ _ u b (fun h => n (h ▸ a)) (e.start.elim z Prod.snd)
    exact by_contra fun k => ((lt_add_one _).trans_le (le_sup_right.trans far)).not_ge (spread_le_of_gap
      ((gap_triangle _ (z e.tip j) _).trans_lt (max_lt (e.lt_one_of_ne p k j) ((gap_comm ..).trans_lt (e.lt_one_of_ne p (a ▸ l).ne j)))))
  let y (_ : V) := unitMat δ • x.2
  obtain ⟨R, r⟩ := exists_region y
  obtain ⟨E, sub, one⟩ := e.finite_leaves p h.compact c R
  have le {θ} (h : θ ∈ Set.range e.dist) : (univ.sup fun j => θ j y ^ p j) ≤ 1 := by
    obtain ⟨_, rfl⟩ := h; exact Finset.sup_le fun _ _ => pow_le_one' (e.dist_le_one ..) _
  refine ⟨∏ θ ∈ E.erase (e.dist δ), univ.sup fun j => θ j y ^ p j, prod_pos fun θ a => pos_iff_ne_zero.2 fun b => ne_of_mem_erase a ?_, fun g a _ z l => ?_⟩
  · obtain ⟨ε, rfl⟩ := sub (mem_of_mem_erase a)
    have this (j : Fin 2) := gap_eq_zero.1 (eq_zero_of_pow_eq_zero ((Finset.sup_eq_bot_iff ..).1 b j (mem_univ j)))
    funext j z; simpa [dist, base, s, y] using congrArg (gap · (z e.tip j)) (this j)
  have low (A : Set _) (k : ∀ θ ∈ A, θ ≠ e.dist δ ∧ g ∈ e.leaves U θ) :
      (∏ θ ∈ E.erase (e.dist δ), univ.sup fun j => θ j y ^ p j) ≤ ∏ᶠ θ ∈ A, univ.sup fun j => θ j y ^ p j := by
    rw [finprod_cond_eq_prod_of_cond_iff (t := {θ ∈ E.erase (e.dist δ) | θ ∈ A}) _ fun {θ} n =>
      ⟨fun o => mem_filter.2 ⟨mem_erase.2 ⟨(k θ o).1, by_contra fun h => n (one g a y r θ h (k θ o).2)⟩, o⟩, fun o => (mem_filter.1 o).2⟩]
    exact prod_le_prod_of_subset_of_le_one (filter_subset ..) fun _ h _ => le (sub (mem_of_mem_erase h))
  refine (low {θ | θ ∈ ({e.dist δ}ᶜ : Set _) ∧ g ∈ e.leaves U θ} fun _ => id).trans ?_
  rw [spanWeight, finprod_mem_def, finprod_mem_def]
  refine finprod_le_finprod ?_ ?_ fun θ => Set.mulIndicator_le_mulIndicator' fun o => ?_
  iterate 2 rw [HasFiniteMulSupport, Set.mulSupport_mulIndicator]; exact e.finite_support p h.compact (fun _ h => h.2) _
  refine (le_max_iff.1 ?_).resolve_right (l.trans_le ((low {θ} (by rintro _ rfl; exact o)).trans_eq finprod_mem_singleton)).not_ge
  obtain ⟨-, ε, rfl, -⟩ := o
  refine Finset.sup_le fun j o => le_trans ?_ (sup_le_sup (le_sup o) (le_sup o))
  rw [← (pow_left_mono _).map_max]; gcongr
  simpa [dist, base, s, y, gap_comm (z e.tip j)] using gap_triangle (unitMat ε j • x.2 j) (z e.tip j) (unitMat δ j • x.2 j)

end Edge

variable [Fintype V]

def cross (e : ι → Edge V) {U : ι → Set Gd} {c : ι → ℕ} (h : ∀ k, (e k).Bears (U k) (c k)) (p : ι → Fin 2 → ℕ) (pos : ∀ k j, 0 < p k j) :
    Cross (V → Hs₂) (V → Γ) (V → LeafGroup) ι (Fin 2) where
  p := p
  pos := pos
  leaves k := (e k).leaves (U k)
  twist k z := (e k).twist (p k) z ^ c k
  measurable k := (e k).measurable_leaves (h k).compact.measurableSet
  smul_mem := Edge.smul_mem_leaves
  le_one := by rintro k _ _ ⟨δ, rfl, -⟩; simp
  twist_pos k z := pow_pos (prod_pos fun j _ => pow_pos (mul_pos (canon_pos _) (canon_pos _)) _) _
  nef_twist k := (e k).exists_isFn.imp fun 𝕜 f => by
    convert (Nef.prod (s := univ) fun j _ => ((e k).nef_ends f j).pow (graphTwist * p k j)).pow (c k); simp [Edge.twist]
  nef {k} := by
    rintro _ _ ⟨δ, rfl, -⟩ j
    refine (e k).exists_isFn.imp fun 𝕜 f => ?_
    obtain ⟨d, q⟩ := Nat.exists_eq_succ_of_ne_zero (mul_pos (show 0 < graphTwist by simp [graphTwist]) (h k).pos).ne'
    convert ((Nef.prod (s := univ) fun j _ => ((e k).nef_ends f j).pow (p k j)).pow d).mul
      ((Nef.prod (s := univ.erase j) fun j _ => ((e k).nef_ends f j).pow (p k j)).mul
        (((e k).nef_dist f δ j).pow (p k j))) using 2 with z
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    rw [mul_pow, ← mul_assoc (∏ _ ∈ _, _), prod_erase_mul _ _ (mem_univ j), ← mul_assoc, ← pow_succ, ← Nat.succ_eq_add_one, ← q, pow_mul, ← prod_pow]
    simp only [Edge.twist, pow_mul']
  finite k R _ c := ((e k).finite_leaves (p k) (h k).compact c R).imp fun _ h => h.2
  semi k := (h k).semi (pos k)
  apart k θ _ := (h k).exists_le (pos k) θ

end SteinbergForms.Lam
