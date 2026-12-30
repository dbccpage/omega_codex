import Gln.GaussianModel.SteinbergForms.Lamination.Forests.LayerInequalities
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset Cell

def _root_.SteinbergForms.Frames.Generates {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] (S : Frames Ω G P) : Prop :=
  ∀ T T' (A B C α : Cell G), S.Fits T C → S.Fits T' B → S.Fits T' α → Disjoint T.sites T'.sites → A ≤ C →
    (∀ u, ∀ v ∈ α.supp, v * u ∈ B.supp → ∀ a, a = 0 ∨ (u, a) ∈ A → (u, a + (7 : ℝ) • (α.peak ⊔ B.peak)) ∈ C) →
      ∀ x, T.K x C ⊓ T'.space ≤ T.D T' α ⊔ T.K x A ⊓ T'.K x B

theorem Move.generates {G : DimGroup} {A B C α : Cell G} (f g : G) {t} (h : ∀ u, ∀ v ∈ α.supp, v * u ∈ B.supp → ∀ a, a = 0 ∨ (u, a) ∈ A → (u, a + t) ∈ C) (u) :
    ∀ v ∈ ((g • α).about f⁻¹).supp, v * u ∈ (g • B).supp → ∀ a, a = 0 ∨ (u, a) ∈ f • A → (u, a + t) ∈ f • C := fun v a b => by
  simpa only [mem_translate] using h (f⁻¹ * u) _ (Move.supp f g a) (by simpa [supp_translate_eq, mul_assoc] using b)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A B C α : Cell 𝔾}

section
variable {V : Type} [Fintype V] (e : Edge V) {U : Set Gd} {p : Fin 2 → ℕ}

omit [Fintype V] in
theorem Edge.weight_of_sparse (s : Sparse graphSpread U) (p g z) : spanWeight p (e.leaves U) .univ g z = 1 ∨
    ∃ δ, e.addr δ g ∈ U ∧ ∀ j, e.dist δ j z ^ p j ≤ spanWeight p (e.leaves U) .univ g z := or_iff_not_imp_left.2 fun h => by
  obtain ⟨_, ⟨-, δ, rfl, a⟩, b⟩ := exists_ne_one_of_finprod_mem_ne_one h
  refine ⟨δ, a, fun j => ?_⟩
  rw [spanWeight, finprod_cond_eq_prod_of_cond_iff (t := {e.dist δ}) _ fun {θ} n => ⟨?_, fun h => ⟨trivial, δ, (mem_singleton.1 h).symm, a⟩⟩, prod_singleton]
  · exact Finset.le_sup_of_le (mem_univ j) le_rfl
  rintro ⟨-, ε, rfl, c⟩
  refine mem_singleton.2 (congrArg _ (by_contra fun k => ?_))
  obtain ⟨j, far⟩ := s _ _ c a k (e.start.elim z Prod.snd)
  exact ((lt_add_one _).trans_le (le_sup_right.trans far)).not_ge (spread_le_of_gap
    ((gap_triangle _ (z e.tip j) _).trans_lt (max_lt (e.lt_one_of_ne p n j) ((gap_comm ..).trans_lt (e.lt_one_of_ne p b j)))))

theorem series_mem_of_le {ι : Type} {e : ι → Edge V} {U : ι → Set Gd} {c : ι → ℕ} {b : ∀ k, (e k).Bears (U k) (c k)} {p pos k j μ} {q : ℝ}
    {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {φ} (h : L.Le φ fun i g z => μ i g z * (cross e b p pos).weight k .univ g z ^ expo (2 * q) i) (w : IsWeight μ)
    (keep : Cocycle.Keeps j μ) (s : α.supp ⊆ U k) (o : 0 ≤ q) (l : ∀ j, α.peak j ≤ p k j * q) : L.series j φ ∈ (e k).ker L.toCuts α :=
  Edge.mem_ker.2 fun δ t Z meas inα => by
    obtain rfl | ⟨g, y⟩ := Z.eq_empty_or_nonempty; simp
    have P (j) : (0 : ℝ) < p k j := mod_cast pos k j
    have lt (j) := (div_lt_iff₀' (P j)).2 ((lt_peak (inα g y) j).trans_le (l j))
    refine (vanishTo_sup (θ := fun j z => (e k).dist δ j z ^ p k j) (t := fun j => t j / p k j) (fun j => ((e k).isIdeal δ j).pow _) (w := 2 * q) (by positivity)
      (by rw [Fin.sum_univ_two]; linarith [lt 0, lt 1])).trans (iSup_mono fun j => by rw [vanishTo_pow, mul_div_cancel₀ _ (P j).ne'])
      (only_mem_vanish_of_le meas ⟨μ, w, Label.le_series h (w.mul ((Cross.isWeight ..).power (.expo _)))
        (keep.mul_right (.of_invariant (by simp [Cross.weight_smul])))⟩ (.of_forall fun i g y z => pow_le_pow_left' ?_ _))
    exact (cross e b p pos).weight_le (v := k) (Set.mem_univ ((e k).dist δ)) ⟨δ, rfl, s (mem_supp (inα g y))⟩ z

end

namespace DisjointFramings
variable (T : DisjointFramings K (Fin 2)) (x : LeafGroup × Hs₂)

def triangle : Fin 3 → Edge (Fin 2) := ![⟨.inr x, 0⟩, ⟨.inl 0, 1⟩, ⟨.inr x, 1⟩]

variable {T} {t : Width} {q ε η : ℝ} (sp : ∀ k, Sparse graphSpread (![C, α, B] k).supp) {p : Fin 2 → Fin 2 → ℕ} (p₀ : ∀ k j, 0 < p k j)

def allThree := cross (triangle x) (fun k => Edge.bears_of_sparse _ (isCompact_supp _) (sp k)) ![p 0, p 1, p 1] fun k => by fin_cases k <;> apply p₀

def firstOne := cross (fun _ : Unit => triangle x 0) (fun _ => Edge.bears_of_sparse _ C.isCompact_supp (sp 0)) (fun _ => p 0) fun _ => p₀ 0

variable (le : A ≤ C) (pos : t.Pos) (big : ∀ u, ∀ v ∈ α.supp, v * u ∈ B.supp → ∀ a, a = 0 ∨ (u, a) ∈ A → (u, a + (7 : ℝ) • t) ∈ C)
include sp big

include p₀ le pos in
theorem exists_spare {W : Set (Fin 2 → LeafGroup)} {θ} {c : Width} (c₀ : 0 ≤ c) (ε₀ : 0 ≤ ε) (small : ∀ j, p 0 j * ε ≤ t j)
    (same : ∀ g ∈ W, ∀ h ∈ W, g ∈ (triangle x 0).leaves (α.supp⁻¹ * B.supp) θ → h ∈ (triangle x 0).leaves (α.supp⁻¹ * B.supp) θ)
    (out : ∀ g ∈ W, (c · + ε) ∉ (triangle x 0).shape (p 0) C θ g) : ∃ a : Width, 0 ≤ a ∧ a ≤ c ∧ ∀ g ∈ W, (a · + ε) ∉ (triangle x 0).shape (p 0) A θ g ∧
      (g ∈ (triangle x 0).leaves (α.supp⁻¹ * B.supp) θ → ∃ j, 6 * t j ≤ p 0 j * (c - a) j) := by
  have P (j) : (0 : ℝ) < p 0 j := mod_cast p₀ 0 j
  by_cases! h : ∀ g ∈ W, g ∉ (triangle x 0).leaves (α.supp⁻¹ * B.supp) θ
  · exact ⟨_, c₀, le_rfl, fun g y => ⟨fun ⟨δ, t, a, b⟩ => out g y ⟨δ, t, a, le b⟩, (absurd · (h g y))⟩⟩
  obtain ⟨g₀, y₀, h⟩ := h
  refine ⟨fun j => max (c j - 6 * t j / p 0 j) 0, fun _ => le_max_right .., fun j => max_le (sub_le_self _ (by have := pos j; positivity)) (c₀ j), fun g y => ?_⟩
  obtain ⟨δ, d, v, hv, u, hu, e⟩ := same g₀ y₀ g y h
  replace big := big ((triangle x 0).addr δ g) _ hv (by rw [← e, inv_mul_cancel_left]; exact hu)
  have mark {a} (k : a = 0 ∨ ((triangle x 0).addr δ g, a) ∈ A) : ∃ j, a j + 6 * t j < p 0 j * c j := by
    by_contra! l
    exact out g y ⟨δ, _, ⟨d, fun j => by dsimp; linarith [l j, small j]⟩, big a k⟩
  refine ⟨fun ⟨δ', s, a, b⟩ => ?_, fun _ => (mark (.inl rfl)).imp fun j l => ?_⟩
  · obtain rfl := Edge.eq_of_dist (by simp [triangle]) (sp 0) (mem_supp (le b)) (mem_supp (big 0 (.inl rfl))) (a.1.trans d.symm)
    obtain ⟨j, l⟩ := mark (.inr b)
    have := a.2 j; dsimp only at this; grw [← le_max_left, ← ε₀] at this
    rw [add_zero, mul_sub, mul_div_cancel₀ _ (P j).ne'] at this; linarith
  · dsimp; rw [max_eq_left (sub_nonneg.2 ((div_le_iff₀' (P j)).2 (by simpa using l.le))), sub_sub_cancel, mul_div_cancel₀ _ (P j).ne']

theorem piece_le_sup_weight_pow (θ) (c : Width) (pt : ∀ j, p 1 j * (5 * q) ≤ 6 * t j) (pC : ∀ j, 6 * t j ≤ p 0 j * q) : ∀ᶠ i : σ in σ.𝒰, ∀ g z,
    (g ∈ (triangle x 0).leaves (α.supp⁻¹ * B.supp) θ → ∃ j, 6 * t j ≤ p 0 j * c j) → (firstOne x sp p₀).piece q () θ c i g z ≤
      ((allThree x sp p₀).weight 1 .univ g z ⊔ (allThree x sp p₀).weight 2 .univ g z) ^ expo (5 * q) i := by
  have cmp {j d} (l : 6 * t j ≤ p 0 j * d) : ∀ᶠ i : σ in σ.𝒰, ∀ y ≤ (1 : ℝ≥0), (y ^ p 0 j) ^ expo d i ≤ (y ^ p 1 j) ^ expo (5 * q) i := by
    filter_upwards [scaledExponent_mono ((pt j).trans l), eventually_exponent_nat_mul (p 1 j) (5 * q), eventually_exponent_nat_mul (p 0 j) d] with i l a b y o
    rw [← pow_mul, ← pow_mul, ← a, ← b]; exact pow_le_pow_right_of_le_one' o l
  filter_upwards [eventually_all.2 fun j => cmp (pC j), eventually_all.2 fun j => eventually_imp_distrib_left.2 (cmp (j := j) (d := c j))] with i far near g z gain
  have o₁ := pow_le_one' ((firstOne x sp p₀).weight_le_one () {θ}ᶜ g z) (expo q i)
  have o₂ (j) := pow_le_one' (((firstOne x sp p₀).controlled_axis_by_twist (σ := σ) () θ j).2 g z) (expo (c j) i)
  have one := mul_le_one' o₁ (prod_le_one (s := univ) fun j _ => o₂ j)
  obtain e | ⟨δ₁, u₁, d₁⟩ := (triangle x 1).weight_of_sparse (sp 1) (p 1) g z; exact one.trans (one_le_pow₀ (le_sup_of_le_left e.ge))
  obtain e | ⟨δ, u₂, d₂⟩ := (triangle x 2).weight_of_sparse (sp 2) (p 1) g z; exact one.trans (one_le_pow₀ (le_sup_of_le_right e.ge))
  obtain ⟨δ, rfl⟩ := mul_left_surjective δ₁ δ
  have tri (j) : (triangle x 0).dist δ j z ^ p 1 j ≤ (allThree x sp p₀).weight 1 .univ g z ⊔ (allThree x sp p₀).weight 2 .univ g z :=
    (pow_le_pow_left' (Edge.dist_le_right (.inr x) 0 1 δ δ₁ j z) _).trans (((pow_left_mono _).map_max).trans_le (sup_le_sup (d₁ j) (d₂ j)))
  have k : (triangle x 1).addr δ₁ g * (triangle x 0).addr δ g ∈ B.supp := Set.mem_of_eq_of_mem (Edge.addr_mul (.inr x) 0 1 δ δ₁ g).symm u₂
  have act : g ∈ (firstOne x sp p₀).leaves () ((triangle x 0).dist δ) := ⟨δ, rfl, mem_supp (big _ _ u₁ k 0 (.inl rfl))⟩
  obtain rfl | e := eq_or_ne ((triangle x 0).dist δ) θ
  · obtain ⟨j, l⟩ := gain ⟨δ, rfl, _, Set.inv_mem_inv.2 u₁, _, k, inv_mul_cancel_left ..⟩
    refine mul_le_of_le_one_of_le o₁ ((prod_le_prod_of_subset_of_le_one (subset_univ {j}) fun j _ _ => o₂ j).trans ?_)
    rw [prod_singleton, Cross.axis, ite_eq_left act]
    exact (near j l _ (Edge.dist_le_one ..)).trans (pow_le_pow_left' (tri j) _)
  obtain ⟨j, -, k⟩ := exists_mem_eq_sup univ univ_nonempty fun j => (triangle x 0).dist δ j z ^ p 0 j
  exact mul_le_of_le_of_le_one ((pow_le_pow_left' (((firstOne x sp p₀).weight_le (A := {θ}ᶜ) e act z).trans_eq k) _).trans
    ((far j _ (Edge.dist_le_one ..)).trans (pow_le_pow_left' (tri j) _))) (prod_le_one fun j _ => o₂ j)

variable (peaks : α.peak ⊔ B.peak ≤ t)
include le pos peaks

theorem series_mem_product {L : Label K (Fin 2 → Hs₂) (Fin 2 → Γ) (Fin 2 → LeafGroup)} {j : Cocycle σ _ _} {μ ν φ θ Z} {c : Width} (q₀ : 0 < q) (ε₀ : 0 ≤ ε)
    (p₁ : ∀ j, t j ≤ p 1 j * q) (pt : ∀ j, p 1 j * (5 * q) ≤ 6 * t j) (pC : ∀ j, 2 * C.peak j + 6 * t j ≤ p 0 j * q)
    (small : ∀ j, p 0 j * ε ≤ η ∧ p 0 j * ε ≤ t j) (w : IsWeight μ) (keeps : j.Keeps μ) (pay : IsNefTimesTwistPower ν (fun z => ∏ k, (allThree x sp p₀).twist k z) (5 * (2 * q)))
    (dec : j.Decays ν) (below : ν ≤ μ) (c₀ : 0 ≤ c) (c₁ : ∑ j, c j ≤ 2 * q) (l : L.Le φ fun i g z => ν i g z * (firstOne x sp p₀).piece (2 * q) () θ c i g z)
    (meas : MeasurableSet Z) (out : ∀ g ∈ Z, (c · + ε) ∉ (triangle x 0).shape (p 0) C θ g) : L.only Z φ ∈ feeds j L
      (L.sections j ⊓ (triangle x 1).ker L.toCuts α ⊔ (triangle x 0).ker L.toCuts (A.lower η) ⊓ (triangle x 2).ker L.toCuts B) := by
  refine only_mem_of_fine meas ?_
  filter_upwards [fine_mem ((triangle x 0).measurable_leaves (α.isCompact_supp.inv.mul B.isCompact_supp).measurableSet θ)] with W same sub
  obtain ⟨a, a₀, ac, spare⟩ := exists_spare x sp p₀ le pos big c₀ ε₀ (small · |>.2) (fun g a h b k => (same h b).2 ((same g a).1 k)) fun g y => out g (sub y)
  have tw (k) : IsNef fun (_ : σ) (_ : Fin 2 → LeafGroup) => (allThree x sp p₀).twist k := (Cross.nef_twist _ k).choose_spec.isNef
  have cheap (k A) := ((allThree x sp p₀).isSemiAfterTwist_twist_weight k A).to_prod tw
  have le₁ (i : σ) (g z) : (firstOne x sp p₀).piece q () θ a i g z ≤ 1 := by simpa using Cross.prod_piece_le (X := firstOne x sp p₀) (fun _ => θ) (fun _ => a) i g z
  have pay₁ : IsNefTimesTwistPower (fun i g z => ν i g z * (firstOne x sp p₀).piece q () θ a i g z) (fun z => ∏ k, (allThree x sp p₀).twist k z) (5 * q) := by
    have := ac 0; have := ac 1; have u : 0 ≤ a 0 := a₀ 0; have v : 0 ≤ a 1 := a₀ 1; rw [Fin.sum_univ_two] at c₁
    have ax (j) := ((allThree x sp p₀).controlled_axis_by_twist 0 θ j).to_prod tw
    simp only [Cross.piece, Fin.prod_univ_two, ← mul_assoc]
    exact ((pay.mul (u := 9 * q) (cheap 0 {θ}ᶜ) q₀.le (by positivity) (by linarith)).mul (u := 7 * q) (ax 0) u (by positivity)
      (by linarith)).mul (ax 1) v (by positivity) (by linarith)
  obtain ⟨s, l₁, l₂⟩ := pay₁.skoda_two (t := 2 * q) (u := 2 * q) (cheap 1 .univ) (cheap 2 .univ) (by positivity) (by linarith) <| l.only W.measurable fun _ => by
    filter_upwards [scaledExponent_add q₀.le q₀.le, eventually_all.2 fun j => eventually_exponent_eq_add_sub (a₀ j) (ac j),
      piece_le_sup_weight_pow x sp p₀ big θ (c - a) pt fun j => by linarith [pC j, C.peak_nonneg j]] with i e₁ e₂ k g y z _
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (k g z (spare g y.1).2) _)
    simp only [Cross.piece, two_mul, e₁, e₂, pow_add, prod_mul_distrib, Pi.sub_apply]; ring
  have part {k s} (l : L.Le s fun i g z => ν i g z * (firstOne x sp p₀).piece q () θ a i g z * (allThree x sp p₀).weight k .univ g z ^ expo (2 * q) i) :
      L.Decays j (L.only W.set s) ∧ L.Le (L.only W.set s) fun i g z => μ i g z * (allThree x sp p₀).weight k .univ g z ^ expo (2 * q) i :=
    ⟨Label.decays_of_le (l.only W.measurable fun _ => .of_forall fun i g _ z _ => by grw [le₁, Cross.weight_le_one]; simp) dec,
      l.only W.measurable fun _ => .of_forall fun i g _ z _ => mul_le_mul_left (mul_le_of_le_of_le_one (below i g z) (le₁ i g z)) _⟩
  have piece : (firstOne x sp p₀).IsPiece j L.toCuts ν q (fun _ => θ) (fun _ => a) (L.only W.set φ - s) := by
    refine ⟨ν, ?_, dec, le_rfl, ?_⟩ <;> simp only [Fintype.prod_unique]
    · exact (pay.mono (by positivity) (by linarith)).of_mul (tw 0) ((tw 1).mul (tw 2)) fun z => by rw [Fin.prod_univ_three, mul_assoc]; rfl
    · exact l₂.trans fun i g z => mul_le_of_le_one_right' (pow_le_one' (Cross.weight_le_one ..) _)
  rw [← W.set.inter_self, ← only_only W.measurable W.measurable, ← add_sub_cancel s (L.only W.set φ), map_add]
  refine add_mem ⟨(part l₁).1, Submodule.mem_sup_left ⟨L.series_mem _, ?_⟩⟩ ⟨(part l₂).1, Submodule.mem_sup_right ⟨?_, ?_⟩⟩
  · exact series_mem_of_le (α := α) (part l₁).2 w keeps subset_rfl q₀.le fun j => (le_sup_left.trans (peaks j)).trans (p₁ j)
  · refine series_mem_edge (e := fun _ : Unit => triangle x 0) (p := fun _ => p 0) (k := ()) (ψ := A) (ρ := (1 : σ → _)) piece q₀.le (IsForest.across ⟨fun _ _ _ => rfl, 0, by simp [triangle]⟩ _ _ _ (by simp)) W.measurable
      (Edge.isShape _ fun j => ?_) (supp_subset le) ε₀ (small · |>.1) fun g y => (spare g y).1
    linarith [pC j, pos j, peak_mono le j]
  · exact series_mem_of_le (α := B) (part l₂).2 w keeps subset_rfl q₀.le fun j => (le_sup_right.trans (peaks j)).trans (p₁ j)

variable (wide : ∀ v j, unitThicknessEdgeWidthCost * ∑ k, (triangle x k).deg v * ![(2 : ℝ) • C.peak + (6 : ℝ) • t, t, t] k j < (T v).w j)
include wide

theorem dim_le_product (o : 0 < η) : dim (T.label.sections T.cocycle ⊓ (triangle x 0).ker T.label.toCuts C) ≤ dim (T.label.sections T.cocycle ⊓
    ((T.label.sections T.cocycle ⊓ (triangle x 1).ker T.label.toCuts α ⊔ (triangle x 0).ker T.label.toCuts (A.lower η) ⊓ (triangle x 2).ker T.label.toCuts B) ⊓
      (triangle x 0).ker T.label.toCuts (C.lower η))) := by
  obtain ⟨q, ⟨wide, q₀ : 0 < q⟩, q₁⟩ := (((Needs.one.eventually_wide (T := T) (e := triangle x) (c := 1) (t := ![(2 : ℝ) • C.peak + (6 : ℝ) • t, t, t])
    fun v j => by simpa only [Pi.zero_apply, Pi.one_apply, Nat.cast_one, one_mul, zero_add] using wide v j).and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (eventually_all.2 fun j => eventually_le_nhds (div_pos (pos j) (by simp : (0 : ℝ) < 5))))).exists
  obtain ⟨p, p₀, p₁, p₂⟩ := exists_round ![(2 : ℝ) • C.peak + (6 : ℝ) • t, t] (Fin.forall_fin_two.2 ⟨fun j => by
    have := C.peak_nonneg j; have := pos j; dsimp; positivity, pos.le⟩) q₀
  have pC (j) : 2 * C.peak j + 6 * t j ≤ p 0 j * q := p₁ 0 j
  have tw (k) : IsNef fun (_ : σ) (_ : Fin 2 → LeafGroup) => (allThree x sp p₀).twist k := (Cross.nef_twist _ k).choose_spec.isNef
  have f : IsForest fun _ : Unit => triangle x 0 := ⟨fun _ _ _ => rfl, 0, by simp [triangle]⟩
  have ac : (firstOne x sp p₀).Across (1 : σ → _) := f.across _ _ _ (by simp)
  have room : ((firstOne x sp p₀).withLargerTwist σ (fun z => ∏ k, (allThree x sp p₀).twist k z) (fun z => prod_pos fun k _ => Cross.twist_pos _ k z) fun _ =>
      ⟨_, (tw 1).mul (tw 2), fun z => by rw [Fin.prod_univ_three, mul_rotate]; rfl⟩).Room (.pi fun _ => polarisation) T.cocycle T.metric 1 (2 * q) :=
    ⟨by positivity, exists_decaysPolynomially _, ac, T.isMetric, IsNef.one.isSchwarz, T.keeps.mul_right (.const 1), by
      simp only [Fintype.prod_unique]; exact wide ![p 0, p 1, p 1] fun k => by fin_cases k; exacts [p₂ 0, p₂ 1, p₂ 1]⟩
  have sh : IsShape (Fin 2 → Γ) (2 * q) ((triangle x 0).shape (p 0) C) := Edge.isShape _ fun j => by linarith [pC j, pos j, C.peak_nonneg j]
  obtain ⟨ε, ε₀, small⟩ := (eventually_all.2 fun j => ((continuous_const_mul (p 0 j : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const (lt_min o (pos j))).exists_gt
  simp only [le_min_iff] at small
  refine le_trans (dim_mono (inf_le_inf T.sectionsIn_one.ge ?_))
    (room.dim_le T.label T.source.dim_ne_top (fun (_ _ : Unit) => sh) ε₀ fun _ θ c c₀ c₁ φ ⟨ν, pay, dec, below, l⟩ Z meas out => ⟨T.label.series_mem _, ?_, ?_⟩)
  · exact (le_iInf fun _ => le_rfl).trans ((f.le_localSum (fun (_ : Unit) _ => C) ()).trans
      (localSum_le_ker (b := fun _ => Edge.bears_of_sparse _ C.isCompact_supp (sp 0)) (pos := fun _ => p₀ 0)))
  · simp only [Fintype.prod_unique, Pi.one_apply, mul_one] at pay below l
    exact (series_mem_product x sp p₀ le pos big peaks q₀ ε₀.le (p₁ 1) (fun j => by linarith [show p 1 j * q ≤ t j + q from p₂ 1 j, q₁ j]) pC small T.isMetric.1
      T.keeps pay dec below (c₀ ()) (c₁ ()) l meas fun g z => out g z ()).2
  have : (firstOne x sp p₀).IsPiece T.cocycle T.label.toCuts ν (2 * q) θ c φ := ⟨ν, pay.of_mul (.prod fun _ _ => tw 0) ((tw 1).mul (tw 2)) fun z => by
    simp only [Fintype.prod_unique, Cross.withLargerTwist, Fin.prod_univ_three, mul_assoc]; rfl, dec, le_rfl, l⟩
  exact series_mem_edge (e := fun _ : Unit => triangle x 0) (p := fun _ => p 0) (k := ()) (ψ := C) this room.pos.le ac meas sh subset_rfl ε₀.le (small · |>.1) fun g z => out g z ()

theorem le_product : (T 0).frame.K (place x.1 x.2) C ⊓ (T 1).frame.space ≤
    (T 0).frame.D (T 1).frame α ⊔ (T 0).frame.K (place x.1 x.2) A ⊓ (T 1).frame.K (place x.1 x.2) B := by
  have k := ((tendsto_const_nhds (x := (T 0).frame.D (T 1).frame α)).sup_nhds (((T 0).frame.tendsto_K_lower (place x.1 x.2) A).inf_nhds
    (tendsto_const_nhds (x := (T 1).frame.K (place x.1 x.2) B)))).inf_nhds
      (((T 0).frame.tendsto_K_lower (place x.1 x.2) C).inf_nhds (tendsto_const_nhds (x := (T 1).frame.space)))
  refine inf_eq_right.1 (eq_of_le_of_rk_le inf_le_right (ge_of_tendsto (x := 𝓝[>] 0) (((continuous_rk.tendsto _).comp k).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun η o => ?_)))
  have := dim_le_product x sp le pos big peaks wide o
  rw [← T.source.ofReal_rk_sub, ← T.source.ofReal_rk_sub, ENNReal.ofReal_le_ofReal_iff (rk_nonneg _), T.source.sub_inf,
    T.source.sub_sup inf_le_left, T.source.sub_sections_inf, T.source.sub_inf] at this
  simp only [triangle, Matrix.cons_val, sub_cell_zero, sub_graph_two, sub_cell_one] at this
  exact this.trans (rk_mono (inf_le_inf_right _ (sup_le_sup_left (inf_le_inf inf_le_left inf_le_right) _)))

end DisjointFramings

variable (K) in
theorem eventually_generates : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (frames K) b V).Generates := by
  filter_upwards [eventually_sparse graphSpread] with V sp
  filter_upwards [(tendsto_id.atTop_div_const (by simp : (0 : ℝ) < 2)).eventually (eventually_bound K)]
    with b wide T T' A B C α ⟨mem, sC, wC⟩ ⟨mem', sB, wB⟩ ⟨_, sα, wα⟩ d le big x
  obtain rfl | nα := eq_or_ne α 0; exact le_sup_of_le_left ((inf_le_inf_right _ (T.K_le ..)).trans (T.D_zero T').ge)
  obtain rfl | nB := eq_or_ne B 0; exact le_sup_of_le_right (inf_le_inf (T.K_anti x le) (T'.K_zero x).ge)
  have thick : (7 : ℝ) • (α.peak ⊔ B.peak) ≤ C.peak := by
    obtain ⟨⟨v, _, a⟩, u, _, b⟩ := And.intro (ne_zero.1 nα) (ne_zero.1 nB)
    exact (zero_add _).ge.trans (le_peak (big (v⁻¹ * u) v (mem_supp a) (by rw [mul_inv_cancel_left]; exact mem_supp b) 0 (.inl rfl)))
  obtain ⟨⟨T, f, rfl⟩, T', g, rfl⟩ := And.intro mem mem'
  obtain ⟨y, z, rfl⟩ := exists_place x
  have s {ψ : Cell 𝔾} (l : ψ.supp ⊆ V) (g : 𝔾) := (sp.translate g⁻¹ 1).mono le_rfl fun u h => by simpa using l ((supp_translate_eq g ψ).le h)
  rw [Frame.D_translate]
  refine (DisjointFramings.two T T' d).le_product (y, z) (A := f • A) (B := g • B) (C := f • C) (α := (g • α).about f⁻¹) (t := α.peak ⊔ B.peak) (fun k => ?_)
    (translate_mono le f) ((peak_pos.2 nα).mono le_sup_left) (Move.generates f g big) ?_ fun v j => ?_
  · fin_cases k; exacts [s sC f, (sp.translate g⁻¹ f).mono le_rfl fun u h => sα (Move.supp f g h), s sB g]
  · rw [Move.peak, peak_translate]
  have k (T : Framing K) {x} (l : b * x ≤ rate * T.w j) := wide T (x := 2 * x) (j := j) (by dsimp; linarith)
  have l := k T' (x := (α.peak ⊔ B.peak) j) (max_rec' (b * · ≤ _) (wα j) (wB j))
  replace thick := mul_le_mul_of_nonneg_left (thick j) unitThicknessEdgeWidthCost.cast_nonneg
  rw [peak_translate]
  generalize α.peak ⊔ B.peak = t at l thick
  fin_cases v <;> simp [Fin.sum_univ_three, DisjointFramings.triangle, Edge.deg, DisjointFramings.two] at thick ⊢ <;> linarith [k T (wC j), T.pos j, T'.pos j]

end SteinbergForms.Lam
