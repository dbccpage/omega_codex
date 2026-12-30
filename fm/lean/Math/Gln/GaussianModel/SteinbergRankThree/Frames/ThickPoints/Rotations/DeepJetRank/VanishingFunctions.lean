import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles

noncomputable section

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Function MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : DisjointFramings K (Fin 4)} {g : G} {p : Hs} {ψ : Fin 4 → Profile 𝔾}
  {f : T.label.Fun} {a : Fin 4} {τ : ℝ}

section
variable {L : Cuts K (Fin 4 → Hs) (Fin 4 → G)} {θ θ' : Fin 4 → (Fin 4 → G) → (Fin 4 → Hs) → ℝ≥0} {S : Finset (Fin 4)} {β : Fin 4 → ℝ} {s : L.Fun}

theorem map_mem_missing (m : s ∈ L.missing θ S β) (Φ : L.Fun →+ L.Fun)
    (h : ∀ (S : Finset _) t f, L.Vanishes (fun g z => S.sup (θ · g z)) t f → L.Vanishes (fun g z => S.sup (θ' · g z)) t (Φ f)) : Φ s ∈ L.missing θ' S β :=
  have : L.missing θ S β ≤ (L.missing θ' S β).comap Φ := AddSubmonoid.closure_le.2 fun _ ⟨S, a, b, c⟩ => AddSubmonoid.subset_closure ⟨S, a, b, h _ _ _ c⟩
  this m

theorem smul_mem_missing (m : s ∈ L.missing θ S β) (r : (Bop K)ᵐᵒᵖ) : r • s ∈ L.missing θ S β := by
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖r.unop‖ (one_lt_ell : (1 : ℝ) < ℓ)
  refine map_mem_missing m (DistribSMul.toAddMonoidHom _ r) fun S t f ⟨ρ, w, k⟩ => ⟨fun i g z => size n i * ρ i g z, .mul ⟨fun _ _ _ => ⟨∅, by simp⟩, fun _ _ => ⟨n, by simp⟩⟩ w, ?_⟩
  simpa [mul_assoc] using k.smul (a := r.unop) (t := n) (by simpa using l.le)

end

variable (g p) in
@[simps] def tree : Forest (Fin 4) where
  up a := if a = 3 then .inl 0 else .inr (g, p)
  depth := Fin.val
  depth_lt := by grind

theorem addr_tree (n : a ≠ 3) (h) : (tree g p).addr a 1 h = onLeaf (G.toGt g) (h a) := by simp [Forest.addr, n, shift, onLeaf]

variable (T g p ψ) in
def near : T.label.Sub where
  carrier := {f | ∀ (δ : Fin 4 → Dˣ) β Z, (∀ a ≠ 3, δ a = 1) → MeasurableSet Z → (∀ a, 0 < β a) → (∀ h ∈ Z, ∀ a, β a ≤ ψ a ((tree g p).addr a (δ a) h)) →
    T.label.only Z f ∈ T.label.missing (fun a _ => (tree g p).dist a (δ a)) .univ β}
  zero_mem' := by simp
  add_mem' h k δ β Z a b c d := by rw [map_add]; exact add_mem (h δ β Z a b c d) (k δ β Z a b c d)
  smul_mem' r f h δ β Z a b c d := by rw [map_smul]; exact smul_mem_missing (h δ β Z a b c d) r

theorem only_mem_near {Y} (y : MeasurableSet Y) (h : f ∈ near T g p ψ) : T.label.only Y f ∈ near T g p ψ := fun δ β Z a b c d => by
  rw [only_only b y]; exact h δ β _ a (b.inter y) c fun _ m => d _ m.1

theorem graphKer_le_near : T.label.graphKer 0 3 (ψ 3) ≤ near T g p ψ := fun f h δ β Z _ b _ d =>
  Vanishes.mem (Finset.mem_univ 3) (Forest.vanishes_of_mem (by rwa [Forest.ker_inl (u := 0) rfl]) b (d · · 3))

theorem mem_near (n : a ≠ 3) (h : ∀ t > 0, T.label.pointJets a {h | t ≤ ψ a (onLeaf (G.toGt g) h)} p t f = 0) : f ∈ near T g p ψ := fun δ β Z e b c d => by
  obtain ⟨𝕜, k, -⟩ := (tree g p).exists_isGraph a (δ a)
  refine Vanishes.mem (Finset.mem_univ a) ?_
  have v := vanishes_sub_along (only_univ_only b f) k a (β a)
  suffices T.label.along a ((tree g p).base a (δ a)) (β a) (T.label.only Z f) = 0 by rwa [this, sub_zero] at v
  rw [show (tree g p).base a (δ a) = fun _ => p by ext1; simp [Forest.base, n, e], along, ← only_app _ (isOper_point ..)]
  exact only_eq_zero_of_subset _ b (measurable_pi_apply a (measurableSet_le measurable_const ((ψ a).continuous.comp (continuous_onLeaf _)).measurable))
    (fun h m => by simpa [e a n, addr_tree n] using d h m.1 a) (h _ (c a))

theorem along_along {t} (l : t ≤ τ) (f) : T.label.along a (fun _ => p) t (T.label.along a (fun _ => p) τ f) = T.label.along a (fun _ => p) t f := by
  simp only [along]
  rw [← Module.End.mul_apply, ← Jets.app_comp (isOper_point ..) (isOper_point ..), Jets.app_congr ((isOper_point ..).comp (isOper_point ..)) (isOper_point a p t)]
  exact (scaledExponent_mono l).mono fun i l f _ => by rw [taylorAlong_taylorAlong fun _ _ => rfl, inf_of_le_left l]

theorem pointJets_absorb {t Y Z} (y : MeasurableSet Y) (z : MeasurableSet Z) (s : Y ⊆ Z) (l : t ≤ τ) (f) :
    T.label.pointJets a Y p t (T.label.pointJets a Z p τ f) = T.label.pointJets a Y p t f := by
  rw [pointJets_pointJets y z, along_along l, ← Set.preimage_inter, Set.inter_eq_left.2 s]; rfl

variable (g) in
def leaves (ψ : Profile 𝔾) : Set G := {h | 0 < ψ (onLeaf (G.toGt g) h)}

theorem measurable_leaves {ψ} : MeasurableSet (leaves g ψ) := (isOpen_lt_onLeaf ..).measurableSet

theorem mem_near_of_jets (n : a ≠ 3) (l : (ψ a).peak ≤ τ) (h : T.label.pointJets a (leaves g (ψ a)) p τ f = 0) : f ∈ near T g p ψ := mem_near n fun t o => by
  obtain k | k := le_or_gt t τ
  · rw [← pointJets_absorb (Y := {h | t ≤ ψ a (onLeaf _ h)}) (Z := leaves g (ψ a)) _ measurable_leaves (fun _ => o.trans_le) k, h, map_zero]
    exact measurableSet_le measurable_const ((ψ a).continuous.comp (continuous_onLeaf _)).measurable
  · have e (u) := (((ψ a).le_peak u).trans_lt (l.trans_lt k)).not_ge
    simp [e, pointJets]

theorem sub_mem_near (n : a ≠ 3) (l : (ψ a).peak ≤ τ) (f) : T.label.pointJets a (leaves g (ψ a)) p τ f - f ∈ near T g p ψ :=
  mem_near_of_jets n l (by rw [map_sub, pointJets_absorb measurable_leaves measurable_leaves le_rfl le_rfl, sub_self])

theorem exists_gamma_of_shift {h k : G} {δ} (e : onLeaf (G.toGt g) k = shift g h δ) : ∃ γ : Γ, γ.1 = δ ∧ γ • k = h := by
  obtain ⟨γ, a, b⟩ := exists_gamma (δ := δ) (g := h * k⁻¹) (by rw [map_mul, map_inv, mul_right_cancel e]; simp)
  exact ⟨γ, a, by simp [Γ.smul_G, b]⟩

theorem locally_of_near (w : ∀ a, Shows (T a) g (support (ψ a))) (s : f ∈ T.label.sections T.cocycle) (m : f ∈ near T g p ψ) :
    (tree g p).Locally T.label.toCuts (fun a => Pi.single a (ψ a)) f := .of_single (e := id) fun S δ β Z z b l => by
  obtain rfl : S = .univ := Finset.eq_univ_of_forall (b · |>.1)
  obtain rfl | ⟨h₀, m₀⟩ := Z.eq_empty_or_nonempty
  · simp
  have k {h} (m : h ∈ Z) {a} (n : a ≠ 3) : ∃ γ : Γ, γ.1 = δ a ∧ γ⁻¹ • h a ∈ (T a).label.window := by
    obtain ⟨k, c, e⟩ := w a ((b a).2.trans_le (l h m a)).ne'
    obtain ⟨γ, d, e⟩ := exists_gamma_of_shift (g := g) (h := h a) (δ := δ a) (e.trans (by simp [Forest.addr, n]))
    exact ⟨γ, d, by rwa [← e, inv_smul_smul]⟩
  obtain ⟨γ, e, e'⟩ : ∃ γ : Fin 4 → Γ, (∀ a ≠ 3, δ a = γ a) ∧ γ 3 = 1 :=
    ⟨fun a => if n : a = 3 then 1 else (k m₀ n).choose, fun a n => by simp only [n, dite_false, (k m₀ n).choose_spec.1], rfl⟩
  let δ' (a : Fin 4) : Dˣ := if a = 3 then δ 3 * γ 0 else 1
  have y : MeasurableSet ((γ • ·) ⁻¹' Z) := z.preimage (continuous_pi fun a => (continuous_const_mul (Γ.toG (γ a))).comp (continuous_apply a)).measurable
  have d (a z) : (tree g p).dist a (δ' a) (γ⁻¹ • z) = (tree g p).dist a (δ a) z := by
    by_cases n : a = 3
    · simp [Forest.dist, Forest.base, δ', n, e', Γ.smul_eq_unitMat, mul_smul]
    · rw [Forest.dist, ← gap_smul (unitMat (γ a))]; simp [Forest.dist, Forest.base, δ', n, e, Γ.smul_eq_unitMat]
  have := m δ' β _ (by simp +contextual [δ']) y (b · |>.2) fun h m a => (l _ m a).trans_eq (congrArg _ (by
    by_cases n : a = 3 <;> simp [Forest.addr, δ', n, e, e', shift, Γ.smul_G, mul_assoc]))
  convert map_mem_missing (θ' := fun a _ => (tree g p).dist a (δ a)) this (T.label.act T.cocycle γ).toAddMonoidHom fun S t f ⟨ρ, w, h⟩ =>
    ⟨_, w.translate T.cocycle γ, Label.le_act h ?_ fun _ => .of_forall fun _ _ _ _ _ _ => by simp only [Cocycle.translate, d, mul_assoc, le_rfl]⟩ using 1
  · have v : MeasurableSet (γ • T.label.window) := T.apart.smul_window γ ▸ .univ_pi (Apart.measurable_window (fun a => (T a).label) γ)
    rw [LinearMap.toAddMonoidHom_coe, Label.act_only γ y, (Label.mem_sections.1 s).2, Set.preimage_smul, smul_inv_smul, only_only z v, only_congr (z.inter v) z]
    refine fun h w => and_iff_left_of_imp fun m => Set.mem_smul_set_iff_inv_smul_mem.2 fun a _ => ?_
    obtain rfl | n := eq_or_ne a 3
    · simpa [e'] using w 3 trivial
    · obtain ⟨γ', c, o⟩ := k m n; rwa [show γ' = γ a from Subtype.ext (c.trans (e a n))] at o
  · refine w.mul ⟨fun _ _ _ => ⟨∅, by simp⟩, fun _ _ => ⟨0, .of_forall fun i z _ => ?_⟩⟩
    exact (pow_le_one' (Finset.sup_le fun _ _ => gap_le_one ..) _).trans (by simp [size])

theorem sub_near_le (w : ∀ a, Shows (T a) g (support (ψ a))) (s : ∀ a, Sparse graphSpread (support (ψ a))) (l : ∀ a, (ψ a).peak ≤ τ)
    (k : ∀ a, graphCostWidth * (τ + τ) < (T a).w) : letI x := place g p
    T.source.sub (near T g p ψ) ≤ (T 1).frame.K x (ψ 1) ⊔ (T 2).frame.K x (ψ 2) ⊔ ((T 0).frame.D (T 3).frame (ψ 3) ⊔ (T 0).frame.K x (ψ 0)) := by
  have o := (ψ 0).peak_nonneg.trans (l 0)
  refine (Forest.Fits.le_iSup (F := tree g p) (T := T) (c := fun a => Pi.single a (ψ a)) ⟨fun _ => τ, fun a => ⟨?_, (k a).trans_le' ?_⟩⟩ fun ε _ =>
    ⟨_, (T.source.sub_sections_inf _).ge, fun f m => (locally_of_near w m.1 m.2).mono fun u a => ⟨a, fun b => ?_⟩⟩).trans
    (iSup_le fun a => iInf_le_of_le a (inf_le_of_right_le ?_))
  · exact Forest.cost_forest_order_bound_of_sparse _ (ψ a).continuous.measurable (ψ a).hasCompactSupport (s a) o (fun u => ((ψ a).le_peak u).trans (l a))
      (fun b u => by by_cases e : a = b <;> simp [e]) _
  · gcongr; fin_cases a <;> simp [Forest.load, Finset.sum_filter, Fin.sum_univ_four, o, -Finset.sum_const]
  · refine (Divisor.lower_le_self _ ε _).trans ?_; by_cases e : b = a <;> simp [e]
  · rw [Pi.single_eq_same]; fin_cases a
    exacts [le_sup_of_le_right le_sup_right, le_sup_of_le_left le_sup_left, le_sup_of_le_left le_sup_right, le_sup_of_le_right le_sup_left]

end SteinbergRankThree.Rotations
