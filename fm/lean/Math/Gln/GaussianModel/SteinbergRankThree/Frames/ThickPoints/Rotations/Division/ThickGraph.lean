import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division.Monomials

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Function Set
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι}
  {γ : GL (Fin 3) ℚ_[ℓ]} {y : Hs} {c d t : ℝ} {Z : Set (ι → G)}

namespace Cuts
variable (L : Cuts K (ι → Hs) (ι → G))

def hinge (a b : ι) (y : Hs) (γ : GL (Fin 3) ℚ_[ℓ]) (c d : ℝ) : L.End := L.along a (fun _ => y) c * L.along b (γ • · a) d

variable {L}

theorem only_hinge (s) : L.only Z (L.hinge a b y γ c d s) = L.hinge a b y γ c d (L.only Z s) :=
  (only_app _ (isOper_point ..) _).trans (congrArg _ (only_app _ (isOper_graph ..) _))

theorem hinge_point (n : a ≠ b) (l : c ≤ t) (s) : L.hinge a b y γ c d (L.along a (fun _ => y) t s) = L.hinge a b y γ c d s := by
  obtain ⟨𝕜, u, -, w⟩ := exists_graphs γ y n
  have k := (Realises.along (L := L) u c).mul (.along w d)
  refine (LinearMap.congr_fun (k.eq (k.mul (.along u t)) ((scaledExponent_mono l).mono fun i l f => ?_)) s).symm
  simp only [← map_sub]; exact u.tay_tay_eq_zero n w (Ideal.mem_sup_left (Ideal.pow_le_pow_right l (u.sub_tay_mem ..)))

theorem hinge_eq_zero_of_mul (n : a ≠ b) {μ : σ → Var Hs →₀ ℕ} (e : ∀ᶠ i in σ.𝒰, (μ i).degree = expo t i) (p : 0 ≤ t) (q : 0 ≤ c) {s}
    (h : L.hinge a b y γ (c + t) d (L.app (fun i => onFactor (P := fun _ => Hs) a (monomialAt y (μ i) * ·)) s) = 0) : L.hinge a b y γ c d s = 0 := by
  obtain ⟨A, o, k⟩ := Jets.exists_division y e p q
  replace o := o.onFactor (P := fun _ => Hs) (a := a)
  have m := (isMult_monomialAt_of_degree_eq e y).isOper.onFactor (P := fun _ => Hs) (a := a)
  have r (c) := (isOper_point (σ := σ) a y c).comp (isOper_graph a b γ d)
  suffices L.app (fun i => onFactor (P := fun _ => Hs) a (A i)) * (L.hinge a b y γ (c + t) d *
    L.app fun i => onFactor (P := fun _ => Hs) a (monomialAt y (μ i) * ·)) = L.hinge a b y γ c d by simp [← this, h]
  simp only [hinge, along, ← Jets.app_comp (isOper_point a y _) (isOper_graph a b γ d)]
  rw [← Jets.app_comp (r _) m, ← Jets.app_comp o ((r _).comp m)]
  refine Jets.app_congr (o.comp ((r _).comp m)) (r _) (k.mono fun i k f u => funext fun z => ?_)
  obtain ⟨𝕜, v⟩ := Jet.exists_has y
  have w := isGraph_smul n 𝕜 γ
  let F : Fn 𝕜 (ι → Hs) := ⟨f, mem_Fn.2 (u.mono bot_le)⟩
  have x : taylorAlong (expo d i) b (γ • · a) (fun z : ι → Hs => monomialAt y (μ i) (z a) * f z) = fun z => monomialAt y (μ i) (z a) * (w.tay (expo d i) F).1 z :=
    congrArg Subtype.val (w.tay_mul (g := ⟨fun z => monomialAt y (μ i) (z a), mem_Fn.2 ((isFn_monomialAt v _).comp (isFn_apply a))⟩) (by simp [n]) _ F)
  obtain ⟨𝕜', j⟩ := (IsGraph.eventually_slice (w.tay (expo d i) F) z a).exists
  rw [onFactor_mul, x, taylorAlong_const, taylorAlong_const, onFactor_onFactor]
  simp only [onFactor, update_self]; exact congrFun (k _ _ j) _

end Cuts

theorem hinge_comp_eq_zero {𝕜 y'} {γ' : GL (Fin 3) ℚ_[ℓ]} {p : (ι → Hs) → ι → Hs} (n : a ≠ b) (o : IsFn 𝕜 p) (u : IsGraph 𝕜 a fun _ : ι → Hs => y)
    (u' : IsGraph 𝕜 a fun _ : ι → Hs => y') (e : ∀ z, z a = y' → p z a = y) (e' : ∀ z, z b = γ' • z a → p z b = γ • p z a) (c d) (f g : Fn 𝕜 (ι → Hs)) :
    taylorAlong c a (fun _ : ι → Hs => y') (taylorAlong d b (fun z : ι → Hs => γ' • z a) fun z =>
      g.1 z * (f.1 - taylorAlong c a (fun _ : ι → Hs => y) (taylorAlong d b (fun z : ι → Hs => γ • z a) f.1)) (p z)) = 0 := by
  have w := isGraph_smul n 𝕜 γ; have w' := isGraph_smul n 𝕜 γ'
  obtain ⟨Φ, k⟩ : ∃ Φ : Fn 𝕜 (ι → Hs) →+* Fn 𝕜 (ι → Hs), ∀ f z, (Φ f).1 z = f.1 (p z) :=
    ⟨⟨⟨⟨fun f => ⟨fun z => f.1 (p z), mem_Fn.2 ((mem_Fn.1 f.2).comp o)⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have r {a} {φ φ' : (ι → Hs) → Hs} (v : IsGraph 𝕜 a φ) (v' : IsGraph 𝕜 a φ') (e : ∀ z, z a = φ' z → p z a = φ (p z)) (n f) :
      Φ (f - v.tay n f) ∈ v'.ideal ^ n := by
    have : v.ideal ≤ v'.ideal.comap Φ := Ideal.span_le.2 (range_subset_iff.2 fun x => Ideal.mem_comap.2 (v'.mem_ideal fun z =>
      (k ..).trans (sub_eq_zero.2 (congrArg (coord · x) (e _ (by simp [v'.indep]))))))
    exact Ideal.le_comap_pow Φ n (Ideal.pow_right_mono this n (v.sub_tay_mem n f))
  have m := add_mem (Ideal.mem_sup_right (r w w' e' d f)) (Ideal.mem_sup_left (r u u' e c (w.tay d f)))
  rw [← map_add, sub_add_sub_cancel] at m
  have := congrArg Subtype.val (u'.tay_tay_eq_zero n w' (Ideal.mul_mem_left _ g m))
  rw [IsGraph.coe_tay, IsGraph.coe_tay] at this
  refine .trans (congrArg _ (congrArg _ (funext fun z => ?_))) this
  simp [k]

theorem Label.hinge_smul {L : Label K (ι → Hs) (ι → Γ) (ι → G)} {j s γ'} (h : s ∈ L.sections j) (n : a ≠ b) (κ : ι → Γ)
    (e : ∀ z : Hs, γ' • κ a • z = κ b • γ • z) (m : MeasurableSet Z) (l : Z ⊆ L.window) (k : L.only Z (L.hinge a b y γ c d s) = 0) :
    L.only (κ • Z) (L.hinge a b (κ a • y) γ' c d s) = 0 := by
  rw [Cuts.hinge, Cuts.along, Cuts.along, ← Jets.app_comp (isOper_point ..) (isOper_graph ..)] at k ⊢
  refine only_app_eq_zero_of_mem h κ ((isOper_point ..).comp (isOper_graph ..)) ((isOper_point ..).comp (isOper_graph ..)) ?_ m l k
  filter_upwards [Coef.eventually_has y, Coef.eventually_has (κ a • y)] with 𝕜 u u'
  exact .of_forall fun i f g p q => hinge_comp_eq_zero n ((LeafAction.isFn (P := ι → Hs) κ⁻¹).mono bot_le) (isGraph_const u a) (isGraph_const u' a)
    (fun z x => by simp [x]) (fun z x => by simp [x, inv_smul_eq_iff, ← e]) _ _ ⟨f, mem_Fn.2 p⟩ ⟨g, mem_Fn.2 q⟩

def Cuts.thickGraphKernel (L : Cuts K (Fin 2 → Hs) (Fin 2 → G)) (z : Hs) (E β : Gt → ℝ) : L.Sub :=
  ⨅ (δ : Dˣ) (δ' : Dˣ) (c) (d) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, c ≤ E (onLeaf (toGt δ) (g 0))) (_ : ∀ g ∈ Z, d ≤ β (shift (g 0) (g 1) δ')),
    LinearMap.ker (L.only Z * L.hinge 0 1 (unitMat δ • z) (unitMat δ') c d)

theorem Cuts.mem_thickGraphKernel {L : Cuts K (Fin 2 → Hs) (Fin 2 → G)} {s z E β} : s ∈ L.thickGraphKernel z E β ↔ ∀ (δ δ' : Dˣ) c d Z, MeasurableSet Z →
    (∀ g ∈ Z, c ≤ E (onLeaf (toGt δ) (g 0))) → (∀ g ∈ Z, d ≤ β (shift (g 0) (g 1) δ')) → L.only Z (L.hinge 0 1 (unitMat δ • z) (unitMat δ') c d s) = 0 := by
  simp [thickGraphKernel]

theorem Cuts.hinge_only_pointJets {L : Cuts K (ι → Hs) (ι → G)} {Y} (n : a ≠ b) (l : c ≤ t) (m : MeasurableSet Z) (k : MeasurableSet Y) (h : ∀ g ∈ Z, g a ∈ Y) (s) :
    L.only Z (L.hinge a b y γ c d (L.pointJets a Y y t s)) = L.only Z (L.hinge a b y γ c d s) := by
  rw [pointJets, Module.End.mul_apply, ← only_hinge, hinge_point n l, only_only m (measurable_pi_apply a k), inter_eq_left.2 (show Z ⊆ (· a) ⁻¹' Y from h)]

namespace DisjointFramings
variable (T : DisjointFramings K (Fin 2)) (z : Hs) {E β β' : Profile 𝔾}

theorem le_sub_thickGraphKernel {ε : ℝ} (p : 0 < ε) (l : β' ≤ β.lower ε) :
    T.source.space ⊓ ((T 0).frame.D (T 1).frame β ⊔ (T 0).frame.K (point z) E) ≤ T.source.sub (T.label.thickGraphKernel z E β') := by
  have s : (T 0).frame.D (T 1).frame β ≤ T.source.space := inf_le_left.trans (by simp [T.space_eq, Fin.forall_fin_two])
  rw [inf_comm, sup_inf_assoc_of_le _ s, inf_comm, ← T.sub_boxKer_single]
  refine sup_le ((le_inf s le_rfl).trans ((T.D_le_sub_graphKer zero_ne_one β p).trans (T.source.sub_mono ?_))) (T.source.sub_mono ?_) <;>
    refine fun s h => Cuts.mem_thickGraphKernel.2 fun δ δ' c d Z m a b => ?_
  · exact (Cuts.only_app _ (isOper_point ..) _).trans ((congrArg _ (Cuts.mem_graphKer.1 h δ' d Z m fun g k => (b g k).trans (l _))).trans (map_zero _))
  have k : MeasurableSet {g | c ≤ E (onLeaf (toGt δ) g)} := measurableSet_le measurable_const (E.continuous.measurable.comp (measurable_onLeaf _))
  have := Cuts.mem_boxKer.1 h _ (fun _ => unitMat δ • z) (fun _ => c) fun _ _ => ⟨k, toGt δ, (point_smul δ z).symm, fun _ => id⟩
  rw [List.map_singleton, List.prod_singleton] at this
  rw [← Cuts.hinge_only_pointJets zero_ne_one le_rfl m k a, this, map_zero, map_zero]

theorem sub_thickGraphKernel_le (a : Sparse graphSpread (support E)) (b : Sparse graphSpread (support β)) (w : ∀ v, graphCostWidth * (E.peak + β.peak) < (T v).w) :
    T.source.sub (T.label.thickGraphKernel z E β) ≤ (T 0).frame.D (T 1).frame β ⊔ (T 0).frame.K (point z) E := by
  let F : Forest (Fin 2) := ⟨![.inr (1, z), .inl 0], Fin.val, by intro u v; fin_cases v <;> simp; grind⟩
  let ψ : Fin 2 → Profile 𝔾 := ![E, β]
  have f : F.Fits T fun k v => (Pi.single (M := fun _ => Profile 𝔾) k (ψ k) v : Profile 𝔾) := ⟨fun v => (ψ v).peak, fun v =>
    ⟨F.cost_forest_order_bound_of_sparse (ψ v).continuous.measurable (ψ v).hasCompactSupport (by fin_cases v <;> assumption) (ψ v).peak_nonneg (ψ v).le_peak
      (fun k u => by obtain rfl | n := eq_or_ne v k; exacts [by simp, by simpa [n] using (ψ v).nonneg u]) v, (w v).trans_le' (by
      gcongr; fin_cases v <;> simp [Forest.load, F, ψ, Finset.sum_filter, E.peak_nonneg])⟩⟩
  refine (f.le_iSup fun ε p => ⟨_, le_rfl, fun s h => ?_⟩).trans (iSup_le fun k => iInf_le_of_le k (inf_le_right.trans ?_))
  · refine (Forest.Locally.of_taylor (l := [0, 1]) (ψ := fun v => ψ v) fun δ t Z m l => ?_).mono fun u k => ⟨k, fun v => ?_⟩
    · exact Cuts.mem_thickGraphKernel.1 h (δ 0) (δ 1) (t 0) (t 1) Z m (by simpa [Forest.addr, F, ψ, shift, onLeaf] using l 0 (by simp)) (l 1 (by simp))
    refine (Divisor.lower_le_self _ ε _).trans ?_
    obtain rfl | n := eq_or_ne v k; exacts [by simp, by simp [n]]
  fin_cases k <;> simp [F, ψ, place, -Framing.frame_K]

end DisjointFramings
end SteinbergRankThree.Lam
