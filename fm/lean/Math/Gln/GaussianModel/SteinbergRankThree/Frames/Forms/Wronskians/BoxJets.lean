import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.TaylorIdentities
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function
open scoped NNReal Pointwise

theorem mul_prod_eq {M α : Type*} [Monoid M] {x : M} {f : α → M} {l : List α} (h : ∀ a ∈ l, x * f a = x) : x * (l.map f).prod = x := by
  induction l <;> simp_all [← mul_assoc]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {y : ι → Hs} {t : ι → ℝ}
  {x : ι → Point} {A : ι → Gt → ℝ} {Z : ι → Set G}

def taylorBox (y : ι → Hs) (t : ι → ℝ) (i : σ) : ((ι → Hs) → Cl) → (ι → Hs) → Cl := onFactors fun a => taylorPoly (expo (t a) i) (y a)

theorem isOper_taylorBox (y : ι → Hs) (t) : IsOper (taylorBox (σ := σ) y t) := .onFactors fun _ => isOper_taylorPoly (.expo _) _

theorem taylorBox_outer (y : ι → Hs) (t) : ∀ᶠ i : σ in σ.𝒰, ∀ 𝕜 (f : ι → Hs → Cl), (∀ a, IsFn 𝕜 (f a)) →
    taylorBox y t i (outer f) = outer fun a => taylorPoly (expo (t a) i) (y a) (f a) :=
  IsOper.onFactors_outer fun a => isOper_taylorPoly (.expo (t a)) (y a)

theorem isProjection_taylorBox (y : ι → Hs) (p : ∀ a, 0 ≤ t a) : IsProjection (taylorBox (σ := σ) y t) (∏ a, t a ^ 2 / 2) :=
  .onFactors fun a => isProjection_hs (p a) _

theorem isOper_at (a : ι) (y : Hs) (t) : IsOper fun i : σ => taylorAlong (P := fun _ => Hs) (expo t i) a fun _ => y :=
  .onFactor (P := fun _ => Hs) (isOper_taylorPoly (.expo _) _)

theorem at_outer (a : ι) (y : Hs) (t) : ∀ᶠ i : σ in σ.𝒰, ∀ 𝕜 (f : ι → Hs → Cl), IsFn 𝕜 (f a) →
    taylorAlong (expo t i) a (fun _ => y) (outer f) = outer (update f a (taylorPoly (expo t i) y (f a))) :=
  IsOper.onFactor_outer (P := fun _ => Hs) (isOper_taylorPoly (.expo _) _)

omit [Fintype ι] in
theorem isFn_update_taylor {f : ι → Hs → Cl} (h : ∀ a, IsFn ⊥ (f a)) (a n y) : ∃ 𝕜, ∀ b, IsFn 𝕜 (update f a (taylorPoly n y (f a)) b) :=
  (exists_isFn_taylorPoly n y (f a)).imp fun 𝕜 k => (forall_update_iff f fun _ g => IsFn 𝕜 g).2 ⟨k, fun b _ => (h b).mono bot_le⟩

section
variable (L : Cuts K (ι → Hs) (ι → G))

def box (y : ι → Hs) (t : ι → ℝ) : L.End := L.app (taylorBox y t)

variable {L} {X : L.End} {s : L.Fun}

omit [DecidableEq ι] in
theorem app_ext {A B} (a : IsOper A) (b : IsOper B) (e : ∀ᶠ i in σ.𝒰, ∀ f : ι → Hs → Cl, (∀ a, IsFn ⊥ (f a)) → A i (outer f) = B i (outer f)) :
    L.app A = L.app B := L.app_congr a b ((a.ext_outer b e).mono fun _ h => h ⊥)

theorem box_eq_prod : box L y t = (Finset.univ.toList.map fun a => L.along a (fun _ => y a) (t a)).prod := by
  suffices IsOper (taylorBox (σ := σ) y t) ∧ _ from this.2
  unfold box taylorBox onFactors
  induction Finset.univ.toList (α := ι) with
  | nil => exact ⟨.id, L.app_id⟩
  | cons a l h => exact ⟨(isOper_at a _ _).comp h.1, (L.app_comp (isOper_at a _ _) h.1).trans (congrArg _ h.2)⟩

theorem mul_box (h : ∀ a, X * L.along a (fun _ => y a) (t a) = X) : X * box L y t = X := box_eq_prod (L := L) ▸ mul_prod_eq fun a _ => h a

theorem box_mul_at (a) {u} (l : t a ≤ u) : box L y t * L.along a (fun _ => y a) u = box L y t := by
  refine (L.app_comp (isOper_taylorBox y t) (isOper_at a _ _)).symm.trans
    (app_ext ((isOper_taylorBox y t).comp (isOper_at a _ _)) (isOper_taylorBox y t) ?_)
  filter_upwards [taylorBox_outer y t, at_outer a (y a) u, scaledExponent_mono l] with i b c l f h
  obtain ⟨𝕜, k⟩ := isFn_update_taylor h a (expo u i) (y a)
  rw [c _ _ (h a), b _ _ k, b _ _ h]
  congr 1; ext1 b
  obtain rfl | n := eq_or_ne b a <;> simp [*]

theorem box_mul_box {u} (l : t ≤ u) : box L y t * box L y u = box L y t := mul_box fun a => box_mul_at a (l a)

theorem box_mul_mul_box {y' t'} (h : ∀ a, L.along a (fun _ => y a) (t a) * X * L.along a (fun _ => y' a) (t' a) = L.along a (fun _ => y a) (t a) * X) :
    box L y t * X * box L y' t' = box L y t * X := mul_box fun a => by
  simpa only [← mul_assoc, box_mul_at a le_rfl] using congrArg (box L y t * ·) (h a)

theorem box_mul {θ} (m : IsMult θ) (s) : box L y t (L.mul θ (box L y t s)) = box L y t (L.mul θ s) := by
  refine LinearMap.congr_fun (box_mul_mul_box (X := L.mul θ) fun a => ?_) s
  have o := isOper_at (σ := σ) a (y a) (t a)
  obtain ⟨𝕜, k⟩ := m.isFn
  rw [Cuts.along, Jets.mul, ← L.app_comp o m.isOper, ← L.app_comp (o.comp m.isOper) o]
  refine L.app_congr ((o.comp m.isOper).comp o) (o.comp m.isOper) ?_
  filter_upwards [k] with i k f h using taylorAlong_mul (fun _ _ => rfl) k (h.mono bot_le) _

theorem box_mul_graph {a b} (n : a ≠ b) {γ : GL (Fin 3) ℚ_[ℓ]} (e : γ • y a = y b) (p : ∀ a, 0 ≤ t a) {u} (l : t a + t b ≤ u) :
    box L y t * L.along b (γ • · a) u = box L y t := by
  have := L.box_mul_graph (γ := γ) (y := y a) n (p a) (d := u - t a) (by linarith [p b]) le_rfl (t := u) (by linarith [p a, p b]) (by ring)
  rw [L.along_of_nonpos le_rfl, sub_zero, mul_one, mul_one, e] at this
  simpa only [← mul_assoc, box_mul_at a le_rfl, box_mul_at b (le_sub_iff_add_le'.2 l)] using congrArg (box L y t * ·) this.symm

theorem only_box (Z s) : L.only Z (box L y t s) = box L y t (L.only Z s) := L.only_app _ (isOper_taylorBox y t) s

theorem prod_pointJets (m : ∀ a, MeasurableSet (Z a)) {l : List ι} (n : l ≠ []) : (l.map fun a => L.pointJets a (Z a) (y a) (t a)).prod =
    L.only (.pi {a | a ∈ l} Z) * (l.map fun a => L.along a (fun _ => y a) (t a)).prod := by
  induction l with
  | nil => cases n rfl
  | cons a l h =>
    obtain rfl | n := eq_or_ne l []
    · simp [Cuts.pointJets]
    simp only [List.map_cons, List.prod_cons, h n]
    rw [Cuts.pointJets, Cuts.along, (L.commute_only_app _ (isOper_at a _ _)).symm.mul_mul_mul_comm,
      ← L.only_inter (measurable_pi_apply a (m a)) (.pi (Set.to_countable _) fun a _ => m a)]
    congr 2; ext; simp

theorem mem_boxKer [Nonempty ι] : s ∈ L.boxKer Finset.univ.toList x A ↔
    ∀ (Z : ι → Set G) y t, (∀ a, OnCell (x a) (A a) (Z a) (y a) (t a)) → L.only (.pi .univ Z) (box L y t s) = 0 := by
  simp only [Cuts.boxKer, Submodule.mem_iInf, Finset.mem_toList, Finset.mem_univ, forall_const]
  refine forall₄_congr fun Z y t h => ?_
  rw [prod_pointJets (fun a => (h a).measurable) Finset.univ_nonempty.toList_ne_nil, ← box_eq_prod]; simp

end

variable {L : Label K (ι → Hs) (ι → Γ) (ι → G)} {s : L.Fun}

theorem box_act (j) (γ : ι → Γ) (s) : box L.toCuts y t (L.act j γ (box L.toCuts (γ⁻¹ • y) t s)) = box L.toCuts y t (L.act j γ s) := by
  refine LinearMap.congr_fun (box_mul_mul_box (X := L.act j γ) fun a => LinearMap.ext fun s => ?_) s
  have o := isOper_at (σ := σ) a ((γ⁻¹ • y) a) (t a)
  have := L.app_act_app (j := j) γ (isOper_at a (y a) (t a)) (IsOper.id.sub o) ?_ s
  · erw [L.app_sub .id o] at this
    symm; simpa [sub_eq_zero, Cuts.along] using this
  filter_upwards [o.eventually] with 𝕜 l
  filter_upwards [l.1] with i l f g p q
  refine (taylorAlong_eq_zero fun _ _ => rfl).2 fun z => ?_
  obtain ⟨𝕜, p, q, k⟩ := ((p.eventually_slice (γ⁻¹ • z) a).and ((q.eventually_slice z a).and (Coef.eventually_has ((γ⁻¹ • y) a)))).exists
  have e (u) : γ⁻¹ • update z a u = update (γ⁻¹ • z) a ((γ a)⁻¹ • u) := funext fun b => by obtain rfl | n := eq_or_ne b a <;> simp [*]
  simp only [e, taylorAlong, update_idem, update_self]
  have c : IsFn 𝕜 fun u : Hs => (γ a)⁻¹ • u := by is_fn
  have r := (isLinear_taylorPoly k (expo (t a) i)).isFn p
  have h := taylorPoly_comp (p.sub r) c (expo (t a) i) (y a)
  erw [(isLinear_taylorPoly k _).sub p r, taylorPoly_taylorPoly, min_self, sub_self] at h
  refine (taylorPoly_mul q ((p.sub r).comp c) _ _).symm.trans ?_
  erw [← h, taylorPoly_mul q isFn_zero, mul_zero]
  simp [taylorPoly_eq_zero]

variable [Nonempty ι]

theorem act_mem_boxKer (h : s ∈ L.boxKer Finset.univ.toList x A) (j γ) : L.act j γ s ∈ L.boxKer Finset.univ.toList x A := mem_boxKer.2 fun Z y t c => by
  have m (a) := (c a).measurable.const_smul (Γ.toG (γ a)⁻¹)
  have e : Set.univ.pi Z = γ • Set.univ.pi fun a => (γ a)⁻¹ • Z a := by ext; simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [← box_act, only_box, e, ← L.act_only γ (Z := Set.univ.pi fun a => (γ a)⁻¹ • Z a) (.univ_pi m), mem_boxKer.1 h _ _ _ fun a => ?_, map_zero, map_zero]
  obtain ⟨u, e, l⟩ := (c a).out
  refine ⟨m a, toGt (γ a)⁻¹.1 * u, by rw [mul_smul, e, ← point_smul]; exact congrArg point (Γ.smul_eq_unitMat _ _).symm, ?_⟩
  rintro _ ⟨g, k, rfl⟩
  simpa [onLeaf, Γ.smul_G, mul_assoc] using l g k

theorem series_mem_boxKer (h : s ∈ L.boxKer Finset.univ.toList x A) (j) : L.series j s ∈ L.boxKer Finset.univ.toList x A := mem_boxKer.2 fun Z y t c =>
  tsum_mem (s := LinearMap.ker (L.only (.pi .univ Z) * box L.toCuts y t))
    (isClosed_singleton.preimage ((L.continuous_only _).comp (Jets.continuous_app (isOper_taylorBox y t))))
    fun γ => mem_boxKer.1 (act_mem_boxKer h j γ) Z y t c

end SteinbergRankThree.Lam.Wronskian
