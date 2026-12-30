import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes

noncomputable section

namespace SteinbergRankThree.Lam.Exchange
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {a b : Bool} {y : Hs} {t : ℝ}
  {m : Bool → GL (Fin 3) ℚ_[ℓ]} {θ θ' : σ → (Bool → Hs) → Cl}

theorem taylorAlong_subst {φ : (Bool → Hs) → Bool → Hs} {γ : GL (Fin 3) ℚ_[ℓ]} (e : ∀ z y, φ (update z a y) = update (φ z) b (γ • y))
    {f : (Bool → Hs) → Cl} (h : IsFn 𝕜 f) (n) :
    (taylorAlong n a (fun _ => y) fun z => taylorAlong n b (fun _ => γ • y) f (φ z)) = taylorAlong n a (fun _ => y) fun z => f (φ z) := by
  funext z
  obtain ⟨𝕜, k⟩ := (h.eventually_slice (φ z) b).exists
  simp only [taylorAlong, e, update_self, update_idem]
  exact congrFun (taylorPoly_comp k (φ := (γ • ·)) (by is_fn) n y) _

variable (m) in
def swap (z : Bool → Hs) (a : Bool) : Hs := (m a * (m !a)⁻¹) • z !a

@[simp] theorem swap_swap (z) : swap m (swap m z) = z := by funext a; simp [swap, mul_smul]

theorem swap_update (z y) : swap m (update z a y) = update (swap m z) (!a) ((m (!a) * (m a)⁻¹) • y) := by
  funext b; cases a <;> cases b <;> simp [swap]

variable (m) in
theorem isFn_swap : IsFn 𝕜 (swap m) := by unfold swap; is_fn

variable (m) in
theorem isOper_swap : IsOper fun (_ : σ) f z => f (swap m z) := (isFn_swap (𝕜 := ⊥) m).isOper

variable (m y t) in
def jets (i : σ) : ((Bool → Hs) → Cl) → (Bool → Hs) → Cl := onFactors fun a => taylorPoly (expo t i) (m a • y)

variable (m y t) in
theorem isOper_jets : IsOper (jets (σ := σ) y t m) := .onFactors fun _ => isOper_taylorPoly (.expo t) _

variable (m y t θ) in
def term (i : σ) (f : (Bool → Hs) → Cl) : (Bool → Hs) → Cl := θ i * taylorAlong (expo t i) false (fun _ => m false • y) fun z => f (swap m z)

variable (m y t) in
theorem isOper_term (h : IsMult θ) : IsOper (term y t m θ) := h.isOper.comp ((isOper_point ..).comp (isOper_swap m))

variable (θ) in
def Invertible : Prop := IsMult θ ∧ ∃ θ', IsMult θ' ∧ ∀ i, θ i * θ' i = 1

variable {L : Cuts K (Bool → Hs) (Bool → G)} {s s' : L.Fun}

local notation "T[" a ", " y ", " t "]" => L.along a (fun _ => y) t
local notation "W" => L.app fun _ f z => f (swap m z)

theorem along_swap (s) : T[a, m a • y, t] (W (T[!a, m (!a) • y, t] s)) = T[a, m a • y, t] (W s) := by
  have o (a : Bool) := isOper_point (σ := σ) a (m a • y) t
  have w := isOper_swap (σ := σ) m
  have := L.app_congr ((o a).comp (w.comp (o !a))) ((o a).comp w) (.of_forall fun i f h => by
    simpa [mul_smul] using taylorAlong_subst (y := m a • y) (swap_update (m := m) (a := a)) h (expo t i))
  rw [Jets.app_comp (o a) w, Jets.app_comp (o a) (w.comp (o !a)), Jets.app_comp w (o !a)] at this
  exact congr($this s)

theorem along_mul (h : IsMult θ) (s) : T[a, y, t] (L.mul θ (T[a, y, t] s)) = T[a, y, t] (L.mul θ s) := by
  have o := isOper_point (σ := σ) a y t
  obtain ⟨𝕜, k⟩ := h.isFn
  have := L.app_congr (o.comp (h.isOper.comp o)) (o.comp h.isOper) (k.mono fun i k f h => taylorAlong_mul (by simp) k (h.mono bot_le) _)
  rw [Jets.app_comp o h.isOper, Jets.app_comp o (h.isOper.comp o), Jets.app_comp h.isOper o] at this
  exact congr($this s)

theorem along_along (s) : T[a, y, t] (T[a, y, t] s) = T[a, y, t] s := by
  have o := isOper_point (σ := σ) a y t
  have := L.app_congr (o.comp o) o (.of_forall fun i f _ => by rw [taylorAlong_taylorAlong (by simp), min_self])
  exact congr($((Jets.app_comp o o).symm.trans this) s)

theorem along_comm {y' t'} (s) : T[false, y, t] (T[true, y', t'] s) = T[true, y', t'] (T[false, y, t] s) := by
  have o := isOper_point (σ := σ) false y t
  have o' := isOper_point (σ := σ) true y' t'
  have := L.app_congr (o.comp o') (o'.comp o) ((IsOper.onFactor_comm (P := fun _ : Bool => Hs) (isOper_taylorPoly (.expo t) y)
    (isOper_taylorPoly (.expo t') y') Bool.false_ne_true).mono fun _ h => h ⊥)
  rw [Jets.app_comp o o', Jets.app_comp o' o] at this
  exact congr($this s)

theorem app_swap_swap (s) : W (W s) = s := by
  rw [← Module.End.mul_apply, ← Jets.app_comp (isOper_swap m) (isOper_swap m)]; simp

theorem app_jets (s) : L.app (jets y t m) s = T[false, m false • y, t] (T[true, m true • y, t] s) := by
  have o (a : Bool) := isOper_point (σ := σ) a (m a • y) t
  have p (a : Bool) := isOper_taylorPoly (σ := σ) (.expo t) (m a • y)
  refine congr($((L.app_congr (isOper_jets y t m) ((o false).comp (o true)) ?_).trans (Jets.app_comp (o false) (o true))) s)
  refine ((isOper_jets y t m).ext_outer ((o false).comp (o true)) ?_).mono fun _ h => h ⊥
  filter_upwards [IsOper.onFactors_outer p, eventually_all.2 fun a => IsOper.onFactor_outer (P := fun _ : Bool => Hs) (a := a) (p a)] with i h k f n
  rw [jets, h ⊥ f n, taylorAlong_const, taylorAlong_const, k true ⊥ f (n _), k false ⊥ _ (by simpa using n _)]
  rfl

theorem app_term (h : IsMult θ) (s) : L.app (term y t m θ) s = L.mul θ (T[false, m false • y, t] (W s)) := by
  have o := isOper_point (σ := σ) false (m false • y) t
  exact congr($((Jets.app_comp h.isOper (o.comp (isOper_swap m))).trans congr(L.mul θ * $(Jets.app_comp o (isOper_swap m)))) s)

theorem jets_along (s) : L.app (jets y t m) (T[a, m a • y, t] s) = L.app (jets y t m) s := by
  cases a
  · rw [app_jets, ← along_comm, along_along, app_jets]
  · rw [app_jets, along_along, app_jets]

theorem jets_jets (s) : L.app (jets y t m) (L.app (jets y t m) s) = L.app (jets y t m) s := by rw [app_jets s, jets_along, jets_along, app_jets]

theorem jets_mul (h : IsMult θ) (e : L.app (jets y t m) s = L.app (jets y t m) s') : L.app (jets y t m) (L.mul θ s) = L.app (jets y t m) (L.mul θ s') := by
  have k (s) : L.app (jets y t m) (L.mul θ (L.app (jets y t m) s)) = L.app (jets y t m) (L.mul θ s) := by
    simp only [app_jets]; rw [along_comm (L.mul _ _), along_mul h, ← along_comm, along_mul h]
  rw [← k, e, k]

theorem jets_swap (e : L.app (jets y t m) s = L.app (jets y t m) s') : L.app (jets y t m) (W s) = L.app (jets y t m) (W s') := by
  have a := along_swap (L := L) (m := m) (y := y) (t := t) (a := true)
  have b := along_swap (L := L) (m := m) (y := y) (t := t) (a := false)
  have k (s) : L.app (jets y t m) (W (L.app (jets y t m) s)) = L.app (jets y t m) (W s) := by
    simp only [app_jets, Bool.not_true, Bool.not_false] at a b ⊢; rw [a, along_comm (W _), b, along_comm]
  rw [← k, e, k]

variable (L m y t) in
theorem exists_inverse (h : Invertible θ) (h' : Invertible θ') : ∃ B, IsOper B ∧
    ∀ s, L.app (jets y t m) (L.app (term y t m θ) (L.mul θ' (L.app (jets y t m) (L.app B s)))) = L.app (jets y t m) s := by
  obtain ⟨h, f, k, e⟩ := h
  obtain ⟨h', f', k', e'⟩ := h'
  have w := (isOper_swap m).comp k.isOper
  have cancel {θ f} (h : IsMult θ) (k : IsMult f) (e : ∀ i, θ i * f i = 1) (s) : L.mul θ (L.mul f s) = s := by
    rw [← Module.End.mul_apply, ← Jets.mul_mul h k]; simp [e]
  refine ⟨_, k'.isOper.comp w, fun s => ?_⟩
  rw [Jets.app_comp k'.isOper w, Jets.app_comp (isOper_swap m) k.isOper, app_term h]
  refine (jets_mul h ((jets_along _).trans (jets_swap (jets_mul h' (jets_jets (L.mul f' (W (L.mul f s)))))))).trans ?_
  rw [cancel h' k' e', app_swap_swap, cancel h k e]

theorem along_term (h : IsMult θ) {y' t'} (e : T[false, m false • y', t'] s = 0) : T[true, m true • y', t'] (L.app (term y t m θ) s) = 0 := by
  rw [app_term h, ← along_mul h, ← along_comm, ← along_swap]; simp [e]

theorem term_eq_zero (h : IsMult θ) (e : T[true, m true • y, t] s = 0) : L.app (term y t m θ) s = 0 := by
  rw [app_term h, ← along_swap]; simp [e]

theorem mem_boxKer_single {x ψ} : s ∈ L.boxKer [a] (fun _ => x) (fun _ => ψ) ↔ ∀ Z y t, OnCell x ψ Z y t → L.only (eval a ⁻¹' Z) (T[a, y, t] s) = 0 := by
  simp only [mem_boxKer, List.mem_singleton, forall_eq, List.map_singleton, List.prod_singleton]
  exact ⟨fun h Z y t => h (fun _ => Z) (fun _ => y) fun _ => t, fun h _ _ _ => h _ _ _⟩

theorem series_mem_boxKer {L : Label K (Bool → Hs) (Bool → Γ) (Bool → G)} {s x ψ} (h : s ∈ L.boxKer [a] (fun _ => x) fun _ => ψ) (j) :
    L.series j s ∈ L.boxKer [a] (fun _ => x) fun _ => ψ := by
  rw [mem_boxKer_single] at h ⊢
  rintro Z y t ⟨m, u, e, l⟩
  have o (y) := isOper_point (σ := σ) a y t
  refine tsum_mem (s := LinearMap.ker (L.pointJets a Z y t))
    (isClosed_singleton.preimage ((continuous_only _).comp (Jets.continuous_app (o y)))) fun γ => ?_
  have n := L.app_act_app (j := j) (B := fun i f => f - taylorAlong (expo t i) a (fun _ => (γ a)⁻¹ • y) f) γ (o y) (.sub .id (o _)) ?_ s
  · have m' : MeasurableSet ((γ a)⁻¹ • Z) := by lamination_instances Hs Γ G; exact m.const_smul _
    have k := h _ ((γ a)⁻¹ • y) t ⟨m', toGt (γ a).1⁻¹ * u, by rw [mul_smul, e, ← point_smul]; exact congrArg _ (Γ.smul_eq_unitMat (γ a)⁻¹ y).symm,
      fun g k => by simpa [onLeaf, Γ.smul_G, mul_assoc] using l _ (Set.mem_inv_smul_set_iff.1 k)⟩
    rw [Jets.app_sub .id (o _), Jets.app_id, LinearMap.sub_apply, map_sub, map_sub, sub_eq_zero] at n
    have : eval a ⁻¹' Z = γ • (eval a ⁻¹' ((γ a)⁻¹ • Z) : Set (Bool → G)) := by ext; simp [Set.mem_smul_set_iff_inv_smul_mem]
    refine (congrArg (L.only _) n).trans ?_
    rw [only_app _ (o y), this, ← Label.act_only _ (measurable_pi_apply a m')]
    exact (congrArg (fun s => L.app _ (L.act j γ s)) k).trans (by simp)
  filter_upwards [Coef.eventually_has ((γ a)⁻¹ • y), Coef.eventually_has y] with 𝕜 k k'
  refine .of_forall fun i f g p q => ?_
  have lin {y : Hs} (k : 𝕜.Has y) := isLinear_onFactor (P := fun _ : Bool => Hs) (a := a) (fun _ l => isLinear_taylorPoly (fun v => l (k v)) (expo t i)) le_rfl
  simp only [← taylorAlong_const] at lin
  have c : IsFn 𝕜 (f - _) := p.sub ((lin k).isFn p)
  have d := taylorAlong_subst (a := a) (b := a) (y := y) (φ := (γ⁻¹ • ·)) (γ := unitMat ((γ a)⁻¹ : Γ))
    (fun z y => by rw [← Γ.smul_eq_unitMat]; funext b; by_cases h : b = a <;> simp [h]) c (expo t i)
  rw [← Γ.smul_eq_unitMat, (lin k).sub p ((lin k).isFn p), taylorAlong_taylorAlong (by simp), min_self, sub_self] at d
  refine (taylorAlong_mul (by simp) q (c.comp ((LeafAction.isFn (P := Bool → Hs) γ⁻¹).mono bot_le)) _).symm.trans ?_
  rw [← d, show (fun z => (0 : (Bool → Hs) → Cl) (γ⁻¹ • z)) = 0 from rfl, (lin k').zero, mul_zero, (lin k').zero]

end SteinbergRankThree.Lam.Exchange
