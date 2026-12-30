import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SurfaceSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Bell
open Function
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [AddCommGroup M] [Module S M] {τ : Bool → ℍ} (T : Bell τ)

abbrev Point := Bool × Bool → Fin T.side

theorem degree_le (f i : Bool) : T.degree f i ≤ T.side := by have := T.lt_side f; unfold degree; split <;> omega

theorem e_le (f : Bool) : T.e f ≤ T.side := by
  have := T.lt_side f
  have : T.e f ≤ T.c f := le_of_mul_le_mul_left (by rw [T.det]; omega) (T.pos f).1
  omega

def InBox (lo hi : Bool × Bool → ℕ) (p : T.Point) : Prop := ∀ k, lo k ≤ p k ∧ p k < hi k

section
variable [HasDim S] [FinMod S M] {A : Submodule S (T.Point → M)} (lo hi : Bool × Bool → ℕ) (l : ∀ k, hi k ≤ T.side)
include l

theorem size_box : size S (Subtype (T.InBox lo hi) → M) = (∏ k, (hi k - lo k) : ℕ) * size S M := by
  have e : Subtype (T.InBox lo hi) ≃ ∀ k, Set.Ico (lo k) (hi k) :=
    { toFun p k := ⟨p.1 k, p.2 k⟩, invFun p := ⟨fun k => ⟨p k, (p k).2.2.trans_le (l k)⟩, fun k => (p k).2⟩ }
  rw [size, realDim_top_fun, Nat.card_congr e]; simp

theorem realDim_le_box (h : ∀ w ∈ A, (∀ p, T.InBox lo hi p → w p = 0) → w = 0) : realDim A ≤ (∏ k, (hi k - lo k) : ℕ) * size S M :=
  T.size_box (S := S) (M := M) lo hi l ▸ realDim_le_of_injOn (.funLeft S M Subtype.val) (by simp) fun w m z => h w m fun p b => congrFun z ⟨p, b⟩

theorem box_le_realDim (h : ∀ v : T.Point → M, (∀ p, ¬T.InBox lo hi p → v p = 0) → ∃ w ∈ A, ∀ p, T.InBox lo hi p → w p = v p) :
    (∏ k, (hi k - lo k) : ℕ) * size S M ≤ realDim A := by
  classical
  refine T.size_box (S := S) (M := M) lo hi l ▸ (realDim_mono fun v _ => ?_).trans (realDim_map_le (.funLeft S M Subtype.val) A)
  obtain ⟨w, m, e⟩ := h (fun p => if b : T.InBox lo hi p then v ⟨p, b⟩ else 0) (by simp +contextual)
  exact ⟨w, m, funext fun p => by simpa [p.2] using e p p.2⟩

end

variable [Module ℂ M] [Fintype ι] [DecidableEq ι] (F : Sheaf S M ι τ) (e : Bool ↪ ι) {f f' i i' : Bool} {w : T.Point → M} {p : T.Point}

def node (f i : Bool) : Fin (T.degree f i) → Fin T.side := Fin.castLE (T.degree_le f i)

def twist (f i : Bool) (p : T.Point) : ℂ := 2 * T.b f * T.grid f (p (f, !i))

theorem apart_node (f i : Bool) : Apart (τ f) (T.grid f ∘ T.node f i) := (T.apart f).comp (Fin.castLE_injective _)

@[simp] theorem twist_update (x) : T.twist f i (update p (f, i) x) = T.twist f i p := by simp [twist]

theorem twist_update_of_ne (h : f ≠ f') (x) : T.twist f i (update p (f', i') x) = T.twist f i p := by simp [twist, h]

variable {T F e} in
theorem mem_axis : w ∈ T.axis F e f i ↔
    ∀ p, ∃ φ ∈ F.Γ f (Pi.single (e i) 1) (T.degree f i) (T.twist f i p), ∀ x, φ (T.grid f x) = w (update p (f, i) x) := by
  simp [axis, twist, funext_iff]

variable {T F e} in
theorem eq_zero_of_mem (m : w ∈ T.axis F e f i) (z : ∀ x : Fin T.side, x < T.degree f i → w (update p (f, i) x) = 0) : w p = 0 := by
  obtain ⟨φ, m, k⟩ := mem_axis.1 m p
  simpa [k] using congrFun ((F.flat f (by simp)).eq_zero m (T.apart_node f i) (by simp) fun j => (k _).trans (z _ j.2)) (T.grid f (p (f, i)))

theorem realDim_axis_inf_le [HasDim S] [FinMod S M] (i i' : Bool) :
    realDim (T.axis F e true i ⊓ T.axis F e false i') ≤ T.side ^ 2 * (T.degree true i * T.degree false i') * size S M := by
  refine (T.realDim_le_box (A := T.axis F e true i ⊓ T.axis F e false i') 0
    (fun k => if k = (true, i) ∨ k = (false, i') then T.degree k.1 k.2 else T.side) (fun k => by split <;> simp [degree_le])
    fun w m z => funext fun p => eq_zero_of_mem m.1 fun x a => eq_zero_of_mem m.2 fun y b => z _ fun k => ⟨Nat.zero_le _, ?_⟩).trans_eq ?_
  · dsimp only; split_ifs with h
    · obtain rfl | rfl := h <;> simpa
    · exact Fin.is_lt _
  · congr 1; cases i <;> cases i' <;> simp [Fintype.prod_prod_type] <;> ring

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

def fill (f i : Bool) : Module.End S (T.Point → M) := .pi fun p => ∑ j,
  (F.Γ f (Pi.single (e i) 1)).lag (τ f) (T.twist f i p) (T.grid f ∘ T.node f i) j (T.grid f (p (f, i))) ∘ₗ .proj (update p (f, i) (T.node f i j))

theorem fill_mem (f i : Bool) (w : T.Point → M) : T.fill F e f i w ∈ T.axis F e f i := mem_axis.2 fun p =>
  ⟨_, Line.cast ((F.flat f (by simp)).sum_lagrange_mem _ (T.grid f ∘ T.node f i) fun j => w (update p (f, i) (T.node f i j))) (by simp) rfl, by simp [fill]⟩

theorem fill_comm (h : f ≠ f') (k : i ≠ i') (w : T.Point → M) : T.fill F e f i (T.fill F e f' i' w) = T.fill F e f' i' (T.fill F e f i w) := by
  have n : (f, i) ≠ (f', i') := by simp [h]
  ext p
  simp only [fill, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, T.twist_update_of_ne h,
    T.twist_update_of_ne h.symm, update_of_ne n, update_of_ne n.symm, update_comm n]
  rw [Finset.sum_comm]
  congr! 2
  exact LinearMap.congr_fun (F.commute_lagrangeBasis (.mixed h (by simp) (by simp) (by simp [k])) ..) _

variable {T F e}

theorem fill_eq (m : w ∈ T.axis F e f i) : T.fill F e f i w = w := funext fun p => by
  obtain ⟨φ, m, k⟩ := mem_axis.1 m p
  simpa [fill, k] using ((F.flat f (by simp)).eq_sum_lagrangeBasis m (T.apart_node f i) (by simp) (T.grid f (p (f, i)))).symm

theorem fill_of_lt (l : p (f, i) < T.degree f i) : T.fill F e f i w p = w p := by
  simpa [fill, node] using (F.flat f (s := Pi.single (e i) 1) (by simp)).sum_lagrangeBasis_apply (T.apart_node f i) (T.twist f i p)
    (fun j => w (update p (f, i) (T.node f i j))) ⟨_, l⟩

theorem fill_eq_zero (z : ∀ x, w (update p (f, i) x) = 0) : T.fill F e f i w p = 0 := by simp [fill, z]

theorem fill_mem_of_mem (h : f ≠ f') (k : i ≠ i') (m : w ∈ T.axis F e f' i') : T.fill F e f i w ∈ T.axis F e f' i' := by
  rw [← fill_eq m, T.fill_comm F e h k]; apply fill_mem

variable (T F e) in
theorem le_realDim_axis [HasDim S] [FinMod S M] (f i : Bool) : T.side ^ 3 * T.degree f i * size S M ≤ realDim (T.axis F e f i) := by
  refine (T.box_le_realDim 0 (fun k => if k = (f, i) then T.degree f i else T.side) (fun k => by split <;> simp [degree_le])
    fun v _ => ⟨_, T.fill_mem F e f i v, fun p b => fill_of_lt (by simpa using (b (f, i)).2)⟩).trans_eq' ?_
  congr 1; cases f <;> cases i <;> simp [Fintype.prod_prod_type] <;> ring

end Bell
