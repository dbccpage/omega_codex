import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Colength
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.GenericKernelLength

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Submodule LinearMap Filter Topology
universe u
variable {M : Weights} {R : Type u} [Ring R] {μ : M.nef} {V : Submodule ℚ M.S}

inductive Free : M.nef → Submodule ℚ M.S → Prop
  | net {μ : M.nef} {V n} {s : Fin n → M.S} : M.IsNet μ s → (∀ i, s i ∈ V) → V ≤ M.sec μ → Free μ V
  | one : Free 0 (M.sec 0)
  | mul {μ ν V W U} : Free μ V → Free ν W → (∀ s ∈ V, ∀ t ∈ W, s * t ∈ U) → U ≤ M.sec (μ + ν) → Free (μ + ν) U

theorem Free.le (h : Free μ V) : V ≤ M.sec μ := by cases h; exacts [‹_›, le_rfl, ‹_›]

theorem free_sec (μ : M.nef) : Free μ (M.sec μ) := by
  suffices ∀ μ ∈ AddSubmonoid.closure {μ | ∃ (n : ℕ) (s : Fin n → M.S), M.IsNet μ s}, ∃ h, Free ⟨μ, h⟩ (M.sec μ) from (this _ (M.nef_le μ.2)).2
  intro μ h
  induction h using AddSubmonoid.closure_induction with
  | mem μ h => obtain ⟨n, s, h⟩ := h; exact ⟨M.net_nef h, .net h (M.net_mem h) le_rfl⟩
  | zero => exact ⟨_, .one⟩
  | add _ _ _ _ h k => exact ⟨_, h.2.mul k.2 (fun _ h _ => M.mul_mem h) le_rfl⟩

@[simps] def Free.sect (h : Free μ V) (s : V) : Sect M := ⟨s, μ, h.le s.2⟩

section
variable (P : NefGradedModule M R) {a b : M.nef} {x y : Sect M}

def null (x : Sect M) (a : M.nef) : Submodule R (P.obj a) := ker (P.act a (a + x.deg) x.val)

def nulls (X : List (Sect M)) (a : M.nef) : Submodule R (P.obj a) := ⨅ x ∈ X, null P x a

variable {P} {X : List (Sect M)}

theorem mem_null (e : a + x.deg = b) {z} : z ∈ null P x a ↔ P.act a b x.val z = 0 := by subst e; rfl
theorem nulls_cons : nulls P (x :: X) a = nulls P X a ⊓ null P x a := by simp [nulls, iInf_or, iInf_inf_eq, inf_comm]

theorem null_mul : null P (x * y) a = (null P y (a + x.deg)).comap (P.act a _ x.val) := by
  ext z; rw [Submodule.mem_comap, mem_null (x := y) rfl, P.act_act (y.mem_sub rfl) (x.mem_sub rfl), mem_null (x := x * y) (add_assoc ..).symm, mul_comm]; rfl

theorem null_le_mul : null P x a ≤ null P (x * y) a := null_mul (P := P) ▸ ker_le_comap _

def Free.act (h : Free μ V) (P : NefGradedModule M R) (a : M.nef) : V →+ P.obj a →ₗ[R] P.obj (a + μ) :=
  .mk' (P.act a _ ·) fun s t => LinearMap.ext (P.act_add ((h.sect s).mem_sub rfl) ((h.sect t).mem_sub rfl))

theorem Free.null_eq (h : Free μ V) (s) : null P (h.sect s) a = ker (h.act P a s) := rfl

variable [Length R] [∀ a, Short R (P.obj a)]

theorem length_nulls_mul_le : rlen (nulls P (x * y :: X) a) ≤ rlen (nulls P (x :: X) a) + rlen (nulls P (y :: X) (a + x.deg)) := by
  rw [← length_inf_ker_add_map (P.act a (a + x.deg) x.val)]; simp only [nulls_cons]
  refine add_le_add (realLength_mono (inf_le_inf_right _ inf_le_left)) (realLength_mono (map_le_iff_le_comap.2 ?_))
  simp only [Submodule.comap_inf, nulls, Submodule.comap_iInf, ← null_mul]; gcongr; rw [mul_comm]; exact null_le_mul

variable (h : Free μ V)

def Free.kernel (P : NefGradedModule M R) (X : List V) (a : M.nef) : ℝ := ⨅ s, rlen (nulls P (h.sect s :: X.map h.sect) a)

theorem Free.semi (X a) : Semi fun s => rlen (nulls P (h.sect s :: X) a) := by
  have : IsAddTorsionFree (nulls P X a) := (injective_subtype _).isAddTorsionFree (nulls P X a).subtype.toAddMonoidHom
  convert semi_ker.comp (AddMonoidHom.mk' (fun s => h.act P a s ∘ₗ (nulls P X a).subtype) (by simp [add_comp])) with s
  rw [← realLength_map (injective_subtype _), AddMonoidHom.mk'_apply, ker_comp, map_comap_subtype, nulls_cons]; rfl

omit [∀ a, Short R (P.obj a)] in
theorem Free.kernel_nonneg (X a) : 0 ≤ h.kernel P X a := Real.iInf_nonneg fun _ => realLength_nonneg _

theorem Free.kernel_le (s : V) (X : List V) (a) (n : ℕ) :
    n * h.kernel P X a ≤ P.hilbert a + ∑ k ∈ .range n, ∑ r ∈ .range k, h.kernel P (s :: X) (a + r • μ) := by
  refine ge_of_tendsto' (.const_add _ (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun r _ => (h.semi ..).tendsto)) fun x => ?_
  let y (t : ℕ) := h.sect (x + t • s)
  have d (k) : (∏ t ∈ .range k, y t).deg = k • μ := by induction k <;> simp [Finset.prod_range_succ, *, y, succ_nsmul]
  have u (k m) (l : m ≤ k) : rlen (nulls P ((∏ t ∈ .range m, y t) :: y k :: X.map h.sect) a) ≤
      ∑ r ∈ .range m, rlen (nulls P (h.sect x :: (s :: X).map h.sect) (a + r • μ)) := by
    induction m with
    | zero =>
      have : null P 1 a = ⊥ := by ext; simp [mem_null (x := 1) (add_zero a)]
      simp [nulls_cons, this]
    | succ m i =>
      grw [Finset.prod_range_succ, Finset.sum_range_succ, length_nulls_mul_le, i (by omega)]; rw [d]; gcongr; intro z
      simp only [List.map_cons, nulls_cons, Submodule.mem_inf, y, h.null_eq, LinearMap.mem_ker, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply]
      rintro ⟨⟨p, q⟩, r⟩
      obtain ⟨j, rfl⟩ := exists_add_of_le l
      have : h.act P _ s z = 0 := nsmul_right_injective j.succ_ne_zero (by dsimp only; linear_combination (norm := module) q - r)
      simp_all
  suffices n * h.kernel P X a ≤ rlen (nulls P ((∏ t ∈ .range n, y t) :: X.map h.sect) a) +
      ∑ k ∈ .range n, ∑ r ∈ .range k, rlen (nulls P (h.sect x :: (s :: X).map h.sect) (a + r • μ)) from
    this.trans (add_le_add (realLength_mono le_top) le_rfl)
  induction n with
  | zero => simp
  | succ n i =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    specialize u n n le_rfl
    generalize ∏ t ∈ .range n, y t = z at *
    have k : h.kernel P X a ≤ rlen (nulls P (y n :: X.map h.sect) a) := ciInf_le (h.semi ..).bdd _
    have e := length_sup_add_inf₂ (nulls P (z :: X.map h.sect) a) (nulls P (y n :: X.map h.sect) a)
    rw [show nulls P (z :: X.map h.sect) a ⊓ nulls P (y n :: X.map h.sect) a = nulls P (z :: y n :: X.map h.sect) a by
      simp only [nulls_cons]; ac_rfl] at e
    have : nulls P (z :: X.map h.sect) a ⊔ nulls P (y n :: X.map h.sect) a ≤ nulls P (z * y n :: X.map h.sect) a := by
      simp only [nulls_cons]; exact sup_le (by grw [← null_le_mul]) (by grw [mul_comm, ← null_le_mul])
    linarith [realLength_mono this]

end

variable [Length R] {ι : Type} {l : Filter ι} {P : ι → NefGradedModule M R} [∀ i a, Short R ((P i).obj a)] {f : M.nef → ℝ}

theorem Free.tendsto_kernel (h : Free μ V) (b : ∀ a, Tendsto (fun i => (P i).hilbert a) l (𝓝 (f a)))
    (j : ∀ {μ : M.nef} {n} {s : Fin n → M.S}, M.IsNet μ s → ∀ a, Tendsto (fun i => rlen (⨅ k, ker ((P i).act a (a + μ) (s k)))) l (𝓝 0)) (a) :
    Tendsto (fun i => h.kernel (P i) [] a) l (𝓝 0) := by
  induction h generalizing a with
  | @net μ V n s N m e =>
    generalize Free.net N m e = h
    suffices ∀ X, (∀ a, Tendsto (fun i => h.kernel (P i) X a) l (𝓝 0)) → Tendsto (fun i => h.kernel (P i) [] a) l (𝓝 0) from
      this (.ofFn fun k => ⟨_, m k⟩) fun a => squeeze_zero (fun _ => h.kernel_nonneg ..) (fun i => ciInf_le_of_le (h.semi ..).bdd 0
        (realLength_mono (le_iInf fun k => iInf₂_le (h.sect ⟨_, m k⟩) (by simp)))) (j N a)
    intro X
    induction X with
    | nil => exact fun k => k a
    | cons s X r =>
      refine fun k => r fun a => tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (h.kernel_nonneg ..), fun ε p => ?_⟩
      obtain ⟨n, o⟩ := exists_lt_nsmul p (f a)
      exact (((b a).add (tendsto_finsetSum (.range n) fun m _ => tendsto_finsetSum (.range m) fun r _ => k (a + r • μ))).eventually_lt_const
        (u := n * ε) (by simpa using o)).mono fun i e => lt_of_mul_lt_mul_left ((h.kernel_le s X a n).trans_lt e) n.cast_nonneg
  | one =>
    refine squeeze_zero (fun _ => Free.kernel_nonneg ..) (fun i => ciInf_le_of_le (Free.semi ..).bdd ⟨1, M.one_mem⟩ ?_) tendsto_const_nhds
    have : null (P i) 1 a = ⊥ := by ext; simp [mem_null (x := 1) (add_zero a)]
    change rlen (nulls _ [1] a) ≤ _; simp [nulls_cons, this]
  | @mul μ ν V W U h k m e p q =>
    refine squeeze_zero (fun _ => Free.kernel_nonneg ..) (fun i => ?_) (by simpa using (p a).add (q (a + μ)))
    exact le_ciInf_add_ciInf fun s t => ciInf_le_of_le (Free.semi ..).bdd ⟨_, m _ s.2 _ t.2⟩ (length_nulls_mul_le (x := h.sect s) (y := k.sect t))

end SteinbergRankThree.Bundles.Curves.Forms
