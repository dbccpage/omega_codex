import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.LatticeMapContinuity

noncomputable section
namespace QuaternionForms.DiscSeries
open GaussianFoundations.Laurent Set Function Filter Topology
open PowerSeries (X C coeff)
open scoped PowerSeries Matrix

variable {E κ ι B : Type} [VField E] [Fintype κ] [Fintype ι] [Ring B]

theorem isClosed_img (a : 𝒪 E) : IsClosed (img a : Set (𝒪 E)) := by
  refine isClosed_of_closure_subset fun b m => ?_
  have := Levels.presentation (Y := img a) (Submodule.fg_span_singleton _)
  rw [SetLike.mem_coe, ← img_le, ← iInf_level (Y := img a)]
  refine le_iInf fun s => closed_level s ?_
  have := closure_minimal (t := {c : 𝒪 E | Len (img b) (mulϖ s ⊤ ⊔ img a) ≤ .ofReal (s - lenTo s ((b - c : 𝒪 E) : E))}) (fun c k => ?_)
    (isClosed_le continuous_const (ENNReal.continuous_ofReal.comp (continuous_const.sub ((𝒪.continuous_lenTo s).comp (continuous_sub_left b))))) m
  · exact nonpos_iff_eq_zero.1 (le_trans this (by simp))
  rw [mem_ofPred, ← poleAt_eq_sub_lenTo (𝒪.v_nonneg _), ← Len_img_mulϖ]
  exact (Len.mono_left (X' := img (b - c) ⊔ img a) (img_le.2 (mem_img_sup.2 ⟨1, by simpa using k⟩))).trans (by simpa using Len.sup_sup (img (b - c)) (img a) (mulϖ s ⊤) (img a))

theorem isClosed_of_fg {Y : Submodule (𝒪 E)ᵐᵒᵖ (κ → 𝒪 E)} (g : Y.FG) : IsClosed (Y : Set (κ → 𝒪 E)) := by
  classical
  obtain ⟨S, a, i, rfl⟩ := Mx.exists_spread₁ g
  convert isClosed_iInter fun m => (isClosed_img a).preimage ((continuous_apply m).comp (continuous_const.matrix_mulVec continuous_id (A := fun _ => S)))
  ext; simp [Mx.mem_spread i]

theorem fg_img (a : Matrix κ ι B) : (Mx.img a).FG := Submodule.fg_range _

theorem exists_row (a : Matrix κ κ (𝒪 E)) (b : Matrix κ ι (𝒪 E)) :
    ∃ γ : Matrix ι κ (Const E), ∀ x y, a *ᵥ x + b *ᵥ y ∈ Mx.img (a + b * γ.map (𝒪.ofConst E)) := by
  obtain ⟨γ, -, h⟩ := Mx.exists_row_ring (z := ()) (VField.serves E) (a := fun _ : Unit => a) (b := fun _ => b) apart_unit
  exact ⟨γ, fun x y => ((h ()).point (.id _)).ge ⟨Sum.elim x y, Matrix.fromCols_mulVec_sumElim a b x y⟩⟩

theorem exists_unit_row [DecidableEq κ] {a : Matrix κ κ (𝒪 E)} {b : Matrix κ ι (𝒪 E)} (h : ∀ z, ∃ x y, a *ᵥ x + b *ᵥ y = z) :
    ∃ (γ : Matrix ι κ (Const E)) (W : Matrix κ κ (𝒪 E)), W * (a + b * γ.map (𝒪.ofConst E)) = 1 ∧ (a + b * γ.map (𝒪.ofConst E)) * W = 1 := by
  obtain ⟨γ, k⟩ := exists_row a b
  obtain ⟨W, e⟩ := (Matrix.mulVec_surjective_iff_exists_right_inverse (A := a + b * γ.map (𝒪.ofConst E))).1 fun z => let ⟨x, y, e⟩ := h z; e ▸ k x y
  exact ⟨γ, W, Mx.mul_eq_one_comm e, e⟩

theorem X_pow_tail (f : B⟦X⟧) (n) : X ^ n * Series.tail n f = f - ∑ i ∈ .range n, X ^ i * C (coeff i f) := by
  induction n with
  | zero => simp
  | succ n h => rw [Finset.sum_range_succ, ← sub_sub, ← h, Series.tail_eq n, pow_succ]; noncomm_ring

theorem map_sum_C {Z : Type} [Ring Z] {C : B →+* Z} {j : Z →+ κ → B} (h : ∀ f a m, j (f * C a) m = j f m * a) (b : ι → Z) (r : ι → B) :
    j (∑ m, b m * C (r m)) = Matrix.of (fun m l => j (b l) m) *ᵥ r := by ext; simp [h, Matrix.mulVec, dotProduct]

theorem exists_square (j : (𝒪 E)⟦X⟧ →+ κ → 𝒪 E) (h : ∀ f a m, j (f * C a) m = j f m * a)
    (k : ∀ (f : ℕ → (𝒪 E)⟦X⟧) m, Tendsto (fun n => j (X ^ n * f n) m) atTop (𝓝 0)) :
    ∃ φ : κ → (Const E)⟦X⟧, ∀ f, j f ∈ Mx.img (.of fun m l => j ((𝒪.ofConst E).series (φ l)) m) := by
  have t (f m) : Tendsto (fun n => ∑ i ∈ .range n, j (X ^ i) m * coeff i f) atTop (𝓝 (j f m)) := by
    simpa [X_pow_tail, h] using (k (Series.tail · f) m).const_sub (j f m)
  choose γ g using fun (n : ℕ) a => exists_row a (.of fun m (_ : Unit) => j (X ^ n) m)
  let J (n : ℕ) : Matrix κ κ (𝒪 E) := n.rec 0 fun n a => a + Matrix.of (fun m (_ : Unit) => j (X ^ n) m) * (γ n a).map (𝒪.ofConst E)
  let φ (l) : (Const E)⟦X⟧ := .mk fun n => γ n (J n) () l
  have e (n m l) : J n m l = ∑ i ∈ .range n, j (X ^ i) m * coeff i ((𝒪.ofConst E).series (φ l)) := by
    induction n with
    | zero => rfl
    | succ n e => rw [Finset.sum_range_succ, ← e]; simp [J, φ, Matrix.mul_apply]
  refine ⟨φ, fun f => ?_⟩
  have m (n) : (fun m => ∑ i ∈ .range n, j (X ^ i) m * coeff i f) ∈ Mx.img (J n) := by
    induction n with
    | zero => exact zero_mem _
    | succ n m =>
      obtain ⟨x, e⟩ := Mx.mem_img.1 m
      convert g n (J n) x fun _ => coeff n f using 1
      rw [e]; ext; simp [Finset.sum_range_succ, Matrix.mulVec, dotProduct]
  choose x m using fun n => Mx.mem_img.1 (m n)
  refine (isClosed_of_fg (fg_img _)).mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun i => ?_) (.of_forall fun n => Mx.mem_img.2 ⟨x n, rfl⟩)
  have := (t f i).sub (tendsto_finsetSum .univ fun l _ => Bounded.mul (tendsto_sub_nhds_zero_iff.2 (t ((𝒪.ofConst E).series (φ l)) i)) (x · l))
  simp only [← e, ← congrFun (m _) i] at this
  simpa [Matrix.mulVec, dotProduct, sub_mul] using this

theorem _root_.QuaternionForms.exists_square_part (j : (𝒪 E)⟦X⟧ →+ κ → 𝒪 E) (h : ∀ f a m, j (f * C a) m = j f m * a)
    (k : ∀ s, ∀ ε > 0, ∀ᶠ n in atTop, ∀ f m, rks s (j (X ^ n * f) m : E) < ε) :
    ∃ φ : κ → (Const E)⟦X⟧, ∀ f, ∃ r : κ → 𝒪 E, j f = j (∑ m, (𝒪.ofConst E).series (φ m) * C (r m)) := by
  refine (exists_square j h fun f m => 𝒪.tendsto_iff.2 fun s => ?_).imp fun φ e f => (e f).imp fun r e => by rw [map_sum_C h]; exact e.symm
  exact tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (rks_nonneg ..), fun ε p => (k s ε p).mono fun n k => by simpa using k (f n) m⟩

end QuaternionForms.DiscSeries
