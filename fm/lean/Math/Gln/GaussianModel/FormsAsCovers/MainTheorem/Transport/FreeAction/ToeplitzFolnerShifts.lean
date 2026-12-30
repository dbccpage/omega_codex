import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Scalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull

noncomputable section
namespace FormsAsCovers.Summit.Transport.Toeplitz
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Matrix Finset Filter Topology
open Cover.Model (Independent)
open scoped Pointwise

section
variable {F Φ α β ι : Type} [OpField F] [Fintype Φ] [DecidableEq Φ] [Fintype α] [Fintype β] [Fintype ι]

@[simp] theorem norm_move (J) (a : F) : ‖move J a‖ = ‖a‖ := by obtain ⟨g, e⟩ := exists_move_eq J a; rw [e, rank_smul]

@[simp] theorem norm_ev (a : F) : ‖ev a‖ = ‖a‖ := norm_move ..

@[simp] theorem norm_synonym (a : F) : ‖od a‖ = ‖a‖ := norm_move ..

variable (F Φ) in
theorem nonempty_units [Algebra ℚ F] [Nonempty Φ] : Nonempty (Matrix Φ Φ ℚ →+* F) := by
  obtain ⟨E, mul, one, -⟩ := exists_matrix_units F Φ
  refine ⟨.mk' ⟨⟨fun m => ∑ i, ∑ j, m i j • E i j, by simpa [Matrix.one_apply]⟩, fun a b => ?_⟩ (by simp [add_smul, sum_add_distrib])⟩
  change ∑ i, ∑ j, (a * b) i j • E i j = (∑ i, ∑ j, a i j • E i j) * ∑ i, ∑ j, b i j • E i j
  simp only [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, sum_smul]
  exact sum_comm.trans (sum_congr rfl fun j _ => by simp [Finset.mul_sum, mul, smul_smul, mul_comm])

variable (κ : Matrix Φ Φ ℚ →+* F)

theorem rk_eq_norm (A : Matrix Φ Φ F) (c : ∀ m i j, Commute (κ m) (A i j)) : Mx.rk A = Fintype.card Φ * ‖∑ i, ∑ j, κ (single i j 1) * A i j‖ := by
  let S : Matrix Φ Φ F := .of fun i j => κ (single j i 1)
  have mul i j k l : κ (single i j 1) * κ (single k l 1) = if j = k then κ (single i l 1) else 0 := by
    rw [← map_mul]; split <;> simp_all
  have inv : S * S = 1 := by
    ext i k; simp [S, Matrix.mul_apply, mul, ← map_sum, Matrix.one_apply, sum_single_one]
  have e : S * A * S = diagonal fun _ => ∑ i, ∑ j, κ (single i j 1) * A i j := by
    ext i l
    simp only [S, Matrix.mul_apply, of_apply, Finset.sum_mul, (c _ _ _).symm.right_comm, mul, diagonal_apply]
    split <;> simp [sum_comm (f := fun a b => κ (single a b 1) * A a b)]
  have le (A) : Mx.rk (S * A * S) ≤ Mx.rk A := (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  have := (le A).antisymm (by simpa [← Matrix.mul_assoc, inv, Matrix.mul_assoc A] using le (S * A * S))
  simpa [e, Mx.rk_diagonal] using this.symm

theorem norm_single (k) : Fintype.card Φ * ‖κ (single k k 1)‖ = 1 := by
  have := rk_eq_norm κ (diagonal (Pi.single k 1)) fun m i j => by simp only [diagonal_apply, Pi.single_apply]; split_ifs <;> simp
  simpa [Mx.rk_diagonal, diagonal_apply, Pi.single_apply, apply_ite norm] using this.symm

theorem norm_le {m : Matrix Φ Φ ℚ} {s : Finset Φ} (h : ∀ i, ∀ j ∉ s, m i j = 0) : Fintype.card Φ * ‖κ m‖ ≤ #s := by
  have e : m = m * ∑ k ∈ s, single k k 1 := by
    ext i j
    rw [Finset.mul_sum, Matrix.sum_apply, sum_eq_single j (fun k _ n => by simp [n.symm]) (by simpa using h i j)]; simp
  rw [e, map_mul, map_sum]
  grw [GaussianFoundations.Laurent.rank_mul_le_right, norm_sum_le, Finset.mul_sum]; simp [norm_single]

theorem rk_smul_le (c : F) (A : Matrix α β F) : Mx.rk (c • A) ≤ Mx.rk A := by
  classical
  rw [smul_eq_diagonal_mul A c]; exact Mx.rk_mul_le_right _ A

theorem rk_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix α β F) : Mx.rk (∑ i ∈ s, A i) ≤ ∑ i ∈ s, Mx.rk (A i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => grw [sum_cons, sum_cons, Mx.rk_add_le, ih]

theorem rk_le_smul {A : Matrix α β F} (c : ∀ m, ∃ R : Matrix β β F, A * R = κ m • A) {m} (n : m ≠ 0) : Mx.rk A ≤ Fintype.card Φ * Mx.rk (κ m • A) := by
  choose R c using c
  obtain ⟨i, j, n⟩ : ∃ i j, m i j ≠ 0 := by simpa [← Matrix.ext_iff] using n
  have e : A = ∑ k, κ (single k i (m i j)⁻¹) • (κ m • A * R (single j k 1)) := by
    simp only [Matrix.smul_mul, c, smul_smul, ← map_mul, ← sum_smul, ← map_sum, ← Matrix.mul_assoc]; simp [n, sum_single_one]
  refine ((congrArg Mx.rk e).trans_le (rk_sum_le ..)).trans ((sum_le_card_nsmul _ _ (Mx.rk (κ m • A)) fun k _ => ?_).trans (by simp))
  grw [rk_smul_le (κ (single k i _)), Mx.rk_mul_le_left]

theorem rk_unipotent {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (κ : Module.End ℚ V →+* F) (σ : ι → Module.End ℚ V) (A : ι → Matrix α β F)
    (c : ∀ m, ∃ R : Matrix β β F, ∀ k, A k * R = κ m • A k) {ρ : ℝ} (p : 0 ≤ ρ) (l : ∀ m ≠ 0, ρ ≤ Mx.rk (κ m • ∑ k, A k)) (U : Submodule ℚ V)
    (h : ∀ W ≤ U, W ≠ ⊥ → ∃ f : V →ₗ[ℚ] ℚ, ∃ v ∈ W, f v = 1 ∧ ∀ k, ∀ u ∈ W, f (σ k u) = f u) : Module.finrank ℚ U * ρ ≤ Mx.rk (∑ k, κ (σ k) • A k) := by
  classical
  let G (a b : Module.End ℚ V) := ∑ k, κ (a * σ k * b) • A k
  have left a b : diagonal (fun _ : α => κ a) * G 1 b = G a b := by simp [G, ← smul_eq_diagonal_mul, smul_sum, smul_smul, mul_assoc]
  choose R c using c
  have right a b e : G a b * R e = G a (b * e) := by simp only [G, Matrix.sum_mul, Matrix.smul_mul, c, smul_smul, ← map_mul, mul_assoc]
  suffices ∀ n : ℕ, ∀ W ≤ U, n ≤ Module.finrank ℚ W → ∀ π : Module.End ℚ V, (∀ v ∈ W, π v = v) → n * ρ ≤ Mx.rk (G 1 π) by
    simpa [G] using this _ U le_rfl le_rfl 1 fun _ _ => rfl
  intro n
  induction n with
  | zero => simp [Mx.rk_nonneg]
  | succ n ih =>
    intro W sub big π fix
    obtain ⟨f, v, m, one, inv⟩ := h W sub (by rintro rfl; simp at big)
    obtain ⟨N, k⟩ := (W ⊓ f.ker).exists_isCompl
    obtain ⟨π', mem, fix'⟩ : ∃ π' : Module.End ℚ V, (∀ u, π' u ∈ W ⊓ f.ker) ∧ ∀ u ∈ W ⊓ f.ker, π' u = u :=
      ⟨Submodule.projection _ _ k, Submodule.projection_apply_mem k, fun u m => Submodule.projection_apply_left k ⟨u, m⟩⟩
    have a := ih (W ⊓ f.ker) (inf_le_left.trans sub) (by
      have := Submodule.finrank_sup_add_finrank_inf_eq W f.ker; have := f.finrank_range_add_finrank_ker
      have := (W ⊔ f.ker).finrank_le; have := f.range.finrank_le.trans_eq (Module.finrank_self ℚ); omega) π' fix'
    have b := Model.rk_frobenius (diagonal fun _ : α => κ (f.smulRight v)) (G 1 π) (R π')
    have e := Mx.rk_mul_le_left (G (f.smulRight v) π) (R (f.smulRight v))
    have zero k : (f.smulRight v * σ k * π' : Module.End ℚ V) = 0 := by ext u; simp [inv k _ (mem u).1, show f (π' u) = 0 from (mem u).2]
    have same k : (f.smulRight v * σ k * (π * f.smulRight v) : Module.End ℚ V) = f.smulRight v := by ext u; simp [fix v m, inv k v m, one]
    rw [left, right, right, show π * π' = π' from LinearMap.ext fun u => fix _ (mem u).1, show G (f.smulRight v) π' = 0 by simp only [G, zero]; simp, Mx.rk_zero] at b
    rw [right, show G (f.smulRight v) (π * f.smulRight v) = κ (f.smulRight v) • ∑ k, A k by simp only [G, same, smul_sum]] at e
    have := l (f.smulRight v) fun z => by simpa [one] using congr(f ($z v))
    push_cast; linarith

end

variable {F G E α β ι : Type} [OpField F] [OpField G] [AddCommGroup E] [DecidableEq E] [Fintype α] [Fintype β] [Fintype ι] {A Φ S T : Finset E} {ε : ℝ}

def slide (Φ : Finset E) (w : E) : Matrix Φ Φ ℚ := .of fun s t => if w + t = s then 1 else 0

def IsFolner (A Φ : Finset E) (ε : ℝ) : Prop := ∃ T S, T ⊆ Φ ∧ Φ ⊆ S ∧ (∀ a ∈ A, ∀ t ∈ T, a + t ∈ Φ) ∧ (∀ a ∈ A, ∀ t ∈ Φ, a + t ∈ S) ∧
  (1 - ε) * #Φ ≤ #T ∧ #S ≤ (1 + ε) * #Φ

theorem exists_isFolner [Module ℚ E] (A : Finset E) (p : 0 < ε) : ∃ Φ : Finset E, Φ.Nonempty ∧ IsFolner A Φ ε := by
  obtain ⟨T, S, pos, le, h⟩ := Cover.Model.exists_folner (insert 0 A + insert 0 A) (lt_add_of_pos_right 1 p)
  have low : T ⊆ insert 0 A + T := subset_add_right _ (mem_insert_self ..)
  have high a (m : a ∈ insert 0 A) t (k : t ∈ insert 0 A + T) : a + t ∈ S := by
    obtain ⟨b, n, t, i, rfl⟩ := mem_add.1 k; exact add_assoc a b t ▸ h _ (add_mem_add m n) t i
  have sub : insert 0 A + T ⊆ S := fun t m => zero_add t ▸ high 0 (mem_insert_self ..) t m
  have a : (#T : ℝ) ≤ #(insert 0 A + T) := mod_cast card_le_card low
  have b : (#(insert 0 A + T) : ℝ) ≤ #S := mod_cast card_le_card sub
  exact ⟨_, .mono low (by simpa using pos), T, S, low, sub, fun _ m _ => add_mem_add (mem_insert_of_mem m), fun a m => high a (mem_insert_of_mem m), by nlinarith, by nlinarith⟩

theorem card_attach_le (sub : T ⊆ Φ) : #{t : Φ | t.1 ∈ T} = #T := by
  rw [← card_map (.subtype _)]; congr 1; ext t; simpa using @sub t

theorem IsFolner.norm_mul (h : IsFolner A Φ ε) (ne : Φ.Nonempty) (κ : Matrix Φ Φ ℚ →+* F) (a) {b} (m : b ∈ A) :
    ‖κ (slide Φ (a + b)) - κ (slide Φ a) * κ (slide Φ b)‖ ≤ ε := by
  obtain ⟨T, -, sub, -, h, -, l, -⟩ := h
  have := norm_le κ (m := slide Φ (a + b) - slide Φ a * slide Φ b) (s := ({t : Φ | t.1 ∈ T} : Finset Φ)ᶜ) fun s t k => by
    rw [Matrix.sub_apply, Matrix.mul_apply, sum_eq_single ⟨_, h b m t (by simpa using k)⟩ (fun u _ n => mul_eq_zero_of_right _ (ite_eq_right (n <| Subtype.ext ·.symm))) (by simp)]
    simp [slide, add_assoc]
  rw [card_compl, card_attach_le sub, Fintype.card_coe, Nat.cast_sub (card_le_card sub), map_sub, map_mul] at this
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 ne.card_pos)

def toeplitz (S T : Finset E) (w : ι → E) (p : ι → F) : Matrix S T F := .of fun s t => ∑ i, if w i + t = s then p i else 0

theorem rk_toeplitz {j : F →ₒ G} {x : AddChar E G} (h : Independent j x) (c : ∀ k s, Commute (x k) s) {w : ι → E} (p : ι → F) (sub : ∀ i, ∀ t ∈ T, w i + t ∈ S) :
    #T * ‖∑ i, j (p i) * x (w i)‖ ≤ Mx.rk (toeplitz S T w p) ∧ Mx.rk (toeplitz S T w p) ≤ #S * ‖∑ i, j (p i) * x (w i)‖ := by
  let L := Mx.lin (toeplitz S T w p)
  have eq v : ∑ s : S, x s * j (L v s) = (∑ i, j (p i) * x (w i)) * ∑ t : T, x t * j (v t) := by
    simp only [show ∀ s, L v s = ∑ t : T, (∑ i, if w i + t = s then p i else 0) * v t from fun _ => rfl, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine sum_comm.trans (sum_congr rfl fun t _ => sum_comm.trans (sum_congr rfl fun i _ => ?_))
    rw [sum_eq_single ⟨_, sub i t t.2⟩ (fun u _ n => by simp [Ne.symm (Subtype.ext_iff.not.1 n)]) (by simp)]
    simp [AddChar.map_add_eq_mul, mul_assoc, (c _ (j _)).left_comm]
  generalize ∑ i, j (p i) * x (w i) = q at eq
  obtain ⟨u, reg⟩ := OpField.regular q
  have a := h.Rk_le (Z := L.range) (by rintro _ ⟨v, rfl⟩; exact ⟨_, eq v⟩)
  have b := h.Rk_le (Z := L.ker) (y := 1 - u * q) fun v (z : L v = 0) => ⟨∑ t : T, x t * j (v t), by rw [sub_mul, mul_assoc, ← eq, z]; simp⟩
  have := (Rk.triangle ⊤ L.ker ⊥).trans (add_le_add ((Rk.range_left ..).ge.trans (Mx.Rk_img _).le) b)
  have n : ‖u * q‖ = ‖q‖ := (GaussianFoundations.Laurent.rank_mul_le_right ..).antisymm (by simpa [← mul_assoc, reg] using GaussianFoundations.Laurent.rank_mul_le_right q (u * q))
  have z := Mx.rk_nonneg (toeplitz S T w p)
  rw [Rk_top_pi, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add z (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    rank_one_sub (by rw [mul_assoc, ← mul_assoc q, reg]), n, Fintype.card_coe] at this
  exact ⟨by linarith, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((Mx.Rk_img _).ge.trans a)⟩

theorem IsFolner.norm_sum (k : IsFolner A Φ ε) (ne : Φ.Nonempty) (κ : Matrix Φ Φ ℚ →+* F) {j : F →ₒ G} {x : AddChar E G} (h : Independent j x)
    (c : ∀ k s, Commute (x k) s) {w : ι → E} (m : ∀ i, w i ∈ A) (p : ι → F) : |‖∑ i, ev (p i) * od (κ (slide Φ (w i)))‖ - ‖∑ i, j (p i) * x (w i)‖| ≤ ε := by
  obtain ⟨T, S, low, high, inner, outer, l, u⟩ := k
  have a := (rk_toeplitz h c p fun i => inner _ (m i)).1.trans (Mx.rk_submatrix_le (toeplitz Φ Φ w p) id fun t : T => ⟨t, low t.2⟩)
  have b : Mx.rk (toeplitz Φ Φ w p) ≤ _ := (Mx.rk_submatrix_le (toeplitz S Φ w p) (fun t : Φ => ⟨t, high t.2⟩) id).trans (rk_toeplitz h c p fun i => outer _ (m i)).2
  have e : Mx.rk (toeplitz Φ Φ w p) = #Φ * ‖∑ i, ev (p i) * od (κ (slide Φ (w i)))‖ := by
    rw [← Mx.rk_map (φ := ev (F := F)) norm_ev, rk_eq_norm (od.comp κ) ((toeplitz Φ Φ w p).map ev) fun _ _ _ => (commute_evenEmbedding_oddEmbedding ..).symm, Fintype.card_coe]
    congr 2
    simp only [toeplitz, map_apply, of_apply, map_sum, Finset.mul_sum, sum_comm (t := (univ : Finset ι))]
    refine sum_congr rfl fun i _ => ?_
    rw [matrix_eq_sum_single (slide Φ (w i))]
    simp only [map_sum, Finset.mul_sum, slide, of_apply]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by split <;> simp [(commute_evenEmbedding_oddEmbedding (p i) _).eq]
  have z : (0 : ℝ) < #Φ := Nat.cast_pos.2 ne.card_pos
  have q := And.intro (norm_nonneg (∑ i, j (p i) * x (w i))) (GaussianFoundations.Laurent.rank_le_one (∑ i, j (p i) * x (w i)))
  have s : (#T : ℝ) ≤ #Φ ∧ (#Φ : ℝ) ≤ #S := mod_cast And.intro (card_le_card low) (card_le_card high)
  rw [e] at a b
  exact abs_sub_le_iff.2 ⟨le_of_mul_le_mul_left (by nlinarith) z, le_of_mul_le_mul_left (by nlinarith) z⟩

theorem exists_lowest [Module ℚ E] {w : ι → E} {W : Submodule ℚ (Φ → ℚ)} (h : ∀ u ∈ W, ∀ t, u t ≠ 0 → ∀ i, w i + t ∈ Φ) (ne : W ≠ ⊥) :
    ∃ f : (Φ → ℚ) →ₗ[ℚ] ℚ, ∃ v ∈ W, f v = 1 ∧ ∀ i, ∀ u ∈ W, f (slide Φ (w i) *ᵥ u) = f u := by
  let N := Submodule.span ℚ {v | ∃ i, ∃ u ∈ W, slide Φ (w i) *ᵥ u - u = v}
  suffices ¬W ≤ N by
    obtain ⟨v, m, n⟩ := SetLike.not_le_iff_exists.1 this
    obtain ⟨f, n, z⟩ := N.exists_le_ker_of_notMem n
    exact ⟨(f v)⁻¹ • f, v, m, inv_mul_cancel₀ n, fun i u k => congrArg ((f v)⁻¹ * ·) (LinearMap.sub_mem_ker_iff.1 (z (Submodule.subset_span ⟨i, u, k, rfl⟩)))⟩
  intro le
  let e : (Φ → ℚ) →ₗ[ℚ] AddMonoidAlgebra ℚ E := Fintype.linearCombination ℚ fun t : Φ => .single t 1
  let one := AddMonoidAlgebra.lift ℚ ℚ E 1
  let J : Ideal (AddMonoidAlgebra ℚ E) := .span (W.map e)
  have mul i u (m : u ∈ W) : e (slide Φ (w i) *ᵥ u) = .single (w i) 1 * e u := by
    simp only [e, Fintype.linearCombination_apply, mulVec, dotProduct, sum_smul, Finset.mul_sum]
    refine sum_comm.trans (sum_congr rfl fun t _ => ?_)
    by_cases z : u t = 0
    · simp [z]
    rw [sum_eq_single ⟨_, h u m t z i⟩ (fun u _ n => by simp [slide, Ne.symm (Subtype.ext_iff.not.1 n)]) (by simp)]; simp [slide]
  have : N ≤ ((RingHom.ker one • J).restrictScalars ℚ).comap e := Submodule.span_le.2 <| by
    rintro _ ⟨i, u, m, rfl⟩
    change e _ ∈ RingHom.ker one • J
    rw [map_sub, mul i u m, ← sub_one_mul]
    exact Submodule.smul_mem_smul (by simp [one]) (Ideal.subset_span ⟨u, m, rfl⟩)
  obtain ⟨r, m, z⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (RingHom.ker one) J ((IsNoetherian.noetherian W).map e).span
    (Ideal.span_le.2 (Submodule.map_le_iff_le_comap.2 (le.trans this)))
  refine ne (W.eq_bot_iff.2 fun u k => funext fun t => ?_)
  have : e u = 0 := (mul_eq_zero.1 (z _ (Ideal.subset_span ⟨u, k, rfl⟩))).resolve_left (by rintro rfl; simp at m)
  simpa [e, Fintype.linearCombination_apply, Finsupp.single_apply] using congr(($this).coeff t)

theorem IsFolner.le_rk [Module ℚ E] (k : IsFolner A Φ ε) (ne : Φ.Nonempty) (κ : Matrix Φ Φ ℚ →+* F) {w : ι → E} (m : ∀ i, w i ∈ A) (B : ι → Matrix α β F)
    (c : ∀ m, ∃ R : Matrix β β F, ∀ k, B k * R = κ m • B k) : (1 - ε) * Mx.rk (∑ i, B i) ≤ Mx.rk (∑ i, κ (slide Φ (w i)) • B i) := by
  obtain ⟨T, -, sub, -, h, -, l, -⟩ := k
  have z : (0 : ℝ) < #Φ := Nat.cast_pos.2 ne.card_pos
  have p := Mx.rk_nonneg (∑ i, B i)
  let e := (LinearMap.toMatrixAlgEquiv' (R := ℚ) (n := Φ))
  let f := LinearMap.funLeft ℚ ℚ (Subtype.val : {t : Φ // t.1 ∉ T} → Φ)
  have := rk_unipotent (κ.comp e.toRingHom) (fun i => e.symm (slide Φ (w i))) B (fun _ => c _) (div_nonneg p z.le) (fun m n => (div_le_iff₀' z).2 (by
      simpa using rk_le_smul κ (A := ∑ i, B i) (m := e m) (fun m => (c m).imp fun _ h => by simp only [Matrix.sum_mul, h, smul_sum]) (by simpa))) f.ker
    fun W le => exists_lowest fun u k t n i => h _ (m i) _ (by_contra fun o => n (congrFun (le k) ⟨t, o⟩))
  have dim : #T ≤ Module.finrank ℚ f.ker := by
    have a := f.finrank_range_add_finrank_ker
    have b := f.range.finrank_le
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_subtype (fun t : Φ => t.1 ∈ T), card_attach_le sub, Fintype.card_coe] at b
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at a
    have := card_le_card sub; omega
  grw [← dim, ← l] at this
  simpa [mul_assoc, mul_div_cancel₀ _ z.ne'] using this

end FormsAsCovers.Summit.Transport.Toeplitz
