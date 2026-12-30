import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Operators
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.RowLaw

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent Matrix MulOpposite
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim

variable {R R' E ι κ : Type} [OpField R] [OpField R'] [VField E] [Fintype ι] [Fintype κ]

def dot {A : Type} [Ring A] (r : ι → A) : (ι → A) →ₗ[Aᵐᵒᵖ] A := ⟨⟨(r ⬝ᵥ ·), dotProduct_add r⟩, fun c x => by simp [dotProduct, Finset.sum_mul, mul_assoc]⟩

@[simp] theorem dot_apply {A : Type} [Ring A] (r x : ι → A) : dot r x = r ⬝ᵥ x := rfl

theorem dot_mul {A : Type} [Ring A] (r x : ι → A) (c : A) : r ⬝ᵥ (fun i => x i * c) = r ⬝ᵥ x * c := (dot r).map_smul (op c) x

theorem mul_dot {A : Type} [Ring A] (r x : ι → A) (c : A) : (fun i => c * r i) ⬝ᵥ x = c * r ⬝ᵥ x := by simp [dotProduct, Finset.mul_sum, mul_assoc]

theorem smul_dot (g : 𝔖) (r x : ι → R) : g • (r ⬝ᵥ x) = (g • r) ⬝ᵥ (g • x) := by simp [dotProduct, Finset.smul_sum]

theorem v_dot {r x : ι → E} (a : ∀ i, 0 ≤ v (r i)) (b : ∀ i, 0 ≤ v (x i)) : 0 ≤ v (r ⬝ᵥ x) := (integers E).sum_mem fun i _ => (integers E).mul_mem (a i) (b i)

def kerRow (r : ι → R) : (lin R).Sub ι := Op.null fun (_ : Unit) i => toOp R (r i)

theorem mem_kerRow {r x : ι → R} : x ∈ kerRow r ↔ r ⬝ᵥ x = 0 := Op.mem_null.trans Unique.forall_iff

theorem map_null {K K' : Lin} [Tensor K] [Tensor K'] (φ : SitedFieldEmbedding K K') {r : ι → Op K} {s : ι → Op K'} (h : ∀ i, φ (r i).graph = (s i).graph) :
    φ (Op.null fun _ : Unit => r) = Op.null fun _ : Unit => s := by simp [Op.null, h]

theorem linEmb_kerRow (φ : R →ₒ R') (r : ι → R) : linEmb φ (kerRow r) = kerRow fun i => φ (r i) := map_null _ fun _ => linEmb_graph ..

theorem perm_kerRow (g : 𝔖) (r : ι → R) : perm g (kerRow r) = kerRow (g • r) := SetLike.ext fun (x : ι → R) => by
  rw [Converse.perm_eq, Converse.mem_smul, mem_kerRow, mem_kerRow, ← smul_eq_zero_iff_eq g, smul_dot, smul_inv_smul]

theorem on_kerRow {S} {r : ι → R} (h : Lies S r) : On S (kerRow r) := on_iff_lies.2 (h.of fun g e => by rw [← Converse.perm_eq, perm_kerRow, e])

theorem excess_eq_rank_sub_rank_inf {K : Lin} [Ranked K] (X Y : K.Sub ι) : exc X Y = rk X - rk (X ⊓ Y) := by rw [exc]; linarith [rk_sup_add_inf X Y]

theorem exists_pivot (X : (lin R).Sub ι) (r : ι → R) : ∃ e : R, e * e = e ∧ (∀ x : ι → R, x ∈ X → e * r ⬝ᵥ x = r ⬝ᵥ x) ∧ (∃ x : ι → R, x ∈ X ∧ r ⬝ᵥ x = e) ∧ ‖e‖ = exc X (kerRow r) := by
  obtain ⟨u, m, h⟩ := Converse.exists_pivot (Converse.fg_mod X) (dot r)
  have k := Converse.dim_eq_lead (Converse.fg_mod X) (dot r)
  rw [Converse.lead_eq m h, show Converse.mod X ⊓ (dot r).ker = Converse.mod (X ⊓ kerRow r) from Submodule.ext fun _ => and_congr_right' mem_kerRow.symm,
    ← Converse.rk_eq_dim, ← Converse.rk_eq_dim] at k
  exact ⟨dot r u, h u m, h, ⟨u, m, rfl⟩, by rw [excess_eq_rank_sub_rank_inf]; linarith⟩

theorem excess_kerRow_le_norm {X : (lin R).Sub ι} {r : ι → R} {w : R} (h : ∀ x : ι → R, x ∈ X → w ∣ r ⬝ᵥ x) : exc X (kerRow r) ≤ ‖w‖ := by
  obtain ⟨_, -, -, ⟨x, m, rfl⟩, e⟩ := exists_pivot X r
  obtain ⟨c, k⟩ := h x m
  rw [← e, k]; exact rank_mul_le_left ..

theorem exists_inf (r s : ι → R) (l : exc ⊤ (kerRow r ⊓ kerRow s) ≤ 1) : ∃ t : ι → R, kerRow t = kerRow r ⊓ kerRow s := by
  obtain ⟨e, i, h, -, ne⟩ := exists_pivot ⊤ r
  obtain ⟨f, -, k, -, nf⟩ := exists_pivot (kerRow r) s
  obtain ⟨a, b, ab⟩ := exists_factor (x := f) (y := 1 - e) (by rw [rank_one_sub i, ne, nf]; simp only [excess_eq_rank_sub_rank_inf, top_inf_eq] at l ⊢; linarith)
  refine ⟨r + fun i => (1 - e) * b * s i, SetLike.ext fun (x : ι → R) => ?_⟩
  rw [Lin.Sub.mem_inf, mem_kerRow, mem_kerRow, mem_kerRow, add_dotProduct, mul_dot]
  refine ⟨fun z => ?_, fun z => by simp [z]⟩
  have : r ⬝ᵥ x = 0 := by simpa [mul_add, h x trivial, ← mul_assoc, mul_sub, i] using congrArg (e * ·) z
  rw [this, zero_add] at z
  exact ⟨this, by rw [← k x (mem_kerRow.2 this), ← ab, mul_assoc a, mul_assoc a, z, mul_zero]⟩

theorem exists_row {A : (lin R).Sub ι} (l : exc ⊤ A ≤ 1) : ∃ r : ι → R, kerRow r = A := by
  classical
  obtain ⟨e, m, h⟩ := Contact.exists_projection A
  have le (i) : A ≤ kerRow ((1 - e) i) := fun x k => mem_kerRow.2 (show ((1 - e) *ᵥ x) i = 0 by simp [sub_mulVec, h x k])
  have (s : Finset ι) : ∃ r : ι → R, kerRow r = s.inf fun i => kerRow ((1 - e) i) := by
    induction s using Finset.induction with
    | empty => exact ⟨0, top_unique fun _ _ => mem_kerRow.2 (by simp)⟩
    | insert i s _ ih =>
      obtain ⟨r, k⟩ := ih
      rw [Finset.inf_insert, ← k]
      exact exists_inf _ _ (le_trans (by gcongr; exact le_inf (le i) (k ▸ Finset.le_inf fun i _ => le i)) l)
  refine (this .univ).imp fun r k => k.trans (le_antisymm (fun (x : ι → R) k => ?_) (Finset.le_inf fun i _ => le i))
  have : (1 - e) *ᵥ x = 0 := funext fun i => mem_kerRow.1 (Finset.inf_le (f := fun i => kerRow ((1 - e) i)) (Finset.mem_univ i) k)
  rw [sub_mulVec, one_mulVec, sub_eq_zero, Contact.mulVec_eq_sum] at this
  rw [this]; exact (Converse.mod A).sum_mem fun j _ => (Converse.mod A).smul_mem _ (m j)

structure Primitive (A : (lin E).Sub ι) (r u : ι → E) : Prop where
  left (i) : 0 ≤ v (r i)
  right (i) : 0 ≤ v (u i)
  ker : kerRow r = A
  split (x : ι → E) : r ⬝ᵥ u * r ⬝ᵥ x = r ⬝ᵥ x

variable {A : (lin E).Sub ι} {r u t : ι → E}

namespace Primitive
variable (h : Primitive A r u)
include h

theorem mem (x : ι → E) : x - (fun i => u i * r ⬝ᵥ x) ∈ A := by rw [← h.ker, mem_kerRow, dotProduct_sub, dot_mul, h.split, sub_self]

theorem exists_dvd (t : ι → E) : ∃ w : E, ‖w‖ = exc A (kerRow t) ∧ ∀ x, w ∣ t ⬝ᵥ x - t ⬝ᵥ u * r ⬝ᵥ x :=
  (exists_pivot A t).imp fun w ⟨_, k, _, n⟩ => ⟨n, fun x => by rw [← dot_mul, ← dotProduct_sub]; exact ⟨_, (k _ (h.mem x)).symm⟩⟩

theorem eq_mul (l : A ≤ kerRow t) (x) : t ⬝ᵥ x = t ⬝ᵥ u * r ⬝ᵥ x := by rw [← sub_eq_zero, ← dot_mul, ← dotProduct_sub]; exact mem_kerRow.1 (l (h.mem x))

theorem copy (g : 𝔖) : Primitive (g • A) (g • r) (g • u) := ⟨by simpa using h.left, by simpa using h.right, by rw [← perm_kerRow, h.ker]; rfl, fun x => by
  simpa only [smul_mul', smul_dot, smul_inv_smul] using congrArg (g • ·) (h.split (g⁻¹ • x))⟩

end Primitive

theorem exists_clear (r : ι → E) (s : Finset ι) : ∃ d, IsUnit d ∧ ∀ i ∈ s, 0 ≤ v (d * r i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert i s _ ih =>
    obtain ⟨d, u, h⟩ := ih
    obtain ⟨c, w, a, b, -⟩ := exists_fraction_left (d * r i)
    exact ⟨c * d, w.mul u, by simp only [Finset.forall_mem_insert, mul_assoc]; exact ⟨b, fun j m => (integers E).mul_mem a (h j m)⟩⟩

theorem exists_primitive (l : exc ⊤ A ≤ 1) {S : Set Site} (c : S.Countable) (o : On Sᶜ A) : ∃ r u, Primitive A r u ∧ Lies Sᶜ r ∧ Lies Sᶜ u := by
  suffices ∃ r u, Primitive A r u by
    obtain ⟨r, u, h⟩ := this
    obtain ⟨g, e, k⟩ := (on_iff_lies.1 o).exists_copy c (Nominal.lies (r, u))
    exact ⟨_, _, e ▸ h.copy g, lies_prod.1 k⟩
  obtain ⟨t, ker⟩ : ∃ t : ι → 𝒪 E, ∀ x : ι → E, (t · : ι → E) ⬝ᵥ x = 0 ↔ x ∈ A := by
    obtain ⟨r, rfl⟩ := exists_row l
    obtain ⟨d, u, h⟩ := exists_clear r .univ
    exact ⟨fun i => .mk _ (h i (by simp)), fun x => by rw [mem_kerRow, ← u.mul_right_eq_zero (b := r ⬝ᵥ x), ← mul_dot]; rfl⟩
  obtain ⟨g, e⟩ := QuaternionForms.exists_eq_img (I := (Submodule.span _ (.range t) : RIdeal (𝒪 E))) (Submodule.fg_span (Set.finite_range t))
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge (mem_img.2 dvd_rfl))
  choose s hs using fun i => mem_img.1 (e.le (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨p, proj⟩ := Contact.exists_isProj A
  obtain ⟨r, int, eq⟩ : ∃ r : ι → E, (∀ i, 0 ≤ v (r i)) ∧ ∀ x, r ⬝ᵥ x = (s · : ι → E) ⬝ᵥ (x - p *ᵥ x) :=
    ⟨(s · : ι → E) - (s · : ι → E) ᵥ* p, fun i => (integers E).sub_mem (s i).2 (v_dot (fun j => (s j).2) fun j => Mx.le_v.1 proj.int j i), by simp [dotProduct_mulVec]⟩
  have mul (x) : g * r ⬝ᵥ x = (t · : ι → E) ⬝ᵥ x := by
    rw [eq, ← mul_dot]; simp only [← 𝒪.coe_mul, ← hs]; rw [dotProduct_sub, (ker _).2 (proj.mem x), sub_zero]
  have zero (x : ι → E) : r ⬝ᵥ x = 0 ↔ x ∈ A := ⟨fun z => by rw [← ker, ← mul, z, mul_zero], fun m => by simp [eq, proj.fix m]⟩
  refine ⟨r, fun i => (u i).unop, int, fun i => (u i).unop.2, SetLike.ext fun x => mem_kerRow.trans (zero x), fun x => ?_⟩
  rw [← sub_eq_zero, ← dot_mul, ← dotProduct_sub, zero, ← ker, dotProduct_sub, dot_mul, ← mul x, ← hu, sub_eq_zero]
  exact congrArg (· * _) (map_sum (𝒪.incl E) (fun i => u i • t i) _).symm

end FormsAsCovers.Blur.Thick.Rules
