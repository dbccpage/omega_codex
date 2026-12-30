import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Maass.Reduction.ValuationRanks.Valuations
open Maass.Adic (Scalars)

variable {L : Lin} [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t : ℝ} (ϖ : Prevaluation L)

abbrev val : Spec L ϖ.Ω := ϖ.point.toSpec

instance : CoeFun (Prevaluation L) fun _ => ℝ → Scalars L := ⟨power⟩
attribute [simp] ne_zero

structure Proper : Prop where
  onto {ι : Type} [Finite ι] (Y : ϖ.Ω.Sub ι) : ∃ X, ϖ.point X = Y
  rich : IsRich ϖ.Ω
  small {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} {a'} : HasValue ϖ.val a a' →
    Tendsto (fun s => pol ϖ.val ((ϖ s)⁻¹ • a)) (𝓝[>] 0) (𝓝 (rk a'.range))
  large {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} : pol ϖ.val a ≤ 0 → Tendsto (fun s => pol ϖ.val ((ϖ s)⁻¹ • a)) atTop (𝓝 (rk a.range))

def Saturated : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat (ι ⊕ ι) κ) (A C : ℕ → L.Sub ι) ⦃θ⦄, 0 < θ →
  ∃ B : L.Sub ι, ∀ m, Tendsto (fun n => ϖ.test θ f ((A n).prod (C m))) (hyperfilter ℕ) (𝓝 (ϖ.test θ f (B.prod (C m))))

variable {ϖ} in
theorem pol_smul_le {z : Scalars L} (h : pol ϖ.val (Scalars.val z) ≤ 0) (a : L.Map ι κ) : pol ϖ.val (z • a) ≤ pol ϖ.val a :=
  (pol_comp ..).trans (by simp [pol_diag h])

@[simp] theorem pol_perm (g) (a : L.Map ι κ) : pol ϖ.val ((perm g).onMap a) = pol ϖ.val a := by
  rw [pol, poles, ← Hom.map_graph, ϖ.point.map_perm, ← Hom.map_comap, Emb.rk_eq]; rfl

def r (s : ℝ) (a : L.Map ι κ) : ℝ := pol ϖ.val ((ϖ s)⁻¹ • a)

variable (s t) (a a' : L.Map ι κ) (b : L.Map κ μ)

@[simp] theorem r_nonneg : 0 ≤ ϖ.r s a := pol_nonneg ..
theorem r_le_rk : ϖ.r s a ≤ rk a.range := (pol_le_rk ..).trans (by rw [range_smul (by simp)])
theorem r_le_card : ϖ.r s a ≤ Nat.card κ := (ϖ.r_le_rk ..).trans (rk_le_card _)
@[simp] theorem r_zero : ϖ.r s (0 : L.Map ι κ) = 0 := by simp [r]
@[simp] theorem r_perm (g) : ϖ.r s ((perm g).onMap a) = ϖ.r s a := by rw [r, ← perm_smul, pol_perm, r]

@[simp] theorem r_inv_smul : ϖ.r s ((ϖ t)⁻¹ • a) = ϖ.r (s + t) a := by
  have := ϖ.ne_zero s; have := ϖ.ne_zero t; have := ϖ.ne_zero (s + t)
  refine le_antisymm (le_of_eq_of_le ?_ (pol_smul_le (ϖ.le_mul s t) _)) (le_of_eq_of_le ?_ (pol_smul_le (ϖ.mul_le s t) _)) <;>
    simp only [r, smul_smul] <;> congr 2 <;> field_simp

@[simp] theorem r_smul : ϖ.r s (ϖ t • a) = ϖ.r (s - t) a := by
  have := ϖ.r_inv_smul (s - t) t (ϖ t • a); rwa [inv_smul_smul₀ (by simp), sub_add_cancel, eq_comm] at this

theorem r_at_zero : ϖ.r 0 a = pol ϖ.val a := by
  have := ϖ.r_smul 0 0 a; rwa [sub_zero, r, inv_smul_smul₀ (by simp), eq_comm] at this

theorem monotone_r : Monotone (ϖ.r · a) := monotone_iff_forall_lt.2 fun s t l => by
  have := pol_smul_le (ϖ.zero (sub_pos.2 l)).pol_eq.le ((ϖ t)⁻¹ • a)
  rwa [smul_comm, ← r, r_smul, sub_sub_cancel] at this

@[gcongr] theorem r_mono {s t} (l : s ≤ t) : ϖ.r s a ≤ ϖ.r t a := ϖ.monotone_r a l

theorem r_add : ϖ.r s (a + a') ≤ ϖ.r s a + ϖ.r s a' := by rw [r, smul_add]; exact pol_add ..

theorem r_comp : ϖ.r (s + t) (b.comp a) ≤ ϖ.r s b + ϖ.r t a := by rw [← r_inv_smul, r, ← comp_smul, ← smul_comp]; exact pol_comp ..

variable {a a' b}

theorem r_comp_left (h : pol ϖ.val b ≤ 0) : ϖ.r s (b.comp a) ≤ ϖ.r s a := by
  have := ϖ.r_comp 0 s a b; rw [zero_add, r_at_zero] at this; linarith

theorem r_comp_right (h : pol ϖ.val a ≤ 0) : ϖ.r s (b.comp a) ≤ ϖ.r s b := by
  have := ϖ.r_comp s 0 a b; rw [add_zero, r_at_zero] at this; linarith

@[simp] theorem r_neg : ϖ.r s (-a) = ϖ.r s a := by
  have (a : L.Map ι κ) : ϖ.r s (-a) ≤ ϖ.r s a := le_of_eq_of_le (by congr 1; ext; simp) (ϖ.r_comp_left s (pol_ofMat (-1)).le)
  exact (this a).antisymm (by simpa using this (-a))

variable (a a') in
theorem r_le_add_rk : ϖ.r s a ≤ ϖ.r s a' + rk (a - a').range := by grw [← ϖ.r_le_rk s, ← r_add]; simp

theorem r_split {P : L.Map ι ι} {Q : L.Map κ κ} (p : pol ϖ.val P ≤ 0) (q : pol ϖ.val Q ≤ 0) (i : ∀ u, P (P u) = P u) (c : ∀ u, Q (a u) = a (P u)) :
    ϖ.r s a = ϖ.r s (a.comp P) + ϖ.r s (a.comp (1 - P)) :=
  pol_split p q i fun u => by simp [smul_def, apply_diag (indep_scalar ..), c]

theorem r_right : ϖ.r s (a.right μ) = Nat.card μ * ϖ.r s a := by
  have := Fintype.ofFinite μ; rw [r, ← right_smul, Lin.Map.right, pol_pi]; simp [r]

variable {s}

theorem hasValue_zero (h : ϖ.r s a ≤ 0) (p : 0 < s) : HasValue ϖ.val a 0 := by
  have := (ϖ.zero p).diag.comp (exists_value h).choose_spec
  rwa [← smul_def, smul_inv_smul₀ (by simp), map_zero, Lin.Map.zero_comp] at this

theorem rk_value_le {g} (h : HasValue ϖ.val a g) (p : 0 < s) : rk g.range ≤ ϖ.r s a :=
  le_pol (c := diag κ (Scalars.val (ϖ s))) (by simpa using (ϖ.zero p).diag (ι := κ)) (by rwa [← smul_def, smul_inv_smul₀ (by simp)])

theorem r_of_nonpos (h : pol ϖ.val a ≤ 0) (l : s ≤ 0) : ϖ.r s a = 0 := le_antisymm (by grw [l, r_at_zero, h]) (by simp)

theorem r_proj {e : L.Map ι ι} (h : pol ϖ.val e ≤ 0) (i : ∀ u, e (e u) = e u) (p : 0 < s) : ϖ.r s e = rk e.range :=
  let ⟨_, h⟩ := exists_value h; (ϖ.r_le_rk ..).antisymm (h.rk_eq i ▸ ϖ.rk_value_le h p)

theorem r_one (p : 0 < s) : ϖ.r s (1 : L.Map ι ι) = Nat.card ι := (ϖ.r_proj pol_one.le (by simp) p).trans (by simp)

end RankTwoForms.Prevaluation
