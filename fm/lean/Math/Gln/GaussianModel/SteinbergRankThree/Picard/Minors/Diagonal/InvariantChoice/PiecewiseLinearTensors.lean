import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Main

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Choice

open Half Vertex Function Filter Set MulAction

theorem finite_range₂ {α β : Type} {f g : α → β} (o : β → β → β) (a : (range f).Finite) (b : (range g).Finite) :
    (range fun i => o (f i) (g i)).Finite := (a.image2 o b).subset (range_subset_iff.2 fun i => mem_image2_of_mem ⟨i, rfl⟩ ⟨i, rfl⟩)

variable [Datum] {ι ι' : Type} {f g : Pt ι → ℝ} {F H : Pt ι → Pt ι → ℝ}

theorem isPiecewiseLinear_comp_smul (h : IsPiecewiseLinear f) (γ : Γ) (e : ι → ι') : IsPiecewiseLinear fun z => f (γ • (z ∘ e)) := by
  induction h with
  | one => exact .one
  | coord i u => exact .coord (e i) (γ⁻¹ • u)
  | smul c _ a => exact .smul c a
  | add _ _ a b => exact a.add b
  | sup _ _ a b => exact a.sup b

theorem finite_orbit (u w : Vertex) : (range fun γ : stabilizer Γ u => γ.1 • w).Finite := by
  obtain ⟨R, h⟩ := pow_unbounded_of_one_lt (spread u.pt w.pt * height u.pt) (y := (ℓ : NNReal)) (mod_cast one_lt_real)
  refine (finite_pt_mem R).subset (range_subset_iff.2 fun γ => mem_region_iff_height.2 ((height_le_spread u.pt _).trans ?_))
  have e : spread (γ.1 • u).pt (γ.1 • w).pt = spread u.pt w.pt := by
    rw [smul_vertex, smul_vertex, spread_congr_left (spread_pt_smul ..), spread_congr_right (spread_pt_smul ..), spread_smul]
  rw [mem_stabilizer_iff.1 γ.2] at e
  exact e ▸ h.le

theorem finite_translates (h : IsPiecewiseLinear f) (u : Vertex) : (range fun (γ : stabilizer Γ u) z => f (γ.1 • z)).Finite := by
  induction h with
  | one => exact finite_range_const
  | coord i w => exact ((finite_orbit u w).image fun w (z : Pt ι) => z i w).subset (range_subset_iff.2 fun γ => ⟨_, ⟨γ⁻¹, rfl⟩, rfl⟩)
  | smul c _ a => exact finite_range₂ (fun (f _ : Pt ι → ℝ) z => c * f z) a a
  | add _ _ a b => exact finite_range₂ (· + ·) a b
  | sup _ _ a b => exact finite_range₂ (· ⊔ ·) a b

inductive IsTensor : (Pt ι → Pt ι → ℝ) → Prop
  | mul {f g : Pt ι → ℝ} : IsPiecewiseLinear f → IsPiecewiseLinear g → IsTensor fun x y => f x * g y
  | smul {F : _} (c : ℝ) : IsTensor F → IsTensor (c • F)
  | add {F H : _} : IsTensor F → IsTensor H → IsTensor (F + H)

@[simps] def pull (γ : Γ) : Module.End ℝ (Pt ι → Pt ι → ℝ) where
  toFun F x y := F (γ • x) (γ • y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_pull (γ δ : Γ) : pull δ (pull γ F) = pull (γ * δ) F := by ext; simp [mul_smul]

@[simp] theorem pull_one : pull 1 F = F := by ext; simp

namespace IsTensor

theorem zero : IsTensor (ι := ι) 0 := by simpa using (mul (ι := ι) .one .one).smul 0

theorem sub (h : IsTensor F) (k : IsTensor H) : IsTensor (F - H) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem swap (h : IsTensor F) : IsTensor fun x y => F y x := by
  induction h with
  | mul a b => simpa only [mul_comm] using mul b a
  | smul c _ a => exact a.smul c
  | add _ _ a b => exact a.add b

theorem comp (h : IsTensor F) (γ : Γ) (e : ι → ι') : IsTensor fun x y => F (γ • (x ∘ e)) (γ • (y ∘ e)) := by
  induction h with
  | mul a b => exact mul (isPiecewiseLinear_comp_smul a γ e) (isPiecewiseLinear_comp_smul b γ e)
  | smul c _ a => exact a.smul c
  | add _ _ a b => exact a.add b

theorem finite (h : IsTensor F) (u : Vertex) : (range fun γ : stabilizer Γ u => pull γ.1 F).Finite := by
  induction h with
  | mul a b =>
    exact ((finite_translates a u).image2 (fun (f g : Pt ι → ℝ) x y => f x * g y) (finite_translates b u)).subset
      (range_subset_iff.2 fun γ => ⟨_, ⟨γ, rfl⟩, _, ⟨γ, rfl⟩, rfl⟩)
  | smul c _ a => exact finite_range₂ (fun F _ => c • F) a a
  | add _ _ a b => exact finite_range₂ (· + ·) a b

theorem exists_fixed (h : IsTensor F) {K : Subgroup Γ} {u : Vertex} (l : K ≤ stabilizer Γ u) {C} (c : Convex ℝ C)
    (m : ∀ γ ∈ K, pull γ F ∈ C) : ∃ H ∈ C, ∀ γ ∈ K, pull γ H = H := by
  obtain ⟨O, o⟩ := ((h.finite u).subset (t := (pull · F) '' K) (image_subset_iff.2 fun γ k => ⟨⟨γ, l k⟩, rfl⟩)).exists_finset
  have n := Finset.card_ne_zero_of_mem ((o _).2 ⟨1, K.one_mem, rfl⟩)
  have p (γ) (k : γ ∈ K) (H) (m : H ∈ O) : pull γ H ∈ O := by
    obtain ⟨δ, d, rfl⟩ := (o _).1 m
    exact (o _).2 ⟨_, K.mul_mem d k, by simp⟩
  refine ⟨∑ H ∈ O, (O.card : ℝ)⁻¹ • H, c.sum_mem (by simp) (by simp [n]) fun H k => ?_, fun γ k => ?_⟩
  · obtain ⟨δ, d, rfl⟩ := (o _).1 k
    exact m δ d
  · rw [map_sum]
    exact Finset.sum_nbij' (pull γ) (pull γ⁻¹) (p γ k) (p _ (inv_mem k)) (by simp) (by simp) (by simp)

end IsTensor

theorem exists_selection {X : Type} [MulAction Γ X] (p : X → Vertex) (e : ∀ (γ : Γ) s, p (γ • s) = γ • p s) {C : X → Set (Pt ι → Pt ι → ℝ)}
    (c : ∀ s, Convex ℝ (C s)) (i : ∀ (γ : Γ) s, ∀ F ∈ C (γ • s), pull γ F ∈ C s) (n : ∀ s, ∃ F, IsTensor F ∧ F ∈ C s) :
    ∃ F : X → _, (∀ s, IsTensor (F s) ∧ F s ∈ C s) ∧ ∀ (γ : Γ) s, pull γ (F (γ • s)) = F s := by
  have k (s) : ∃ F ∈ {F | IsTensor F} ∩ C s, ∀ γ ∈ stabilizer Γ s, pull γ F = F := by
    obtain ⟨F, t, m⟩ := n s
    exact t.exists_fixed (u := p s) (fun γ k => (e γ s).symm.trans (congrArg p k))
      (.inter (fun _ a _ b _ _ _ _ _ => (IsTensor.smul _ a).add (.smul _ b)) (c s)) fun γ k => ⟨t.comp γ id, i γ s F (by rwa [mem_stabilizer_iff.1 k])⟩
  choose F m k using k
  let r (s : X) := (Quotient.mk (orbitRel Γ X) s).out
  choose δ d using fun s : X => mem_orbit_iff.1 (Quotient.mk_out (s := orbitRel Γ X) s)
  replace d (s) : δ s • s = r s := d s
  refine ⟨fun s => pull (δ s) (F (r s)), fun s => ⟨IsTensor.comp (m _).1 _ id, i _ _ _ (d s ▸ (m _).2)⟩, fun γ s => ?_⟩
  have q : r (γ • s) = r s := congrArg Quotient.out (Quotient.sound (mem_orbit s γ))
  simpa [q] using congrArg (pull (δ s)) (k (r s) (δ (γ • s) * γ * (δ s)⁻¹) (by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.2 (d s).symm, d, q]))

variable {M : Mesh ι}

theorem linear_mul (h : M.Linear f) (c : ℝ) : M.Linear fun z => c * f z := fun z => by simp only [h z, mul_finsum, mul_left_comm]

theorem linear_add (h : M.Linear f) (k : M.Linear g) : M.Linear fun z => f z + g z := fun z => by
  beta_reduce; rw [h z, k z]; simp only [M.finsum_cell]; simp only [mul_add, Finset.sum_add_distrib]

variable (M) in
def factorwiseBilinear (e : ι' → ι) : Submodule ℝ (Pt ι' → Pt ι' → ℝ) where
  carrier := {F | ∀ y, M.Linear (fun x => F (x ∘ e) y) ∧ M.Linear fun x => F y (x ∘ e)}
  zero_mem' := by simp [Mesh.Linear]
  add_mem' a b y := ⟨linear_add (a y).1 (b y).1, linear_add (a y).2 (b y).2⟩
  smul_mem' c _ a y := ⟨linear_mul (a y).1 c, linear_mul (a y).2 c⟩

variable (ι) in
theorem exists_bilinear [Finite ι] [Finite ι'] {S : Set (Pt ι' → Pt ι' → ℝ)} (s : S.Finite) :
    ∃ M : Mesh ι, ∀ e, ∀ F ∈ S, IsTensor F → ∀ γ, pull γ F ∈ factorwiseBilinear M e := by
  classical
  choose M m using fun T : Finset (Pt ι → ℝ) => exists_mesh (T.filter IsPiecewiseLinear) (by simp)
  suffices ∀ᶠ T in atTop, ∀ e, ∀ F ∈ S, IsTensor F → ∀ γ, pull γ F ∈ factorwiseBilinear (M T) e from ⟨_, this.exists.choose_spec⟩
  refine eventually_all.2 fun e => s.eventually_all.2 fun F k => eventually_imp_distrib_left.2 fun h => ?_
  have l {f} (a : IsPiecewiseLinear f) : ∀ᶠ T in atTop, ∀ γ : Γ, (M T).Linear fun z => f (γ • (z ∘ e)) :=
    (eventually_ge_atTop {fun z => f (z ∘ e)}).mono fun T t γ =>
      (m T (fun z => f (z ∘ e)) (Finset.mem_filter.2 ⟨by simpa using t, by simpa using isPiecewiseLinear_comp_smul a 1 e⟩)).smul fun _ => γ
  clear k
  induction h with
  | @mul f g a b =>
    filter_upwards [l a, l b] with T a b γ y
    exact ⟨by simpa [mul_comm] using linear_mul (a γ) (g (γ • y)), linear_mul (b γ) _⟩
  | smul c _ a => exact a.mono fun _ a γ => Submodule.smul_mem _ c (a γ)
  | add _ _ a b => filter_upwards [a, b] with T a b γ using add_mem (a γ) (b γ)

end SteinbergRankThree.Picard.Minors.Choice
