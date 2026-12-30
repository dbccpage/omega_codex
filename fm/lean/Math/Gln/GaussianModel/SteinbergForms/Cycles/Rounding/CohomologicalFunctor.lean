import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.TensorProduct

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Move Filter Topology
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G H X A B C : Cx 𝔅}

variable (𝔅) in
structure Theory where
  ρ {F G : Cx 𝔅} : (F ⟶ G) → ℝ
  zero {F G : Cx 𝔅} : ρ (0 : F ⟶ G) = 0
  congr {F G : Cx 𝔅} {f g : F ⟶ G} : Null (f - g) → ρ f = ρ g
  le_right {F G H : Cx 𝔅} (f : F ⟶ G) (g : G ⟶ H) : ρ (f ≫ g) ≤ ρ g
  kernel {X F G H : Cx 𝔅} {u : X ⟶ F} {f : F ⟶ G} {g : G ⟶ H} : Exact u (f ≫ g) → ρ (u ≫ f) + ρ (f ≫ g) = ρ f
  move {F G : Cx 𝔅} (g : Move) (f : F ⟶ G) : ρ (moveMap g f) = ρ f

namespace Theory
attribute [simp] zero move
variable (K : Theory 𝔅)

@[ext] theorem ext {K K' : Theory 𝔅} (h : ∀ (F G : Cx 𝔅) (f : F ⟶ G), K.ρ f = K'.ρ f) : K = K' := by
  cases K; cases K'; congr; funext F G f; exact h F G f

abbrev h (F : Cx 𝔅) : ℝ := K.ρ (𝟙 F)

@[simp] theorem nonneg (f : F ⟶ G) : 0 ≤ K.ρ f := by simpa using K.le_right (0 : F ⟶ F) f
theorem of_null {f : F ⟶ G} (h : Null f) : K.ρ f = 0 := (K.congr (by simpa)).trans K.zero
theorem le_left (f : F ⟶ G) (g : G ⟶ H) : K.ρ (f ≫ g) ≤ K.ρ f := by simp [← K.kernel (exact_ker (f ≫ g))]
theorem le_source (f : F ⟶ G) : K.ρ f ≤ K.h F := by simpa using K.le_left (𝟙 F) f
theorem le_target (f : F ⟶ G) : K.ρ f ≤ K.h G := by simpa using K.le_right f (𝟙 G)

theorem le_of_comp {f : F ⟶ G} {g : A ⟶ B} (a : F ⟶ A) (b : B ⟶ G) (e : a ≫ g ≫ b = f) : K.ρ f ≤ K.ρ g :=
  e ▸ (K.le_right ..).trans (K.le_left ..)

@[simp] theorem iso_comp (e : F ⟶ G) [IsIso e] (f : G ⟶ H) : K.ρ (e ≫ f) = K.ρ f := (K.le_right ..).antisymm (K.le_of_comp (inv e) (𝟙 _) (by simp))
@[simp] theorem comp_iso (f : F ⟶ G) (e : G ⟶ H) [IsIso e] : K.ρ (f ≫ e) = K.ρ f := (K.le_left ..).antisymm (K.le_of_comp (𝟙 _) (inv e) (by simp))

theorem like (p : Like F G) (q : Like A B) {f : F ⟶ A} {g : G ⟶ B} (h : ∀ i j, p.s j • mat g (q.e i) (p.e j) = q.s i • mat f i j) : K.ρ g = K.ρ f := by
  simpa using congrArg K.ρ (p.comm q f g h)

theorem le_of_null {i : A ⟶ B} {p : B ⟶ C} (e : Exact i p) {v : X ⟶ B} (n : Null (v ≫ p)) (w : B ⟶ F) : K.ρ (v ≫ w) ≤ K.ρ (i ≫ w) :=
  have ⟨u, h⟩ := e.lift v n
  (K.congr (by simpa using null_comp h w)).trans_le (K.le_right u _)

theorem exact {i : A ⟶ B} {p : B ⟶ C} (e : Exact i p) : K.ρ i + K.ρ p = K.h B := by simpa using K.kernel (f := 𝟙 B) (u := i) (g := p) (by simpa)

theorem frobenius (a : X ⟶ F) (b : F ⟶ G) (c : G ⟶ H) : K.ρ (a ≫ b) + K.ρ (b ≫ c) ≤ K.ρ b + K.ρ (a ≫ b ≫ c) := by
  have h := K.le_of_null (exact_ker (b ≫ c)) (v := ker ((a ≫ b) ≫ c) ≫ a) (by simpa using (exact_ker ((a ≫ b) ≫ c)).null) b
  have k := K.kernel (exact_ker ((a ≫ b) ≫ c))
  have e := congrArg K.ρ (Category.assoc a b c)
  rw [Category.assoc _ a] at h
  linarith [K.kernel (exact_ker (b ≫ c))]

theorem ghost {i : A ⟶ B} {p : B ⟶ C} (e : Exact i p) (v : X ⟶ B) (w : B ⟶ F) : K.ρ (v ≫ w) ≤ K.ρ (v ≫ p) + K.ρ (i ≫ w) := by
  have h := K.le_of_null e (v := ker (v ≫ p) ≫ v) (by simpa using (exact_ker (v ≫ p)).null) w
  rw [Category.assoc] at h
  linarith [K.kernel (exact_ker (v ≫ p)), K.frobenius (ker (v ≫ p)) v w]

theorem cokernel {f : X ⟶ F} {g : F ⟶ G} {c : G ⟶ H} (e : Exact (f ≫ g) c) : K.ρ (f ≫ g) + K.ρ (g ≫ c) = K.ρ g := by
  have h := K.le_of_null e (v := ker (g ≫ c) ≫ g) (by simpa using (exact_ker (g ≫ c)).null) (𝟙 _)
  have n := K.of_null e.null
  simp only [Category.comp_id, Category.assoc] at h n
  linarith [K.kernel (exact_ker (g ≫ c)), K.frobenius f g c]

theorem add_le (f g : F ⟶ G) : K.ρ (f + g) ≤ K.ρ f + K.ρ g := by
  rw [add_comm (K.ρ f)]; convert K.ghost (exact_glue (split G F)) (lift (𝟙 F) g) (desc f (𝟙 G)) <;> ext1 <;> simp

theorem sum_le {a : Type} (s : Finset a) (f : a → (F ⟶ G)) : K.ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, K.ρ (f i) :=
  Finset.le_sum_of_subadditive _ K.zero.le K.add_le s f

theorem snake {M Y : Cx 𝔅} {b : B ⟶ M} {c : M ⟶ C} (e : Exact b c) (a : A ⟶ X) (z : X ⟶ M) (κ : M ⟶ Y) :
    K.ρ (a ≫ z ≫ c) + K.ρ (z ≫ κ) ≤ K.ρ (z ≫ c) + K.ρ (b ≫ κ) + K.ρ (a ≫ z ≫ κ) := by
  have h := K.frobenius a (z ≫ lift c κ) (desc 0 (𝟙 Y))
  have k : K.ρ (a ≫ z ≫ c) ≤ K.ρ (a ≫ z ≫ lift c κ) := K.le_of_comp (𝟙 _) (desc (𝟙 _) 0) (by simp)
  have l : K.ρ (b ≫ lift c κ) ≤ K.ρ (b ≫ κ) := by
    rw [show b ≫ lift c κ = (b ≫ c) ≫ lift (𝟙 _) 0 + (b ≫ κ) ≫ lift 0 (𝟙 _) by ext1; blocks []]
    grw [add_le, le_left, K.of_null e.null, le_left, zero_add]
  simp only [Category.assoc, lift_desc, Limits.comp_zero, Category.comp_id, zero_add] at h
  linarith [K.ghost e z (lift c κ)]

theorem desc_le (f : A ⟶ F) (g : B ⟶ F) : K.ρ (desc f g) ≤ K.ρ f + K.ρ g := by
  rw [show desc f g = desc (𝟙 _) 0 ≫ f + desc 0 (𝟙 _) ≫ g by ext1; blocks []]; grw [add_le, le_right, le_right]

theorem comm (f : F ⟶ G) (x : A ⟶ B) : K.ρ (f ⊡ x) = K.ρ (x ⊡ f) :=
  (K.like (swap A F) (swap B G) (f := moveMap τ (x ⊡ f)) fun i j => by
    by_cases p : mat f i.2 j.2 = 0; simp [p]
    by_cases q : mat x i.1 j.1 = 0; simp [q]
    simp [(mat_maps f _ _).2 p, (mat_maps x _ _).2 q, (𝔅.commute _ _).eq]).trans (K.move ..)

theorem assoc (f : F ⟶ G) (x : A ⟶ B) (y : C ⟶ H) : K.ρ (f ⊡ (x ⊡ y)) = K.ρ (f ⊡ x ⊡ y) := by simpa using congrArg K.ρ (assoc_comm f x y)

@[simp] theorem unit (f : F ⟶ G) : K.ρ (f ⊡ 𝟙 𝔅.unit) = K.ρ f :=
  (K.like F.unitLike G.unitLike (g := moveMap left f) fun i j => by simp).symm.trans (K.move ..)

@[simp] theorem move_tensor (g : Move) (f : F ⟶ G) (x : A ⟶ B) : K.ρ (moveMap g f ⊡ x) = K.ρ (f ⊡ x) := by
  obtain ⟨k, l, r, -⟩ := exists_join (left * g) right (by simp)
  let p (F A : Cx 𝔅) : Like ((F ⊠ A).move k) (F.move g ⊠ A) :=
    { e := .refl _, line _ := by simp [smul_smul, l, r], deg _ := rfl, d i j := by entries [smul_smul, l, r] }
  exact (K.like (p F A) (p G B) (f := moveMap k (f ⊡ x)) fun i j => by simp [p, smul_smul, l, r]).trans (K.move ..)

def tensor (Z : Cx 𝔅) : Theory 𝔅 where
  ρ f := K.ρ (f ⊡ 𝟙 Z)
  zero := by simp
  congr h := K.congr (sub_tensor _ _ (𝟙 Z) ▸ null_tensor h Z)
  le_right f g := by simpa using K.le_right (f ⊡ 𝟙 Z) (g ⊡ 𝟙 Z)
  kernel {_ _ _ _ u f g} e := by simpa using K.kernel (u := u ⊡ 𝟙 Z) (f := f ⊡ 𝟙 Z) (g := g ⊡ 𝟙 Z) (by simpa using e.tensor Z)
  move := by simp

theorem tensor_ρ (Z : Cx 𝔅) (f : F ⟶ G) : (K.tensor Z).ρ f = K.ρ (f ⊡ 𝟙 Z) := rfl

theorem right_comm (f : F ⟶ G) (x : A ⟶ B) (y : C ⟶ H) : K.ρ (f ⊡ x ⊡ y) = K.ρ (f ⊡ y ⊡ x) := by
  have e := (swap A C).comm (swap B H) (moveMap τ (x ⊡ y)) (y ⊡ x) fun i j => by
    by_cases p : mat y i.2 j.2 = 0; simp [p]
    by_cases q : mat x i.1 j.1 = 0; simp [q]
    simp [(mat_maps y _ _).2 p, (mat_maps x _ _).2 q, (𝔅.commute _ _).eq]
  have i {X Y : Cx 𝔅} (p : Like X Y) (Z : Cx 𝔅) : IsIso (p.map ⊡ 𝟙 Z) := ⟨inv p.map ⊡ 𝟙 Z, by simp⟩
  rw [← assoc, ← assoc, K.comm f, K.comm f, ← K.move_tensor τ, ← K.comp_iso _ ((swap B H).map ⊡ 𝟙 G), ← K.iso_comp ((swap A C).map ⊡ 𝟙 F)]
  simp [e]

theorem tensor_comm (A B : Cx 𝔅) : (K.tensor A).tensor B = (K.tensor B).tensor A := ext fun _ _ _ => K.right_comm ..
theorem tensor_tensor (A B : Cx 𝔅) : K.tensor (A ⊠ B) = (K.tensor B).tensor A := by ext; simp [tensor_ρ, ← assoc]
@[simp] theorem tensor_unit : K.tensor 𝔅.unit = K := ext fun _ _ => K.unit

instance : SMul ℝ≥0 (Theory 𝔅) where
  smul c K :=
  { ρ f := c * K.ρ f
    zero := by simp
    congr h := by rw [K.congr h]
    le_right f g := by grw [K.le_right f g]
    kernel e := by rw [← mul_add, K.kernel e]
    move := by simp }

@[simp] theorem smul_ρ (c : ℝ≥0) (f : F ⟶ G) : (c • K).ρ f = c * K.ρ f := rfl

instance : MulAction ℝ≥0 (Theory 𝔅) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]

@[simp] theorem smul_tensor (c : ℝ≥0) (Z : Cx 𝔅) : (c • K).tensor Z = c • K.tensor Z := rfl

theorem exists_limit {I : Type} (l : Ultrafilter I) (K : I → Theory 𝔅) (b : ∀ F, ∃ C, ∀ᶠ i in l, (K i).h F ≤ C) :
    ∃ L : Theory 𝔅, ∀ {F G : Cx 𝔅} (f : F ⟶ G), Tendsto (fun i => (K i).ρ f) l (𝓝 (L.ρ f)) := by
  have {F G : Cx 𝔅} (f : F ⟶ G) : ∃ r, Tendsto (fun i => (K i).ρ f) l (𝓝 r) :=
    have ⟨C, h⟩ := b F
    ((isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (l.map fun i => (K i).ρ f)
      (h.mono fun i h => ⟨nonneg .., (le_source ..).trans h⟩)).imp fun _ h => h.2
  choose r t using @this
  exact ⟨⟨r, tendsto_nhds_unique (t _) (by simp), fun h => tendsto_nhds_unique ((t _).congr fun i => (K i).congr h) (t _),
    fun f g => le_of_tendsto_of_tendsto' (t _) (t _) fun i => le_right .., fun e => tendsto_nhds_unique (((t _).add (t _)).congr fun i => (K i).kernel e) (t _),
    fun g f => tendsto_nhds_unique (t _) (by simpa using t f)⟩, t⟩

end Theory
end SteinbergForms.Round
