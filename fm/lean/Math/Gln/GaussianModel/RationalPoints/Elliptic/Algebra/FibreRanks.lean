import Gln.GaussianModel.RationalPoints.Elliptic.Defs

noncomputable section
namespace GaussianFoundations.Points
open Module Submodule
variable {k : Type} [Field k] {ι κ α : Type} [Finite ι] [Finite κ] (A : Submodule k (ι → k)) (B : Submodule k (κ → k))

theorem perp_eq_comap {ι : Type} [Fintype ι] [DecidableEq ι] (A : Submodule k (ι → k)) :
    perp A = A.dualAnnihilator.comap (dotProductEquiv k ι).toLinearMap := by ext; simp [dotProduct_comm]

theorem finrank_add_perp : finrank k A + finrank k (perp A) = Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  rw [perp_eq_comap, comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq]; simp

theorem finrank_perp : finrank k (perp A) = Nat.card ι - finrank k A := by have := finrank_add_perp A; omega

@[simp] theorem perp_perp : perp (perp A) = A := by
  have := Fintype.ofFinite ι
  refine (eq_of_le_of_finrank_eq (fun v h => mem_perp.2 fun w m => dotProduct_comm v w ▸ mem_perp.1 m v h) ?_).symm
  have := finrank_add_perp A; have := finrank_add_perp (perp A); omega

theorem mem_iff_perp {ι : Type} [Fintype ι] {A : Submodule k (ι → k)} {v} : v ∈ A ↔ ∀ w ∈ perp A, w ⬝ᵥ v = 0 := by rw [← mem_perp, perp_perp]

theorem mem_perp_span {ι : Type} [Fintype ι] {s : Set (ι → k)} {w} : w ∈ perp (span k s) ↔ ∀ v ∈ s, v ⬝ᵥ w = 0 :=
  mem_perp.trans (span_le (p := LinearMap.ker ((dotProductBilin k k).flip w)))

@[simp] theorem finrank_submoduleDirectSum : finrank k (submoduleDirectSum A B) = finrank k A + finrank k B := by
  rw [← finrank_prod]
  exact LinearEquiv.finrank_eq ⟨⟨⟨fun x => (⟨_, x.2.1⟩, ⟨_, x.2.2⟩), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x => ⟨Sum.elim x.1 x.2, x.1.2, x.2.2⟩,
    fun x => by ext (i | i) <;> rfl, fun _ => rfl⟩

@[simp] theorem finrank_piSubmodule [Fintype α] (A : α → Submodule k (ι → k)) : finrank k (familySum₂ A) = ∑ a, finrank k (A a) := by
  rw [← finrank_pi_fintype]
  exact LinearEquiv.finrank_eq ⟨⟨⟨fun x a => ⟨_, mem_piSubmodule.1 x.2 a⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun x => ⟨fun i => (x i.1).1 i.2, mem_piSubmodule.2 fun a => (x a).2⟩, fun _ => rfl, fun _ => rfl⟩

theorem exists_frame : ∃ (f : Matrix ι (Fin (finrank k A)) k) (g : Matrix (Fin (finrank k A)) ι k),
    (∀ x : _ → k, act f x ∈ A) ∧ (∀ x : _ → k, act g (act f x) = x) ∧ ∀ v ∈ A, act f (act g v) = v := by
  let e := (finBasis k A).equivFun
  obtain ⟨g, h⟩ := LinearMap.exists_extend e.toLinearMap
  have h (v : A) : g v = e v := LinearMap.congr_fun h v
  exact ⟨matrixOf (A.subtype ∘ₗ e.symm.toLinearMap), matrixOf g, by simp, by simp [h], fun v m => by simp [h ⟨v, m⟩]⟩

omit [Finite κ] in
theorem act_mem_submodule {V : Type} [AddCommGroup V] [Module k V] {B : Submodule k (κ → V)} (f : Matrix α ι k) {x : ι → κ → V}
    (h : ∀ i, x i ∈ B) (a) : (fun b => act f (x · b) a) ∈ B := by
  have := Fintype.ofFinite ι
  convert B.sum_mem (t := .univ) fun i _ => B.smul_mem (f a i) (h i); simp [act_apply]

@[simp] theorem finrank_tensor : finrank k (tensor A B) = finrank k A * finrank k B := by
  obtain ⟨f, g, m, l, r⟩ := exists_frame A
  have e : tensor A B = (familySum₂ fun _ => B).map (actₗ k (kroneckerOneRight κ f)) := by
    refine le_antisymm (fun x h => ?_) (map_le_iff_le_comap.2 fun x h => ?_)
    · obtain ⟨h, h'⟩ := mem_tensor.1 h
      exact ⟨act (kroneckerOneRight κ g) x, by simpa using act_mem_submodule g h', by simp [r, h]⟩
    · simpa [m] using act_mem_submodule f (mem_piSubmodule.1 h)
  rw [e, ← (equivMapOfInjective _ (Function.LeftInverse.injective (g := act (kroneckerOneRight κ g)) fun x => by simp [l]) _).finrank_eq]; simp

omit [Finite ι] [Finite κ] in
theorem mul_mem_tensor {A : Submodule k (ι → k)} {B : Submodule k (κ → k)} {v w} (h : v ∈ A) (h' : w ∈ B) : (fun i => v i.1 * w i.2) ∈ tensor A B :=
  mem_tensor.2 ⟨fun b => by simpa [Pi.smul_def, mul_comm] using A.smul_mem (w b) h, fun a => B.smul_mem (v a) h'⟩

omit [Finite κ] in
theorem tensor_le {A : Submodule k (ι → k)} {B : Submodule k (κ → k)} {C} : tensor A B ≤ C ↔ ∀ v ∈ A, ∀ w ∈ B, (fun i => v i.1 * w i.2) ∈ C := by
  refine ⟨fun l v h w h' => l (mul_mem_tensor h h'), fun H x h => ?_⟩
  obtain ⟨f, g, m, -, r⟩ := exists_frame A
  obtain ⟨h, h'⟩ := mem_tensor.1 h
  convert C.sum_mem (t := .univ) fun a _ => H _ (m (Pi.single a 1)) _ (act_mem_submodule g h' a)
  ext ⟨i, b⟩
  simpa [act_apply f, Pi.single_apply] using (congrFun (r _ (h b)) i).symm

omit [Finite κ] in
theorem tensor_span_singleton (v : ι → k) (w : κ → k) : tensor (k ∙ v) (k ∙ w) = k ∙ fun i => v i.1 * w i.2 := by
  refine le_antisymm (tensor_le.2 ?_) ((span_singleton_le_iff_mem ..).2 (mul_mem_tensor (mem_span_singleton_self v) (mem_span_singleton_self w)))
  simp only [mem_span_singleton]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨a * b, by ext; simp; ring⟩

omit [Finite ι] in
theorem mem_span_prod [Fintype α] [DecidableEq α] {c : α → ι → k} (n : ∀ l, c l ≠ 0) {v : (α → ι) → k} :
    v ∈ (k ∙ fun w => ∏ l, c l (w l)) ↔ ∀ l w, (fun a => v (Function.update w l a)) ∈ k ∙ c l := by
  have easy {v} (h : v ∈ (k ∙ fun w : α → ι => ∏ l, c l (w l))) l w : (fun a => v (Function.update w l a)) ∈ k ∙ c l := by
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 h
    refine mem_span_singleton.2 ⟨t * ∏ m ∈ .univ \ {l}, c m (w m), funext fun a => ?_⟩
    simp [Function.apply_update c, Finset.prod_update_of_mem]; ring
  refine ⟨easy, fun h => ?_⟩
  choose z hz using fun l => Function.ne_iff.1 (n l)
  obtain ⟨u, m, e⟩ : ∃ u ∈ (k ∙ fun w : α → ι => ∏ l, c l (w l)), v z = u z :=
    ⟨_, smul_mem _ (v z / ∏ l, c l (z l)) (mem_span_singleton_self _), (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun l _ => hz l)).symm⟩
  suffices ∀ w (s : Finset α), v (s.piecewise w z) = u (s.piecewise w z) by convert m; ext w; simpa using this w .univ
  intro w s
  induction s using Finset.induction with
  | empty => simpa
  | insert l s n ih =>
    obtain ⟨t, e⟩ := mem_span_singleton.1 (sub_mem (h l (s.piecewise w z)) (easy m l (s.piecewise w z)))
    have t0 := congrFun e (s.piecewise w z l)
    simp only [Pi.sub_apply, Function.update_eq_self, ih, sub_self] at t0
    obtain rfl : t = 0 := (mul_eq_zero.1 t0).resolve_right (by simpa [n] using hz l)
    simpa [Finset.piecewise_insert, sub_eq_zero] using (congrFun e (w l)).symm

omit [Finite ι] in
theorem mem_mixed_iff_perp {κ : Type} [Fintype κ] {A : Submodule k (ι → k)} {B : Submodule k (κ → k)} {x} :
    x ∈ mixed (A : Set (ι → k)) (B : Set (κ → k)) ↔ ∀ w ∈ perp B, (fun a => w ⬝ᵥ fun b => x (a, b)) ∈ A := by
  have col {x : ι × κ → k} (h : ∀ b, (fun a => x (a, b)) ∈ A) (w : κ → k) : (fun a => w ⬝ᵥ fun b => x (a, b)) ∈ A := by
    simpa [act_apply, dotProduct] using act_mem_submodule (.of fun _ : Unit => w) h ()
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩ w m
    convert col hy w using 2 with a
    exact (dotProduct_add w (fun b => y (a, b)) fun b => z (a, b)).trans (by rw [mem_iff_perp.1 (hz a) w m, add_zero])
  · classical
    intro h
    obtain ⟨f, g, m, -, r⟩ := exists_frame (perp B)
    refine ⟨fun i => act (f * g) (Pi.single i.2 1) ⬝ᵥ fun b => x (i.1, b),
      fun b => h (act (f * g) (Pi.single b 1)) (by rw [act_mul]; apply m), _, fun a => ?_, add_sub_cancel ..⟩
    refine mem_iff_perp.2 fun w hw => ?_
    have := Matrix.dotProduct_mulVec (fun b => x (a, b)) (f * g) w
    rw [← act_eq_mulVec, act_mul, r w hw] at this
    generalize f * g = π at this
    simpa [dotProduct, mul_sub, sub_eq_zero, act_eq_mulVec, Matrix.vecMul, mul_comm] using this

end GaussianFoundations.Points
