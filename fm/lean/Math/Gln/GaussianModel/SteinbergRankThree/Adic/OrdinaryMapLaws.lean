import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Topology Matrix
open Fintype (card)
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {ι κ μ : σ → Type} {K : Lin} [Tensor K] [AdicAction σ K] (R : Chart ι) (R' : Chart κ)
  {a b : ∀ i, Matrix (ι i) (ι i) Cl}

theorem ordMap_eq (h : Ordinary a) : ordMap K R a = AdicAction.matrices.act (R.kernel a) := by simp [ordMap, h]

theorem ordMap_of_not (h : ¬Ordinary a) : ordMap K R a = 0 := by simp [ordMap, h]

theorem ordMap_congr (e : ∀ᶠ i in σ.𝒰, a i = b i) : ordMap K R a = ordMap K R b := by
  by_cases h : Ordinary a
  · rw [ordMap_eq _ h, ordMap_eq _ (h.congr e), Matrices.act_congr _ R h (h.congr e) e]
  · rw [ordMap_of_not _ h, ordMap_of_not _ fun k => h (k.congr (e.mono fun _ => .symm))]

theorem ordMap_null (n : NullMatrix a) : ordMap K R a = 0 := by
  by_cases h : Ordinary a; exacts [(ordMap_eq R h).trans (AdicAction.act_null R h n), ordMap_of_not R h]

@[simp] theorem ordMap_zero : ordMap K R (fun _ => 0) = 0 := ordMap_null R .zero

theorem ordMap_add (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordMap K R fun i => a i + b i) = ordMap K R a + ordMap K R b := by
  rw [ordMap_eq _ h, ordMap_eq _ k, ordMap_eq _ (h.add k), Matrices.act_add _ R h k]

theorem ordMap_sub (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordMap K R fun i => a i - b i) = ordMap K R a - ordMap K R b := by
  simp [eq_sub_iff_add_eq, ← ordMap_add R (h.sub k) k]

@[simp] theorem ordMap_neg : (ordMap K R fun i => -a i) = -ordMap K R a := by
  by_cases h : Ordinary a
  · simpa using ordMap_sub (K := K) R .zero h
  · rw [ordMap_of_not R h, ordMap_of_not R fun k => h (by simpa using k.neg), neg_zero]

theorem ordMap_sum {α : Type*} {s : Finset α} {a : α → ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ j ∈ s, Ordinary (a j) := by intros; fun_prop) :
    (ordMap K R fun i => ∑ j ∈ s, a j i) = ∑ j ∈ s, ordMap K R (a j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s n k => rw [Finset.forall_mem_cons] at h; simp only [Finset.sum_cons]; rw [ordMap_add R h.1 (.sum h.2), k h.2]

theorem ordMap_congr_null (n : NullMatrix fun i => a i - b i) (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    ordMap K R a = ordMap K R b := by rw [← sub_eq_zero, ← ordMap_sub R, ordMap_null R n]

theorem ordMap_mul [∀ i, Fintype (ι i)] (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordMap K R fun i => a i * b i) = ordMap K R a * ordMap K R b := by
  rw [ordMap_eq _ h, ordMap_eq _ k, ordMap_eq _ (h.mul k), Matrices.act_mul _ R h k]

@[simp] theorem ordMap_one_mul [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a) : ordMap K R (fun _ => 1) * ordMap K R a = ordMap K R a := by
  by_cases h : Ordinary a; exacts [by simp [← ordMap_mul R .one h], by simp [ordMap_of_not R h]]

@[simp] theorem ordMap_mul_one [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a) : ordMap K R a * ordMap K R (fun _ => 1) = ordMap K R a := by
  by_cases h : Ordinary a; exacts [by simp [← ordMap_mul R h .one], by simp [ordMap_of_not R h]]

@[simp] theorem ordMap_unit : ordMap K (.unit σ) (fun _ => 1) = 1 := (ordMap_eq _ .one).trans (Matrices.act_unit _)

theorem adic_op (𝕜 : Coef) (a) : (adic K 𝕜).op R a = ordMap K R fun i => (a i).map (algebraMap 𝕜.field Cl) := by
  by_cases h : Adic.Bounded a
  · rw [ordMap_eq _ (.of_bounded h), R.kernel_map a (fun _ => algebraMap 𝕜.field Cl) fun _ => map_zero _]; simp only [Adic.op, h]; rfl
  · exact .trans (by simp [Adic.op, h]) (ordMap_of_not _ fun k => by exact h k.1).symm

theorem adic_top [∀ i, DecidableEq (ι i)] (𝕜 : Coef) : (adic K 𝕜).top R = (ordMap K R fun _ => 1).range := by
  rw [Adic.top, adic_op]; congr; ext1 i; convert Matrix.map_one _ (map_zero (algebraMap 𝕜.field Cl)) (map_one _)

theorem on_ordMap (a) : On R.sites (ordMap K R a).graph := by
  by_cases h : Ordinary a; exacts [ordMap_eq (K := K) R h ▸ Matrices.on_act _ R h, ordMap_of_not (K := K) R h ▸ Class.HasMap.zero]

@[simp] theorem perm_ordMap (g a) : (perm g).onMap (ordMap K R a) = ordMap K (R.move g) a := by
  by_cases h : Ordinary a
  · rw [ordMap_eq _ h, ordMap_eq _ h]; exact Lin.Map.graph_injective (by simpa using (AdicAction.matrices (K := K)).perm_act R g h)
  · simp [ordMap_of_not _ h]

omit [Datum] [AdicAction σ K] in
theorem commute_of_indep {f g : K.Map Unit Unit} (i : Indep f.graph g.graph) : Commute f g := Lin.Map.ext fun x => by
  obtain ⟨z, m, e⟩ := (map_tens i .fst).le (x := fun p => Sum.elim x (g x) p.2) (by simp [Lin.Map.mem_graph])
  simp only [SetLike.mem_coe, Lin.Sub.mem_group, Lin.Sub.mem_tens, Lin.Map.mem_graph] at m
  replace e u v : z (.inl u, v) = Sum.elim x (g x) v := by simpa using congrFun e (u, v)
  simp only [e] at m
  exact (m.1 (.inr ())).trans ((congrArg _ (m.1 (.inl ()))).trans (m.2 (.inr ()))).symm

theorem commute_ordMap (d : Disjoint R.sites R'.sites) (a b) : Commute (ordMap K R a) (ordMap K R' b) :=
  commute_of_indep (On.indep (on_ordMap R a) (on_ordMap R' b) (by simpa))

theorem ordMap_kronecker (d) {b : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordMap K (R.tens R' d) fun i => a i ⊗ₖ b i) = ordMap K R a * ordMap K R' b := by
  rw [ordMap_eq _ h, ordMap_eq _ k, ordMap_eq _ (h.kronecker k), Matrices.act_tens _ R R' d h k]

variable {R R'} in
theorem ordMap_of_links (e : ∀ i, κ i ≃ ι i) (l : ∀ i u v x y, R'.Links u v x y ↔ R.Links (e i u) (e i v) x y) (a : ∀ i, Matrix (ι i) (ι i) Cl) :
    (ordMap K R' fun i => (a i).submatrix (e i) (e i)) = ordMap K R a := by
  by_cases h : Ordinary a
  · rw [ordMap_eq _ h, ordMap_eq _ (h.submatrix ..), Chart.kernel_eq (a := a) (b := fun i => (a i).submatrix (e i) (e i)) (fun i => e i) l (fun _ _ _ => rfl) (by simp)]
  · rw [ordMap_of_not _ h, ordMap_of_not _ fun k => h (by simpa using k.submatrix (fun i => (e i).symm) fun i => (e i).symm)]

theorem ordMap_reindex (e : ∀ i, κ i ≃ ι i) (a : ∀ i, Matrix (ι i) (ι i) Cl) :
    (ordMap K (R.comap fun i => (e i).toEmbedding) fun i => (a i).submatrix (e i) (e i)) = ordMap K R a := ordMap_of_links e (fun _ _ _ _ _ => .rfl) a

theorem ordMap_tens_comm (d) (a : ∀ i, Matrix (ι i × κ i) (ι i × κ i) Cl) :
    (ordMap K (R'.tens R (.symm d)) fun i => (a i).submatrix .swap .swap) = ordMap K (R.tens R' d) a :=
  ordMap_of_links (fun _ => .prodComm _ _) (fun _ _ _ _ _ => by rw [Chart.links_tens, Chart.links_tens, Set.union_comm]; exact and_congr_right' and_comm) a

theorem ordMap_tens_assoc (R'' : Chart μ) (d₁ d₂ d₃ d₄) (a : ∀ i, Matrix (ι i × κ i × μ i) (ι i × κ i × μ i) Cl) :
    (ordMap K ((R.tens R' d₁).tens R'' d₂) fun i => (a i).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)) = ordMap K (R.tens (R'.tens R'' d₃) d₄) a := by
  refine ordMap_of_links (fun _ => .prodAssoc ..) (fun i u v x y => ?_) a
  have e u c : ((R.tens R' d₁).tens R'' d₂).emb i u c = (R.tens (R'.tens R'' d₃) d₄).emb i (Equiv.prodAssoc _ _ _ u) (Equiv.prodAssoc _ _ _ c) := by
    ext1 s; by_cases s ∈ R.sites <;> simp [Chart.tens, Finset.piecewise, *] <;> rfl
  simp only [Chart.Links, Chart.tens_sites, Finset.union_assoc, e]
  exact and_congr_right' ((Equiv.prodAssoc (R.Copy i) (R'.Copy i) (R''.Copy i)).exists_congr fun _ => .rfl)

variable {R R'} in
theorem ordMap_inside [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] {e} (l : R'.Inside R e) {a : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) :
    ordMap K R' a = ordMap K R fun i => (Adic.incl Cl (e i) * a i * (Adic.incl Cl (e i))ᵀ :) := by
  rw [ordMap_eq _ h, ordMap_eq _ (by fun_prop)]
  refine congrArg _ (Chart.kernel_eq (fun i => e i) l (fun i u v => by simp [Adic.incl_conj, (e i).injective.extend_apply]) fun i u v => ?_)
  contrapose; rw [not_and_or, Adic.incl_conj]
  rintro (n | n)
  · simp only [Function.extend_apply' _ _ _ n]; exact congrFun (Function.extend_zero _) v
  · exact Function.extend_apply' _ _ _ n

theorem ordMap_comap [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] (e : ∀ i, κ i ↪ ι i) {a : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) :
    ordMap K (R.comap e) a = ordMap K R fun i => (Adic.incl Cl (e i) * a i * (Adic.incl Cl (e i))ᵀ :) := ordMap_inside (R.comap_inside e)

theorem ordMap_fst [∀ i, DecidableEq (κ i)] (R : Chart fun i => ι i × κ i) (h : Ordinary a := by fun_prop) :
    ordMap K R.fst a = ordMap K R fun i => a i ⊗ₖ 1 := by
  rw [ordMap_eq _ h, ordMap_eq _ (by fun_prop)]; congr 1; ext i x y
  by_cases k : ∃ u v w, R.Links (i := i) (u, w) (v, w) x y
  · obtain ⟨u, v, w, k⟩ := k
    have : R.fst.Links u v x y := let ⟨e, c, k⟩ := k; ⟨e, (w, c), k⟩
    simp [k.kernel, this.kernel]
  rw [Chart.kernel_eq_zero fun u v ⟨e, c, l⟩ => (k ⟨u, v, c.1, e, c.2, l⟩).elim, Chart.kernel_eq_zero]
  rintro ⟨u, w⟩ ⟨v, w'⟩ l
  simp [show w ≠ w' by rintro rfl; exact k ⟨u, v, w, l⟩]

variable [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)] {R R'}

variable (K) in
theorem exists_chart_one [∀ i, Fintype (ι i)] [Complete K] (h : σ.Poly fun i => card (ι i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) {S : Set Site} (c : S.Countable) :
    ∃ R : Chart ι, Disjoint S R.sites ∧ ordMap K R (fun _ => 1) = 1 := by
  obtain ⟨R, d, e⟩ := (adic K ⊥).exists_chart h n c
  refine ⟨R, d, Lin.Map.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (Lin.Map.surjective_iff _).2 (adic_top (K := K) R ⊥ ▸ e) x
  exact congr($(ordMap_one_mul (K := K) R fun _ => 1) x)

theorem nonempty_of_chart_one (o : ordMap K R (fun _ => 1) = 1) : ∀ᶠ i in σ.𝒰, Nonempty (ι i) := by
  by_contra n
  rw [ordMap_congr (b := fun _ => 0) R ((σ.𝒰.eventually_not.2 n).mono fun i n => Matrix.ext fun u => (n ⟨u⟩).elim)] at o
  simpa using congr(rk ($o).range)

theorem chart_one_move (o : ordMap K R (fun _ => 1) = 1) (g) : ordMap K (R.move g) (fun _ => 1) = 1 := by rw [← perm_ordMap, o, Hom.onMap_one]

theorem chart_one_tens (o : ordMap K R (fun _ => 1) = 1) (o' : ordMap K R' (fun _ => 1) = 1) (d) : ordMap K (R.tens R' d) (fun _ => 1) = 1 := by
  simpa [o, o'] using ordMap_kronecker (K := K) R R' d .one .one

theorem chart_one_reindex (o : ordMap K R (fun _ => 1) = 1) (e : ∀ i, κ i ≃ ι i) : ordMap K (R.comap fun i => (e i).toEmbedding) (fun _ => 1) = 1 := by
  simpa [o] using ordMap_reindex (K := K) R e fun _ => 1

omit [∀ i, DecidableEq (ι i)] in
theorem ordMap_kronecker_one (o : ordMap K R' (fun _ => 1) = 1) (d) (h : Ordinary a := by fun_prop) :
    (ordMap K (R.tens R' d) fun i => a i ⊗ₖ 1) = ordMap K R a := by rw [ordMap_kronecker R R' d, o, mul_one]

omit [∀ i, DecidableEq (ι i)] in
theorem ordMap_one_kronecker (o : ordMap K R' (fun _ => 1) = 1) (d) (h : Ordinary a := by fun_prop) :
    (ordMap K (R'.tens R d) fun i => 1 ⊗ₖ a i) = ordMap K R a := by rw [ordMap_kronecker R' R d, o, one_mul]

end SteinbergRankThree
