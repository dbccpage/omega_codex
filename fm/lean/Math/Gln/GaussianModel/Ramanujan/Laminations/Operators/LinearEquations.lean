import Gln.GaussianModel.Ramanujan.Laminations.Operators.FreeAlgebraUltraproduct

namespace RamanujanBound.LeafTransversalData.Words

open Filter Variety Finset

variable {k : Type} [Field k] {X : Variety k} [X.Integral] {U : Type} [AddCommGroup U] [Module k U] {δ : X.G} {p : ℕ} [Fact p.Prime] [CharP k p]
  {W : Words U δ p} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {d : ι → X.G} {q : κ → X.G} {r : μ → X.G} {f : ι → κ → X.A}
  {g : κ → μ → X.A} {z : κ → W.B} {c : X.Form}

theorem exists_solution (hf : ∀ i j, f i j ∈ X.deg (q j - d i)) (ne : c.val ∉ X.torsion X.A) {F : κ → _} (h : ∀ j, W.IsFrac (z j) (q j) c (F j))
    (H : ∀ᶠ e in atTop, ∀ w, ∃ b : ι → X.A, ∀ j, ∑ i, f i j ^ p ^ e * b i = (F j e).coeff w) : ∃ y : ι → W.B, ∀ j, ∑ i, f i j • y i = z j := by
  classical
  choose n B using fun j => (h j).bdd
  choose! b hb using fun e (k : ∀ w, ∃ b : ι → X.A, ∀ j, ∑ i, f i j ^ p ^ e * b i = (F j e).coeff w) => k
  let S (e) := univ.biUnion fun j => (F j e).coeff.support
  have (i : ι) : ∃ y, W.IsFrac y (d i) c fun e => ∑ w ∈ S e, .single w (X.O.proj (p ^ e • d i + c.deg - w.length • δ) (b e w i)) := by
    refine W.exists_div ne ⟨univ.sup n, fun e => sum_mem fun w m => single_mem_polyDeg (X.O.proj_mem _ _) ?_ (sub_add_cancel ..)⟩
    obtain ⟨j, m, k⟩ := mem_biUnion.1 m
    exact le_sup_of_le m (not_lt.1 (mt (B j e w).2 (Finsupp.mem_support_iff.1 k)))
  choose y hy using this
  refine ⟨y, fun j => (IsFrac.sum ne _ fun i => (hy i).smul (hf i j) (sub_add_cancel ..)).unique (h j) (H.mono fun e k => ?_)⟩
  rw [← (F j e).sum_coeff_single, Finsupp.sum_of_support_subset (s := S e) _ (fun w m => mem_biUnion.2 ⟨j, mem_univ _, m⟩) _ (by simp)]
  simp only [Finset.sum_apply, smul_sum, MonoidAlgebra.smul_single]
  refine sum_comm.trans (sum_congr rfl fun w _ => (map_sum (MonoidAlgebra.singleAddHom w) _ _).symm.trans (congrArg (MonoidAlgebra.single w) ?_))
  rw [← X.O.proj_of_mem (B j e w).1, ← hb e k, map_sum]
  refine sum_congr rfl fun i _ => (X.O.proj_add_smul (X.pow_mem (hf i j) _) ..).symm.trans (congrArg (X.O.proj · _) (by module))

theorem exists_numerators (hg : ∀ j l, g j l ∈ X.deg (r l - q j)) (hz : ∀ j, z j ∈ W.deg (q j)) (E : ∀ l, ∑ j, g j l • z j = 0) :
    ∃ (c : X.Form) (F : κ → _), c.val ∉ X.torsion X.A ∧ (∀ j, W.IsFrac (z j) (q j) c (F j)) ∧
      ∀ᶠ e in atTop, ∀ w l, ∑ j, g j l ^ p ^ e * (F j e).coeff w = 0 := by
  obtain ⟨c, F, ne, h⟩ := exists_common hz
  choose t n H using fun l => ((IsFrac.sum ne _ fun j => (h j).smul (hg j l) (sub_add_cancel ..)).eq_iff (.zero ne)).1 (E l)
  have n : (∏ l, t l).val ∉ X.torsion X.A := prod_induction t (fun c => c.val ∉ X.torsion X.A) (fun _ _ => mul_ne) one_ne fun l _ => n l
  refine ⟨_, _, mul_ne n ne, fun j => (h j).expand n, (eventually_all.2 H).mono fun e k w l => ?_⟩
  obtain ⟨u, hu⟩ : (t l).val ∣ (∏ l, t l).val := by rw [Form.val_prod]; exact dvd_prod_of_mem _ (mem_univ l)
  have := congr(u * MonoidAlgebra.coeff $(k l) w)
  simp only [hu, Pi.smul_apply, Finset.sum_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum,
    smul_eq_mul, mul_sum] at this ⊢
  exact (sum_congr rfl fun j _ => by ring).trans (this.trans (by simp))

theorem solves (hf : ∀ i j, f i j ∈ X.deg (q j - d i)) (hg : ∀ j l, g j l ∈ X.deg (r l - q j))
    (H : ∀ a, ∃ t : X.Form, t.val ∉ X.torsion X.A ∧ ∀ᶠ e in atTop, ∀ m : κ → X.A, (∀ j, m j ∈ X.deg (p ^ e • q j + a)) →
      (∀ l, ∑ j, g j l ^ p ^ e * m j = 0) → ∃ n : ι → X.A, ∀ j, ∑ i, f i j ^ p ^ e * n i = t.val * m j)
    (hz : ∀ j, z j ∈ W.deg (q j)) (E : ∀ l, ∑ j, g j l • z j = 0) : ∃ y : ι → W.B, ∀ j, ∑ i, f i j • y i = z j := by
  obtain ⟨c, F, ne, h, k⟩ := exists_numerators hg hz E
  choose n B using fun j => (h j).bdd
  choose t ht H using fun i : ℕ => H (c.deg - i • δ)
  have ht : (∏ i ∈ Iic (univ.sup n), t i).val ∉ X.torsion X.A := prod_induction t (fun c => c.val ∉ X.torsion X.A) (fun _ _ => mul_ne) one_ne fun i _ => ht i
  refine exists_solution hf (mul_ne ht ne) (fun j => (h j).expand ht) ?_
  filter_upwards [k, (eventually_all_finset (Iic (univ.sup n))).2 fun i _ => H i] with e k H w
  obtain l | l := le_or_gt w.length (univ.sup n)
  · obtain ⟨b, hb⟩ := H _ (mem_Iic.2 l) (fun j => (F j e).coeff w) (fun j => add_sub_assoc (p ^ e • q j) _ _ ▸ (B j e w).1) (k w)
    obtain ⟨u, hu⟩ := dvd_prod_of_mem (fun i => (t i).val) (mem_Iic.2 l)
    refine ⟨fun i => b i * u, fun j => ?_⟩
    simp only [← mul_assoc, ← sum_mul, hb, Form.val_prod, hu]
    exact mul_right_comm ..
  · exact ⟨0, fun j => by simp [(B j e w).2 ((le_sup (mem_univ j)).trans_lt l)]⟩

theorem IsFrac.mem_smul [IsNoetherianRing X.A] {J : Ideal X.A} [X.Homog J] {z a F} (h : W.IsFrac z a c F)
    (H : ∀ᶠ e in atTop, ∀ w, (F e).coeff w ∈ J.map (X.frobenius p e).ring) : z ∈ (J • ⊤ : Submodule X.A W.B) := by
  obtain ⟨n, s, rfl⟩ := exists_forms (IsNoetherian.noetherian J)
  refine (exists_solution (κ := Unit) (d := fun i => a - (s i).deg) (f := fun i _ => (s i).val) (fun i _ => by simpa using (s i).mem) h.ne (fun _ => h)
    (H.mono fun e k w => ?_)).elim fun y e => e () ▸ sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial
  have := k w
  rw [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at this
  simpa [mul_comm] using this

end RamanujanBound.LeafTransversalData.Words
