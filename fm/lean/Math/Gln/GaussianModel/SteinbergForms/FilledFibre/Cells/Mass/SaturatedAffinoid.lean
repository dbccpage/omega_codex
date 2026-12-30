import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.PolynomialInequalities

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Set SteinbergForms.Leaf Mass MvPolynomial
open Filter hiding map
open SteinbergForms.Local hiding Pt sum_le add_le sub_le

variable [SteinbergRankThree.Datum] {S α : Type} {n : ℕ} {Y : Set S} {u : α → S → Cl}

theorem regular_integral (V : Set (Pt n)) : regular V (integral V) = analytic V := by
  refine le_antisymm (fun f h => ?_) fun f h => ?_
  · obtain ⟨s, h⟩ := Eventually.exists h
    obtain ⟨t, l, a⟩ := ((eventually_ge_atTop (s.1, 0)).and (s.2.eventually_all.2 fun g _ => Analytic.eventually g.1.2)).exists
    refine ⟨t, .of_near fun ε p => ?_⟩
    obtain ⟨g, i, b⟩ := h.2 ε p
    refine ⟨g, ?_, fun z o => (norm_sub_rev ..).trans_le (b z o)⟩
    clear b
    induction i using Algebra.adjoin_induction with
    | mem g m => obtain ⟨g, m, rfl⟩ := m; exact a g m
    | algebraMap r => exact .const (c := r) (l.1 r.2)
    | add _ _ _ _ a b => exact a.add b
    | mul _ _ _ _ a b => exact a.mul b
  obtain ⟨B, b⟩ := h.elim fun _ => Stage.Analytic.exists_le
  obtain ⟨c, l⟩ := NormedField.exists_lt_norm Cl B
  have p := B.2.trans_lt l
  let g : {f : analytic V // ∀ z ∈ V, ‖f.1 z‖ ≤ 1} := ⟨c⁻¹ • ⟨f, h⟩, fun z m => by simpa [inv_mul_le_one₀ p] using le_trans (show ‖f z‖ ≤ B from b z m) l.le⟩
  exact regular.congr (Subalgebra.smul_mem _ (regular.gen (u := integral V) (a := g) g.2) c) (by simp [integral, g, norm_pos_iff.1 p])

theorem Mass.saturated_dense (h : Saturated Y u) {A : Subalgebra Cl (S → Cl)} (m : ∀ a, u a ∈ A) (l : A ≤ closed Y (ring u)) :
    Saturated Y fun f : {f : A // ∀ y ∈ Y, ‖f.1 y‖ ≤ 1} => f.1.1 where
  le f := f.2
  near s ε p := by
    classical
    obtain ⟨c, c₀, c₁⟩ := NormedField.exists_norm_lt Cl p
    let G := {f : A // ∀ y ∈ Y, ‖f.1 y‖ ≤ 1}
    let x (a) : G := ⟨⟨_, m a⟩, h.le a⟩
    have (f : G) : ∃ (F : _) (r : G), ∀ y, eval (u · y) F - f.1.1 y = c * r.1.1 y := by
      obtain ⟨g, i, b⟩ := (l f.1.2).2 _ c₀
      obtain ⟨F, e⟩ := exists_of_mem_ring i
      exact ⟨F, ⟨c⁻¹ • (⟨_, eval_mem_alg m F⟩ - f.1), fun y o => by simpa [e, inv_mul_le_one₀ c₀] using b y o⟩, by simp [norm_pos_iff.1 c₀]⟩
    choose F r e using this
    obtain ⟨Q, a, H⟩ := near_evals h (s.image F) p
    refine ⟨Q.image (rename x) ∪ s.image fun f => rename x (F f) - X f - C c * X (r f), ?_⟩
    simp only [Finset.forall_mem_union, Finset.forall_mem_image, eval_rename, map_sub, map_mul, eval_C, eval_X, sub_eq_zero] at H ⊢
    refine ⟨⟨a, fun f _ y _ => e f y⟩, fun w b z => (H (w ∘ x) (fun _ => b _) z.1).imp fun y ⟨o, k⟩ => ⟨o, fun f i => near_trans (near_trans ?_ (k i)) ?_⟩⟩
    · grw [norm_sub_rev, e, norm_mul, (r f).2 y o, c₁, mul_one]
    · grw [z.2 i, norm_mul, b, c₁, mul_one]

theorem moving_integral [NeZero n] {V : Set (Pt n)} (h : Affinoid V) : Moving V (integral V) id := by
  obtain ⟨R, R₁, c, c₀, bdd⟩ := h.bounded
  refine ⟨?_, fun i j => ⟨⟨R, R₁, fun z m => (Roots.norm_up _).trans_le (entry_le (bdd z m).1 i j)⟩, fun a =>
    (limits_of_regular ((regular_integral V).ge (analytic_entry i j a))).2⟩, ⟨R, R₁, forall_mem_image.2 fun z m => (bdd z m).1⟩, c, c₀, forall_mem_image.2 fun z m => (bdd z m).2⟩
  obtain ⟨s, d, i, t, j, e⟩ := h.out
  replace e (z) : z ∈ V ↔ 1 ≤ ‖d z‖ ∧ ∀ g ∈ t, ‖g z‖ ≤ ‖d z‖ := Set.ext_iff.1 e z
  obtain ⟨a, sub, -⟩ := exists_box n R₁
  let u : Kummer.generators n a → _ := Subtype.val
  have up {f} (m : f ∈ s.polys n) : f ∈ ring u := Stage.comp_mem id m (fun c _ => algebraMap_mem _ c) fun i j t _ => mem_ring u ⟨_, entry_gen a i j t⟩
  obtain ⟨D, hD⟩ := exists_of_mem_ring (up i)
  have sat := Saturated.localise (u := u) saturated_box D one_ne_zero
  simp only [hD, norm_one, one_div] at sat
  set v := fun (a : Option (Kummer.generators n a)) y => a.elim (d y)⁻¹ (u · y)
  replace up {f} (m : f ∈ s.polys n) : f ∈ ring v := ring_comp (φ := id) (up m) fun j => mem_ring v (some j)
  have sat := saturated_cut sat (E := fun g : t => g.1 * d⁻¹) fun g => mul_mem (up (j g g.2)) (mem_ring v none)
  replace sat : Saturated V (Sum.elim (fun g : t => g.1 * d⁻¹) v) := by
    convert sat using 1; ext z
    have k (o : 1 ≤ ‖d z‖) : (∀ g : t, ‖(g.1 * d⁻¹) z‖ ≤ 1) ↔ ∀ g ∈ t, ‖g z‖ ≤ ‖d z‖ := by simp [mul_inv_le_iff₀ (one_pos.trans_le o)]
    exact ⟨fun m => have o := (e z).1 m; ⟨⟨sub z (bdd z m).1, o.1⟩, (k o.1).2 o.2⟩, fun m => (e z).2 ⟨m.1.2, (k m.1.2).1 m.2⟩⟩
  have inv : d⁻¹ ∈ analytic V := ⟨s, (Stage.Analytic.of_polys i).inv one_pos fun z m => ((e z).1 m).1⟩
  refine saturated_dense sat ?_ fun f ⟨s, m⟩ => analytic_mem (φ := id) (fun d i l => ?_) (fun f m => Stage.comp_mem id m (fun c _ => closed.const c) fun i j t _ =>
    closed.of_mem (B := 1) (Algebra.subset_adjoin ⟨.inr (some ⟨_, entry_gen a i j t⟩), rfl⟩) (by simp)) (mapsTo_id _) m
  · rintro (g | _ | g)
    · exact mul_mem (s := analytic V) ⟨s, .of_polys (j g g.2)⟩ inv
    · exact inv
    refine Algebra.adjoin_le (S := analytic V) ?_ (mem_polyAlg.2 g.2.1)
    rintro _ (⟨t, rfl⟩ | ⟨q, rfl⟩); swap; · exact ⟨s, h.bounded.analytic_log s q.1 q.2⟩
    have := (analytic V).prod_mem (t := .univ) fun j _ => (analytic V).prod_mem (t := .univ) fun i _ => analytic_entry i j (t j i)
    simp only [Finset.prod_fn] at this; exact this
  obtain ⟨F, e⟩ := exists_of_mem_ring i
  obtain ⟨g, b⟩ := sat.exists_inv (f := F) one_pos (fun z m => e z ▸ l z m) one_half_pos
  exact ⟨_, eval_mem_alg (fun j => closed.of_mem (mem_ring _ j) (sat.le j)) g, fun z m => e z ▸ b z m⟩

end SteinbergForms.Filling.Cells
