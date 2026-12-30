import Gln.GaussianModel.RankTwo.Planes.PascalLattice.SublatticePolynomials

noncomputable section
namespace RankTwoForms.Planes.Pascal
open Finset Filter Topology NumberField Matrix
open GaussianFoundations.Motives (Qbar)
variable {S W : ℝ}

theorem card_triangle (s : 0 < S) (w : 0 < W) : S * W / 2 ≤ #(triangle S W) ∧ #(triangle S W) ≤ S * W / 2 + (S + W + 1) := by
  have a := Nat.floor_le s.le; have b := Nat.lt_floor_add_one S
  have P (i) (h : i ∈ range (⌊S⌋₊ + 1)) : 0 ≤ (1 - i / S) * W :=
    mul_nonneg (sub_nonneg.2 ((div_le_one s).2 ((Nat.le_floor_iff s.le).1 (mem_range_succ_iff.1 h)))) w.le
  have C : #(triangle S W) = ∑ i ∈ range (⌊S⌋₊ + 1), (⌊(1 - i / S) * W⌋₊ + 1) := by
    rw [triangle, card_filter, sum_product]
    refine sum_congr rfl fun i h => ?_
    rw [← card_filter, ← card_range (⌊_ * W⌋₊ + 1)]; congr 1; ext j
    simp only [mem_filter, mem_range_succ_iff, Nat.le_floor_iff (P i h), ← div_le_iff₀ w, le_sub_iff_add_le', and_iff_right_iff_imp]
    exact fun h => Nat.le_floor ((div_le_one w).1 (le_of_add_le_of_nonneg_right h (by positivity)))
  have E (n) : ∑ i ∈ range n, (1 - i / S) * W = (S ^ 2 + S + (n - S) * (S + 1 - n)) / (2 * S) * W := by
    induction n with
    | zero => rw [sum_range_zero]; push_cast; ring
    | succ n ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  rw [C]; push_cast; constructor
  · refine le_trans ?_ (sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le)
    rw [E, mul_div_right_comm]; gcongr ?_ * _; rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith
  · refine (sum_le_sum fun i h => add_le_add (Nat.floor_le (P i h)) (le_refl 1)).trans ?_
    have : (S ^ 2 + S + (⌊S⌋₊ + 1 - S) * (S + 1 - (⌊S⌋₊ + 1))) / (2 * S) ≤ S / 2 + 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (S - ⌊S⌋₊), ⌊S⌋₊.cast_nonneg (α := ℝ)]
    rw [sum_add_distrib, E, sum_const, card_range, nsmul_eq_mul]; push_cast; nlinarith

theorem tendsto_card_triangle {s w : ℝ} (p : 0 < s) (q : 0 < w) :
    Tendsto (fun N : ℕ => (#(triangle (s * N) (w * N)) / N ^ 2 : ℝ)) atTop (𝓝 (s * w / 2)) := by
  have T := (tendsto_const_div_atTop_nhds_zero_nat (s + w + 1)).const_add (s * w / 2)
  rw [add_zero] at T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with N h
    have h : (1 : ℝ) ≤ N := mod_cast h
    obtain ⟨a, b⟩ := card_triangle (S := s * N) (W := w * N) (by positivity) (by positivity)
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; refine b.trans ?_; field_simp; linarith

section Generators
variable {K : Type} [Field K] [NumberField K] [Algebra K Qbar] {ι X : Type} [DecidableEq ι] (M : Submodule (𝓞 K) (X → 𝓞 K)) (v : ι → X → K)

private def lattice (s : Finset ι) : Submodule (𝓞 K) (X → 𝓞 K) where
  carrier := {f | (fun t => algebraMap K Qbar (f t)) ∈ Submodule.span Qbar ((fun i t => algebraMap K Qbar (v i t)) '' s) ∧ f ∈ M}
  zero_mem' := by simp [← Pi.zero_def]
  add_mem' a b := ⟨by convert Submodule.add_mem _ a.1 b.1 using 2; simp, add_mem a.2 b.2⟩
  smul_mem' c f a := ⟨by convert Submodule.smul_mem _ (algebraMap K Qbar c) a.1 using 2; simp [-algebraMap_smul], M.smul_mem c a.2⟩

omit [Algebra K Qbar] [DecidableEq ι] in
private theorem exists_functional {s : Finset ι} {i} (h : v i ∉ Submodule.span K (v '' s)) :
    ∃ (T : Finset X) (a : X → 𝓞 K), (∀ j ∈ s, ∑ t ∈ T, a t * v j t = 0) ∧ ∑ t ∈ T, a t * v i t ≠ 0 := by
  contrapose! h
  let e := Finsupp.llift K K K X
  have := mem_span_of_iInf_ker_le_ker (L := fun j : s => e (v j)) (K := e (v i)) fun a k => by
    obtain ⟨d, H⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) a.support a
    choose! b H using H
    have E (j) : ∑ t ∈ a.support, b t * v j t = 0 ↔ e (v j) a = 0 := by
      rw [← smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero d) (m := e _ a)]
      refine Eq.congr_left ?_
      simp only [e, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum, smul_sum]
      exact sum_congr rfl fun t m => by rw [← smul_assoc, ← H t m]; rfl
    exact (E i).1 (h _ _ fun j m => (E j).2 ((Submodule.mem_iInf _).1 k ⟨j, m⟩))
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := e.toLinearMap) e.injective, Set.image_image, Set.image_eq_range]
  exact this

private theorem exists_pair (s : Finset ι) (i) : ∃ g h, lattice M v (insert i s) = .span _ {g, h} ⊔ lattice M v s := by
  have le : lattice M v s ≤ lattice M v (insert i s) := fun f h => ⟨Submodule.span_mono (Set.image_mono (subset_insert ..)) h.1, h.2⟩
  obtain ⟨L, H⟩ : ∃ L : (X → 𝓞 K) →ₗ[𝓞 K] 𝓞 K, ∀ f ∈ lattice M v (insert i s), L f = 0 → f ∈ lattice M v s := by
    simp only [lattice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, coe_insert, Set.image_insert_eq]
    by_cases h : v i ∈ Submodule.span K (v '' s)
    · refine ⟨0, fun f ⟨m, x⟩ _ => ⟨?_, x⟩⟩
      rwa [Submodule.span_insert_eq_span] at m
      rw [Submodule.mem_span_image_finset_iff_exists_fun'] at h ⊢
      obtain ⟨c, h⟩ := h
      exact ⟨fun j => algebraMap K Qbar (c j), by ext; simp [← h, -algebraMap_smul]⟩
    obtain ⟨T, a, z, n⟩ := exists_functional v h
    refine ⟨∑ t ∈ T, a t • .proj t, fun f ⟨m, x⟩ k => ⟨?_, x⟩⟩
    let L : (X → Qbar) →ₗ[Qbar] Qbar := ∑ t ∈ T, algebraMap K Qbar (a t) • .proj t
    have E (f : X → K) : L (fun t => algebraMap K Qbar (f t)) = 0 ↔ ∑ t ∈ T, a t * f t = 0 := by
      rw [← map_eq_zero (algebraMap K Qbar)]; simp [L, -algebraMap_smul]
    obtain ⟨c, g, m, e⟩ := Submodule.mem_span_insert.1 m
    have A : L g = 0 := (Submodule.span_le (p := L.ker)).2 (Set.image_subset_iff.2 fun j m => (E _).2 (z j m)) m
    have B := (E fun t => f t).2 (by simpa using congrArg (algebraMap _ K) k)
    rw [e, map_add, A, add_zero, map_smul, smul_eq_zero, E, or_iff_left n] at B
    simpa [e, B] using m
  obtain ⟨x, y, e⟩ : ∃ x y, (lattice M v (insert i s)).map L = Ideal.span {x, y} := by
    by_cases z : (lattice M v (insert i s)).map L = ⊥
    · exact ⟨0, 0, by simp [z]⟩
    obtain ⟨x, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
    exact ⟨x, IsDedekindDomain.exists_eq_span_pair m n⟩
  obtain ⟨g, G, rfl⟩ := e.ge (Ideal.subset_span (.inl rfl))
  obtain ⟨h, G', rfl⟩ := e.ge (Ideal.subset_span (.inr rfl))
  have sp : .span _ {g, h} ≤ lattice M v (insert i s) := Submodule.span_le.2 (Set.pair_subset G G')
  refine ⟨g, h, le_antisymm (fun f m => ?_) (sup_le sp le)⟩
  obtain ⟨u, U, k⟩ : L f ∈ (Submodule.span _ {g, h}).map L := by rw [Submodule.map_span, Set.image_pair]; exact e.le ⟨f, m, rfl⟩
  simpa using Submodule.add_mem_sup U (H (f - u) (sub_mem m (sp U)) (by simp [k]))

private theorem exists_range (s u : Finset ι) : ∃ g : Fin (2 * #u) → _, lattice M v (u ∪ s) = .span _ (.range g) ⊔ lattice M v s := by
  induction u using Finset.induction with
  | empty => rw [card_empty, mul_zero]; exact ⟨0, by simp [Set.range_eq_empty]⟩
  | insert i u n ih =>
    obtain ⟨⟨g, e⟩, a, b, h⟩ := And.intro ih (exists_pair M v (u ∪ s) i)
    rw [card_insert_of_notMem n, insert_union, h, e, show 2 * (#u + 1) = 2 * #u + 1 + 1 from rfl]
    exact ⟨Fin.cons a (Fin.cons b g), by simp only [Fin.range_cons, Submodule.span_insert, sup_assoc]⟩

end Generators

instance : Basics where
  tendsto_card := tendsto_card_triangle
  triangle_mono := triangle_subset
  polys_zero := polys_eq_span_binom
  expand s w h := exists_sum_binom s w _ h.1 fun _ _ => h.2 _
  approx := exists_approx
  exists_generators Λ o K _ α S W S' W' l k s w a b := by
    let v (m : ℕ × ℕ) (t : Λ) : K := ⟨monom α m t, monom_mem_field l k ..⟩
    have int (c : 𝓞 K) : ((c : K) : Qbar) ∈ subfieldIntegers₃ K := ⟨(c : K).2, c.2.map K.subtype.toIntAlgHom⟩
    let M : Submodule (𝓞 K) (Λ → 𝓞 K) := ⟨⟨⟨{f | ∃ g, IsIntOn Λ K α S' W' g ∧ ∀ t : Λ, g t = (f t : K)},
      fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, fun t => congr($(b t) + $(d t))⟩⟩, 0, IsInt.zero.on l, fun _ => rfl⟩,
      fun c _ ⟨_, a, b⟩ => ⟨_, a.smul (int c), fun t => congrArg (((c : K) : Qbar) * ·) (b t)⟩⟩
    have E (S W) f : f ∈ lattice M v (triangle S W) ↔ (fun t => ((f t : K) : Qbar)) ∈ (polys α S W).map (.funLeft _ _ Subtype.val) ∧ f ∈ M := by
      rw [polys_def, Submodule.map_span, Set.image_image]; rfl
    obtain ⟨g, e⟩ := exists_range M v (triangle S W) (triangle S' W' \ triangle S W)
    rw [sdiff_union_of_subset (triangle_subset s w a b)] at e
    rw [← card_sdiff_of_subset (triangle_subset s w a b)]
    choose G I eq using fun j => (e.ge (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))).2
    refine ⟨G, I, fun f h => ?_⟩
    obtain ⟨u, U⟩ : ∃ u : Λ → 𝓞 K, ∀ t : Λ, f t = (u t : K) :=
      ⟨fun t => ⟨⟨f t, h.field t⟩, (isIntegral_algHom_iff K.subtype.toIntAlgHom K.subtype_injective).1 (h.3 t t.2)⟩, fun _ => rfl⟩
    obtain ⟨x, X, y, Y, rfl⟩ := Submodule.mem_sup.1 (e.le ((E _ _ u).2 ⟨⟨f, h.poly, funext U⟩, f, h, U⟩))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 X
    obtain ⟨⟨z, p, Z⟩, n, o⟩ := And.intro ((E ..).1 Y).1 o.out
    have r := h.sub (sum_induction (s := univ) _ (IsIntOn Λ K α S' W') (fun _ _ => .add) (IsInt.zero.on l) fun j _ => (I j).smul (int (c j)))
    refine ⟨_, fun j => int (c j), r.of_poly ?_⟩
    rwa [eq_of_smul (pow_ne_zero n auxMu_ne_zero) r.poly (polys_mono s w a b p) fun t => ?_]
    have (t : Λ) : (f - ∑ j, ((c j : K) : Qbar) • G j) t = (y t : K) := by simp [U, eq]
    exact (this ⟨_, o t⟩).trans (congrFun Z _).symm

end RankTwoForms.Planes.Pascal
