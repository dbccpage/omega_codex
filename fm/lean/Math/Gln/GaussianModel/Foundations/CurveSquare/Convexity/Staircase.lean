import Gln.GaussianModel.Foundations.CurveSquare.Convexity.RiemannSumBoundsCost
import Gln.GaussianModel.Foundations.CurveSquare.Symmetry

namespace GaussianFoundations.Rules.Convex
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {A B P : ℕ → L.Sub Unit} {X Y : L.Sub Unit} {α φ χ ψ : Z → ℝ} {r r' δ : ℝ}

theorem thin_induction (h : IsOpenProfile ψ) (hδ : 0 < δ) (p : (Z → ℝ) → Prop) (zero : p 0)
    (add : ∀ φ β, ∀ z ∈ tsupport ψ, IsProfile φ → Thin δ z β → p φ → p (φ + β)) : p ψ := by
  obtain ⟨t, s, fin, cover⟩ := h.compact.finite_cover_balls hδ
  obtain ⟨c, hc⟩ := h.bdd
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / δ))
  rw [max_lt_iff, div_lt_iff₀ hδ] at hn
  rw [← Set.indicator_eq_self.2 ((subset_tsupport ψ).trans cover)]
  clear cover
  induction t, fin using Set.Finite.induction_on with
  | empty => simpa
  | @insert z t _ _ ih =>
    rw [Set.insert_subset_iff] at s
    have m : MeasurableSet (⋃ z ∈ t, Metric.ball z δ) := (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet
    rw [Set.biUnion_insert]
    generalize ⋃ z ∈ t, Metric.ball z δ = U at *
    obtain ⟨β, thin, e⟩ : ∃ β, Thin δ z β ∧ (n : ℝ) • β = (Metric.ball z δ \ U).indicator ψ := by
      refine ⟨_, ⟨(h.profile.indicator (measurableSet_ball.diff m)).smul (inv_pos.2 hn.1).le, fun σ => ?_, fun k => ?_⟩, smul_inv_smul₀ hn.1.ne' _⟩
      · exact (inv_mul_le_iff₀ hn.1).2 ((Set.indicator_le_self' (fun σ _ => h.1 σ) σ).trans ((hc ⟨σ, rfl⟩).trans hn.2.le))
      · exact le_of_lt (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul k)).1
    have k (k : ℕ) : p (U.indicator ψ + (k : ℝ) • β) := by
      induction k with
      | zero => simpa using ih s.2
      | succ k ih => simpa [add_smul, add_assoc] using add _ β z s.1 ((h.profile.indicator m).add (thin.1.smul k.cast_nonneg)) thin ih
    rw [Set.union_comm, ← Set.union_sdiff_self, Set.indicator_union_of_disjoint Set.disjoint_sdiff_right, ← e]; exact k n

theorem rk_generic (G : Factor C) (a : C.Alg X) (p : IsProfile χ) (z : Z) :
    ∀ᶠ y in C.generic, ∀ᶠ y' in C.generic, exc X (G.van (C.graph y (Z.shift z χ))) = exc X (G.van (C.graph y' χ)) := by
  filter_upwards [C.distant (.inf (.fixed a) (.moved (G.alg_K (Z.shift z χ)))), G.val_K] with y t v
  filter_upwards [C.distant (.inf (.fixed a) (.moved (G.alg_K χ))), G.val_K] with y' t' v'
  simp only [G.tr_K p, G.tr_K (p.shift z), shift_shift, (v _ (p.shift z)).2, (v' _ p).2] at t t'
  have := Z.isometry_real.isClosedEmbedding.noncompactSpace
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, tendsto_nhds_unique t (t'.comp (Homeomorph.mulLeft z).isClosedEmbedding.tendsto_cocompact)]

theorem van_anti (F : Factor C) (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) : ∀ᶠ y in C.generic, F.van (C.graph y ψ) ≤ F.van (C.graph y φ) :=
  F.val_K.mono fun y v => (v φ p).2 ▸ (v ψ q).2 ▸ (C.val y).mono (v ψ q).1 (v φ p).1 (F.K_anti p q l)

structure Steps (F G : Factor C) (A B P : ℕ → L.Sub Unit) : Prop where
  disjoint : Disjoint F.sites G.sites
  left (i) : C.Alg (A i) ∧ On F.sites (A i)
  right (i) : C.Alg (B i) ∧ On G.sites (B i)
  le (i j) : A i ⊓ B j ≤ P (i + j)

theorem Steps.symm (s : Steps F G A B P) : Steps G F B A P := ⟨s.1.symm, s.3, s.2, fun i j => by rw [inf_comm, add_comm]; exact s.le j i⟩

def Room (F : Factor C) (X : L.Sub Unit) (r : ℝ) : Prop :=
  ∃ J ψ w, IsProfile ψ ∧ w ≤ F.width ∧ r ≤ w - C.degree J - mass ψ ∧ X = F.van J ⊓ F.K ψ ⊓ F.T w

theorem Room.alg (h : Room F X r) : C.Alg X := by obtain ⟨_, _, _, -, -, -, rfl⟩ := h; member
theorem Room.on (h : Room F X r) : On F.sites X := by obtain ⟨_, _, _, -, -, -, rfl⟩ := h; member
theorem Room.mono (h : Room F X r) (l : r' ≤ r) : Room F X r' := let ⟨J, ψ, w, p, k, m, e⟩ := h; ⟨J, ψ, w, p, k, l.trans m, e⟩

theorem Room.cut (h : Room F X r) (q : IsProfile φ) (l : mass φ ≤ r) :
    ∀ᶠ y in C.generic, Room F (X ⊓ F.van (C.graph y φ)) (r - mass φ) ∧ exc X (F.van (C.graph y φ)) = mass φ / F.width := by
  obtain ⟨J, ψ, w, p, k, m, e⟩ := h
  filter_upwards [F.van_add_graph J] with y a
  have f : X ⊓ F.van (C.graph y φ) = F.van (J + C.graph y φ) ⊓ F.K ψ ⊓ F.T w := by rw [e, a φ q]; ac_rfl
  have d := C.degree_graph y q ▸ map_add C.degree J (C.graph y φ)
  refine ⟨⟨_, ψ, w, p, k, by linarith, f⟩, ?_⟩
  rw [eq_div_iff F.width_pos.ne', mul_comm, excess_eq_rank_sub_rank_inf₂, f, e, mul_sub, F.rk_van_K _ p k, F.rk_van_K _ p k]
  have := mass_nonneg q; grind

variable [C.Wide]

theorem cut (M) (s : Steps F G A B P) (o : IsOpenProfile α) (w : Within χ (Z.adj α)) (hx : Room F X r) (hy : Room G Y r') :
    ∀ᶠ y in C.generic, ∀ᶠ y' in C.generic, letI X' := F.van (C.graph y α); letI Y' := G.van (C.graph y' χ)
      M * exc X X' * exc Y Y' - exc Y Y' * (cost M A X - cost M A (X ⊓ X')) - exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) ≤
        count M P (G.Γ (F.K α)) (X ⊓ Y) - count M P (G.Γ (F.K α)) (X ⊓ X' ⊓ Y) := by
  obtain ⟨δ, hδ, lead⟩ := Factor.leading C (ψ := α) (by simpa using w.adj) o
  have d := s.disjoint; have c := G.const_Γ (F.K α); have := hx.on; have := On.compl hy.on d
  replace lead := @lead F G d
  generalize G.Γ (F.K α) = D at *
  have p := w.1
  clear w
  refine thin_induction o hδ (fun α => ∀ᶠ y in C.generic, ∀ᶠ y' in C.generic, letI X' := F.van (C.graph y α); letI Y' := G.van (C.graph y' χ)
    M * exc X X' * exc Y Y' - exc Y Y' * (cost M A X - cost M A (X ⊓ X')) - exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) ≤
      count M P D (X ⊓ Y) - count M P D (X ⊓ X' ⊓ Y)) ?_ fun φ β z _ q thin ih => ?_
  · filter_upwards [F.val_K] with y v
    simp [← (v 0 .zero).2, excess_eq_zero₂.2 le_top]
  filter_upwards [ih, F.val_K, G.val_K, C.eventually_dom (C.const_alg c), C.val_const c, rk_generic G hy.alg p z,
    eventually_countable_forall.2 fun i => rk_generic G (Class.inf _ hy.alg (s.right i).1) p z,
    van_anti F q (q.add thin.1) (le_add_of_nonneg_right thin.1.1)] with y ih f g _ e r₁ r₂ le
  filter_upwards [ih, r₁, eventually_countable_forall.2 r₂] with y' ih r₁ r₂
  obtain ⟨_, e₁⟩ := f φ q; obtain ⟨_, e₂⟩ := f _ (q.add thin.1); obtain ⟨_, e₃⟩ := g _ (p.shift z)
  replace lead := lead thin q .zero
  rw [G.K_zero, inf_top_eq, zero_add, adj_adj, ← (C.val y).le_iff (by in_class) (by in_class)] at lead
  simp (disch := in_class) only [PHom.map_inf, PHom.map_sup, e, e₁, e₂, e₃] at lead
  have k := (product (S := F.sites) (X := X ⊓ F.van (C.graph y φ)) (X' := F.van (C.graph y (φ + β))) (Y := Y) (Y' := G.van (C.graph y (Z.shift z χ))) M
    (by member) (by member) this (by member) (s.left · |>.2) (fun i => On.compl (s.right i).2 d) s.le).trans
      (le_sub_iff_add_le'.2 (count_add_le (D := D) M P (by order)))
  rw [cost_defect_comparison M B] at k ih ⊢
  simp only [r₁, r₂] at k
  rw [inf_assoc X _ (F.van _), inf_eq_right.2 le] at k
  rw [exc_eq_exc_inf_add_exc (inf_le_of_right_le le)]; linarith

theorem stairs (M k : ℕ) (s : Steps F G A B P) (o : IsOpenProfile α) (a : Z.adj α = α) (w : Within χ α)
    (hx : Room F X ((k + 2) * mass α / 2)) (hy : Room G Y ((k + 1) * mass α / 2)) : ∀ᶠ y in C.generic,
      mass α * (k * M * mass χ - F.width * (cost M A X + cost M A (X ⊓ F.van (C.graph y α))) - 2 * G.width * cost M B Y) ≤
        F.width * G.width * count M P (G.Γ (F.K α)) (X ⊓ Y) := by
  have m := mass_nonneg o.profile; have l := mass_mono w.1 o.profile (w.le o)
  induction k generalizing F G A B X Y with
  | zero =>
    have f := F.width_pos; have g := G.width_pos
    refine .of_forall fun y => (mul_nonpos_of_nonneg_of_nonpos m ?_).trans (mul_nonneg (by positivity) (count_nonneg ..))
    grw [← cost_defect_nonneg₂, ← cost_defect_nonneg₂, ← cost_defect_nonneg₂]; simp
  | succ k ih =>
    have f := F.width_pos; have g := G.width_pos; have := mul_nonneg k.cast_nonneg m
    rw [Nat.cast_succ] at *
    filter_upwards [cut M s o (a.symm ▸ w) hx hy, hx.cut o.profile (by linarith)] with y c ⟨room, e⟩
    obtain ⟨y', ⟨c, le⟩, ⟨-, e'⟩, ih⟩ := ((c.and (van_anti G w.1 o.profile (w.le o))).and
      ((hy.cut w.1 (by linarith)).and (ih s.symm (hy.mono (by linarith)) (room.mono (by linarith))))).exists
    grw [cost_defect_mono₂ M B (inf_le_inf_left Y le)] at ih
    rw [Factor.symm s.1.symm o, a, inf_comm Y (X ⊓ _)] at ih
    rw [e, e'] at c; field_simp at c
    linarith [mul_nonneg (mul_nonneg f.le (sub_nonneg.2 l)) (sub_nonneg.2 (cost_defect_mono₂ M A (inf_le_left : X ⊓ F.van (C.graph y α) ≤ X)))]

end GaussianFoundations.Rules.Convex
