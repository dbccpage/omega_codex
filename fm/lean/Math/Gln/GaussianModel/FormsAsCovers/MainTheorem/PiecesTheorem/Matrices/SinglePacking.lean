import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SymmetricPacking
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GeneratorMaps

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β : Type} [OpField K] [OpField F] {v w : ℝ × ℝ} {ε : ℝ}

theorem exists_change [Fintype α] {e : K} (P : Mx.Packing e α) {u r : α → K} (one : ∀ a, r a * u a = e) (zero : Pairwise fun a b => r a * u b = 0) : ∃ w, ∀ a, w * u a = P.inj a :=
  ⟨∑ a, P.inj a * r a, fun a => by rw [Finset.sum_mul, Fintype.sum_eq_single a fun b n => by rw [mul_assoc, zero n, mul_zero], mul_assoc, one, P.inj_mul]⟩

namespace Thin
variable [Consts K F] {C : Thin K F}

theorem V_eq_zero (n : ¬0 ≤ w) (N) : C.V (shrink N w) = 0 := of_not_not fun z => n (nonneg_of_smul_nonneg_of_pos_left (C.nonneg z) (by positivity))

theorem Layout.isPoly (L : C.Layout) {s : I → F} (o : ∀ q, Lies L.Aᶜ (s q)) (h : ∀ w ≥ 0, ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ γ z : K, (q.1 + 1) ^ 2 * ‖z‖ ≤ ε ∧
    ‖(s q * (C.pad q.1 (C.seq q.2.2) * emb K F (C.V (shrink q.1 w))) - C.pad q.1 (C.seq q.2.2) * emb K F (C.V (shrink q.1 (v + w))) * emb K F γ) * emb K F (1 - z)‖ ≤
      ε * ‖C.p (C.seq q.2.2)‖) : L.pads.IsPoly v (mk₃ s) := by
  rintro w _ ⟨c, has, rfl⟩
  by_cases p : 0 ≤ w
  swap; · rw [show c = 0 from funext₂ fun q l => by rw [← has q l]; simp [Pads.cut, V_eq_zero p], map_zero, smul_zero]; exact Submodule.zero_mem _
  let Δ (q : I) (γ : K) := s q * (C.pad q.1 (C.seq q.2.2) * emb K F (C.V (shrink q.1 w))) - C.pad q.1 (C.seq q.2.2) * emb K F (C.V (shrink q.1 (v + w))) * emb K F γ
  obtain ⟨x, h⟩ := exists_slow (fun q (x : K × K) => max ((q.1 + 1) ^ 2 * ‖x.2‖) (‖Δ q x.1 * emb K F (1 - x.2)‖ / ‖C.p (C.seq q.2.2)‖)) fun ε z =>
    (h w p ε z).mono fun q ⟨γ, z, a, b⟩ => ⟨(γ, z), max_le a ((div_le_iff₀ (C.pos _)).2 b)⟩
  have cut (q l) : od (corner K (C.κ q)) * c q l = c q l := by
    rw [← has q l, Pads.cut, ← mul_assoc, (evenEmbedding_apart_oddEmbedding ..).commute.symm.left_comm, ← map_mul, corner_spec.1]
  refine ⟨fun q l => L.pads.cut q (v + w) * (ev (x q).1 * c q l), fun q l => by rw [← mul_assoc, Pads.cut_cut _ _ le_rfl],
    .symm <| (smul_vec ..).trans <| vec_eq_vec <| vec_small fun ε z => (h ε z).mono fun q k => ?_⟩
  rw [max_le_iff, div_le_iff₀ (C.pos _)] at k
  obtain ⟨y, dvd, ly⟩ := exists_dvd_all .univ fun l => emb K F ((L.u q).inj l) * (Δ q (x q).1 * emb K F (1 - (x q).2))
  obtain ⟨a, fix, la⟩ := exists_fix_all .univ fun l => ev (x q).2 * c q l
  obtain ⟨u, e⟩ := Finset.dvd_sum fun l m => (map_dvd ev (dvd l m)).mul_right (emb K F (c q l))
  refine ⟨y, a, u, ∑ l, ev (emb K F ((L.u q).inj l) * Δ q (x q).1) * emb K F (ev (x q).2 * c q l), ly.trans ((Finset.sum_le_card_nsmul _ _ _ fun _ _ => (rank_mul_le_right ..).trans k.2).trans ?_),
    la.trans ((Finset.sum_le_card_nsmul _ _ (‖(x q).2‖ / C.κ q) fun l _ => ?_).trans ?_), ?_⟩
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linear_combination ε * (C.n_mul q).2
  · rw [← cut, ← mul_assoc]; grw [rank_mul_le_left, (evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_ev, norm_auxMap, corner_spec.2]; rfl
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linear_combination ‖(x q).2‖ * C.n_le q + k.1
  rw [← e, Finset.sum_mul, ← Finset.sum_add_distrib, comb_eq, comb_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l m => ?_
  rw [mul_assoc _ _ (emb K F a), ← map_mul, fix l m]; unfold Pads.cut; beta_reduce
  rw [mul_assoc _ (od _), (evenEmbedding_apart_oddEmbedding (x q).1 _).commute.symm.left_comm, cut]
  have V := congrArg (emb K F) (Pads.V_mul (has q l))
  simp only [map_mul, map_ev] at V
  simp only [Δ, V, map_mul, map_sub, map_one, map_ev, mul_sub, sub_mul, mul_assoc, _root_.mul_one,
    ((Apart.commute ⟨_, (emb K F).lies_iff.2 (L.lies_u q l), o q⟩).map ev).left_comm]; abel

end Thin

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {U V : P → ℝ}

theorem cleared_of {a : α → Y.Fn} {b : β → Y.Fn} (w : Y.C) (g : 𝔖) (e : ∀ x, ∃ l t, emb _ _ w * g • a l * emb Y.C _ t = b x) :
    Y.IsCleared ε U V (.range a) → Y.IsCleared ε U V (.range b) := by
  rintro ⟨σ, m, y, large, small, h⟩
  refine ⟨σ, m, emb _ _ (ev w) * TestsBoundedBy.spare g • y, large, (rank_mul_le_right ..).trans (by rwa [rank_smul]), Set.forall_mem_range.2 fun x => ?_⟩
  obtain ⟨l, t, e⟩ := e x
  obtain ⟨s, m, _, ⟨z, rfl⟩, k⟩ := Submodule.mem_sup.1 (h _ ⟨l, rfl⟩)
  rw [← e, map_mul, (evenEmbedding_apart_oddEmbedding (emb _ Y.Fn t) σ).commute.right_comm, ← map_ev (emb _ _) t]
  refine Submodule.smul_mem _ (op (ev t)) (Submodule.mem_sup.2 ⟨_, zero_add V ▸ mul_mem_sections_add (emb_const_mem_sections (ev w)) (smul_mem_sections_of_mem (TestsBoundedBy.spare g) m), _, ⟨TestsBoundedBy.spare g • z, rfl⟩, ?_⟩)
  rw [mul_assoc, ← mul_add, ← smul_mul', ← smul_add, k, smul_mul', (lies_range_odd_oddEmbedding σ).fixed (by simp), map_mul ev, map_ev, mul_assoc]
  exact congrArg (fun x => _ * (x * _)) (move_smul TestsBoundedBy.even (by simp) _).symm

def Thin.HasNearSectionPacking (C : Thin Y.C F) (ι : F →ₒ Y.Fn) (D : ℝ × ℝ → P → ℝ) : Prop := ∀ ⦃N v⦄, 0 ≤ v → shrink N v ≤ (1 / 2, 1 / 2) → ∀ ε > 0, ∀ᶠ i in C.thin,
  ∃ u : Mx.Packing (C.p i) (Fin ⌊‖C.p i‖⁻¹⌋₊), Y.IsCleared ε (D (ε, ε)) (D (v + (ε, ε))) (.range fun l => emb _ _ (u.inj l) * ι (C.pad N i * emb _ _ (C.V (shrink N v))))

theorem Degrees.clear_zero (D : Degrees H) {α : I → Type} {a : ∀ q, α q → Y.Fn} (h : ∀ q l, a q l = 0) : D.Clear v a := fun ε p => .of_forall fun q =>
  ⟨_, ⟨1, Y.all.one (D.nonneg ⟨p.le, p.le⟩), rfl⟩, 0, by simpa using p.le, by simpa using p.le, Set.forall_mem_range.2 fun l => by rw [h, map_zero, zero_mul]; exact Submodule.zero_mem _⟩

abbrev Thin.Layout.comparisonOfPacking {C : Thin Y.C F} (L : C.Layout) (D : Degrees H) {ι : F →ₒ Y.Fn} (const : ∀ c : Y.C, ι (emb _ _ c) = emb _ _ c) (h : C.HasNearSectionPacking ι (D.deg ·)) : NearSectionPair H L.exchange where
  toDegrees := D
  ι := ι
  const := const
  second := L.second
  spare := L.spare
  free := TestsBoundedBy.even.trans L.free
  range_second := L.range_second
  disjoint := L.off_spare.mono_right Set.subset_union_right
  off_free := L.off_free.mono_left (Set.range_comp_subset_range TestsBoundedBy.even L.free)
  clear v := by
    by_cases z : 0 ≤ v
    swap; · exact D.clear_zero (by simp [Pads.pad, Thin.V_eq_zero z])
    refine fun ε p => C.eventually ((eventually_shrink v).mono fun N l => .of_forall fun _ => (h z l ε p).mono ?_)
    rintro _ ⟨u, k⟩ q rfl - rfl
    obtain ⟨w, e⟩ := exists_change (L.u q) u.proj_inj fun _ _ => u.proj_inj_of_ne
    exact cleared_of w 1 (fun l => ⟨l, 1, by simp only [Pads.pad, ← e l, one_smul, map_mul, const, mul_assoc, map_one, _root_.mul_one]⟩) k
  clear' v := by
    by_cases z : 0 ≤ v
    swap; · exact D.clear_zero (by simp [Thin.V_eq_zero z])
    refine fun ε p => C.eventually ((eventually_shrink v).mono fun N l => (h z l ε p).mono fun _ ⟨u, k⟩ => .of_forall ?_)
    rintro _ q rfl rfl -
    have c := Thin.corner_of (L.smul_c (C.κ q))
    obtain ⟨Q, far⟩ := exists_packing_on (α := Fin (C.κ q)) c.1 (by simp [c.2, mul_inv_le_one]) (L.lies_c _) L.free
    obtain ⟨Z, eq, on⟩ : ∃ Z, C.pad q.1 (C.seq q.2.1) * emb _ F (C.V (shrink q.1 v)) = Z ∧ Lies (C.S ∪ C.g '' C.S) (C.g • Z) :=
      ⟨_, rfl, (Lies.image ((lying F _).mul_mem (C.lies_pad ..) ((emb _ F).lies_iff.2 (C.lies_V _))) _).mono Set.subset_union_right⟩
    obtain ⟨g, fix, near⟩ := Free.exists_into (C.countable.union (C.countable.image C.g)) (Nominal.lies (C.g • (u.inj, u.proj, C.p (C.seq q.2.1), Z))) L.spare
    have ap := far.apart near <| ((L.off_plain.mono_right (Set.union_subset_union_right _ L.off_spare.subset_compl_right)).union_left
      (L.off_free.mono_right (Set.union_subset_union_left _ (Set.union_subset_union L.left L.right)))).mono_right (Set.union_subset_union_left _ Set.inter_subset_left)
    have comm (a b) : Commute (g • C.g • u.inj a) (Q.inj b) ∧ Commute (g • C.g • C.p (C.seq q.2.1)) (Q.proj b) ∧ Commute (g • C.g • Z) (emb _ F (Q.inj b)) := by
      obtain ⟨T, x, y⟩ := ap
      simp only [Prod.smul_mk, lies_prod] at x y
      exact ⟨.symm (Apart.commute ⟨T, x.1.apply b, y.1.apply a⟩), .symm (Apart.commute ⟨T, x.2.apply b, y.2.2.1⟩), .symm (Apart.commute ⟨T, (emb _ F).lies_iff.2 (x.1.apply b), y.2.2.2⟩)⟩
    have same := (((C.lies_p (C.seq q.2.1)).image C.g).mono Set.subset_union_right).fixed fix
    rw [on.fixed fix, same] at comm
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (C.m q) × Fin (C.n q)) (β := Fin ⌊‖C.p (C.seq q.2.1)‖⁻¹⌋₊ × Fin (C.κ q)) (by
      simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.div_mul_le_self ..)
    have val (a b x y) : Q.proj x * g • C.g • u.proj a * (g • C.g • u.inj b * Q.inj y) = Q.proj x * g • C.g • (u.proj a * u.inj b) * Q.inj y := by simp only [smul_mul', mul_assoc]
    have diag (a x y) : Q.proj x * g • C.g • (u.proj a * u.inj a) * Q.inj y = C.g • C.p (C.seq q.2.1) * (Q.proj x * Q.inj y) := by rw [u.proj_inj, same, ← (comm a x).2.1.eq, mul_assoc]
    obtain ⟨w, e⟩ := exists_change (L.W q) (u := fun x => g • C.g • u.inj (f x).1 * Q.inj (f x).2) (r := fun x => Q.proj (f x).2 * g • C.g • u.proj (f x).1)
      (fun x => by rw [val, diag, Q.proj_inj]) fun x y n => by
        obtain e | e := eq_or_ne (f x).1 (f y).1 <;> rw [val]
        exacts [by rw [e, diag, Q.proj_inj_of_ne fun k => n (f.injective (Prod.ext e k)), mul_zero], by simp [u.proj_inj_of_ne e]]
    refine cleared_of w (g * C.g) (fun x => ⟨(f x).1, Q.inj (f x).2, ?_⟩) k
    simp only [← const, ← map_mul ι, ← map_smul ι]
    refine congrArg ι ?_
    rw [eq, mul_smul, smul_mul', smul_mul', on.fixed fix, ← mul_assoc, (comm (f x).1 _).2.2.right_comm, ← map_smul (emb _ F), ← map_smul (emb _ F), ← map_mul, ← map_mul, mul_assoc w, e]
    nth_rw 1 [← (L.W q).inj_mul]
    rw [map_mul, map_mul, ← mul_assoc, ((emb _ F).apart (L.apart (on.mono Set.subset_union_left) _)).commute.right_comm, mul_assoc _ _ (C.g • Z), map_smul (emb _ F), ← smul_mul', ← eq,
      ← mul_assoc (emb _ F (C.p _)), C.target]
    simp only [map_mul, smul_mul', map_smul (emb _ F), mul_assoc]

end FormsAsCovers.Summit.Prime.Yoneda
