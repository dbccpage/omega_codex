import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real Filter Topology
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [Length 𝒞] (σ : Stability D) (H : D ⥤ 𝒞) [H.Additive] {V V' : 𝒞} {A Q Z X O : D}

abbrev Band (X : D) : Prop := σ.Between (-(7 / 4)) (1 / 5) X

structure IsRow : Prop where
  exact {A Q Z : D} {i : A ⟶ Q} {q : Q ⟶ Z} : IsTri i q → len (H.obj Q) = rank (H.map i) + rank (H.map q)
  zero {X : D} : σ.above (1 / 5) X → len (H.obj X) = 0
  le : ∃ c > 0, ∀ X, len (H.obj X) ≤ c * σ.mass X

def Spans (v : V ⟶ H.obj A) : Prop := ∀ ⦃X⦄, σ.above (-(7 / 4)) X → ∀ p : A ⟶ X, v ≫ H.map p = 0 → p = 0

structure Sub (v : V ⟶ H.obj Q) where
  {A Z : D}
  {i : A ⟶ Q}
  {q : Q ⟶ Z}
  tri : IsTri i q
  below : σ.below (1 / 5) A
  above : σ.above (-(7 / 4)) Z
  w : V ⟶ H.obj A
  fac : w ≫ H.map i = v

variable {σ H} {v : V ⟶ H.obj Q} {i : A ⟶ Q} {q : Q ⟶ Z}

theorem Sub.kill (S : Sub σ H v) : v ≫ H.map S.q = 0 :=
  (S.fac.symm =≫ _).trans (by rw [Category.assoc, ← H.map_comp, S.tri.zero, H.map_zero, comp_zero])

theorem Sub.inPhaseInterval_sub_and_quotient (S : Sub σ H v) (b : Band σ Q) : Band σ S.A ∧ Band σ S.Z :=
  ⟨⟨S.tri.isExt.above₁ b.1 S.above, S.below⟩, S.above, S.tri.isExt.below₃ S.below b.2⟩

theorem Sub.band_cone_of_comp_eq {S T : Sub σ H v} {u} (e : u ≫ T.i = S.i) : Band σ (cone u) :=
  ⟨(ext_comp e).above₁ (S.above.of_iso S.tri.coneIso.symm) (T.above.of_iso T.tri.coneIso.symm), (ext_cone u).below₃ S.below T.below⟩

theorem Spans.mono (s : Spans σ H v) {v' : V' ⟶ H.obj Q} (l : ∀ {W} (p : _ ⟶ W), v' ≫ p = 0 → v ≫ p = 0) : Spans σ H v' := fun _ x p e => s x p (l _ e)

theorem Spans.quot (s : Spans σ H v) (t : IsTri i q) (b : σ.below (1 / 5) A) : Spans σ H (v ≫ H.map q) := fun _ x p e =>
  have := pi_gt_three
  t.cancel_right ((b.shift 1 (θ := -2)).perp x) ((s x _ (by simpa using e)).trans comp_zero.symm)

theorem Spans.below (s : Spans σ H v) (t : IsTri i q) (b : σ.below (1 / 5) A) (e : v ≫ H.map q = 0) : σ.below (-(7 / 4)) Z :=
  σ.below_iff.2 fun _ x p => s.quot t b x p (by rw [e, zero_comp])

namespace IsRow
variable (h : IsRow σ H)
include h

theorem mono (t : IsTri i q) (z : σ.above (-2) Z) : Mono (H.map i) := by
  obtain ⟨d, t⟩ := t.inv
  have := pi_gt_three
  exact (mono_iff_rank _).2 (by linarith [h.exact t, h.zero (z.shift (-1)), rank_le_src (H.map d), rank_nonneg (H.map d)])

theorem epi (t : IsTri i q) (z : σ.above (1 / 5) Z) : Epi (H.map i) :=
  (epi_iff_rank _).2 (by linarith [h.exact t, h.zero z, rank_le_tgt (H.map q), rank_nonneg (H.map q)])

theorem lift (t : IsTri i q) (z : σ.above (-2) Z) (e : v ≫ H.map q = 0) : ∃ w, w ≫ H.map i = v :=
  have := h.mono t z
  ((exact_iff_len (.mk (H.map i) (H.map q) (by rw [← H.map_comp, t.zero, H.map_zero]))).2 (h.exact t)).lift' v e

theorem shrink (S : Sub σ H v) (x : σ.above (-(7 / 4)) X) (p : S.A ⟶ X) (e : S.w ≫ H.map p = 0) : ∃ (T : Sub σ H v) (u : _), u ≫ S.i = T.i ∧ u ≫ p = 0 := by
  obtain ⟨K, k, t⟩ := IsTri.cocone p
  have c := σ.isTri (1 / 5) K
  obtain ⟨w, e⟩ := h.lift t x.mono e
  obtain ⟨w, rfl⟩ := h.lift (v := w) c (σ.above_hi ..).mono ((len_eq_zero_iff.1 (h.zero (σ.above_hi ..))).eq_of_tgt ..)
  exact ⟨⟨tri_cone ((σ.loι (1 / 5) K ≫ k) ≫ S.i), σ.below_lo .., (ext_comp rfl).above₂ ((ext_comp rfl).above₂ ((σ.above_hi ..).mono.of_iso c.coneIso.symm)
    (x.of_iso t.coneIso.symm)) (S.above.of_iso S.tri.coneIso.symm), w, .trans (by simp [← e]) S.fac⟩, _, rfl, by simp [t.zero]⟩

theorem exists_span (complete : Shear.IsComplete σ) (b : Band σ Q) (v : V ⟶ H.obj Q) : ∃ S : Sub σ H v, Spans σ H S.w := by
  have := pi_gt_three
  let μ := σ.proj (π / 2 - 7 / 4)
  have add : TriAdditive μ := σ.proj_additive _
  have rk {X} (x : Band σ X) : σ.rk (π / 2 - 7 / 4) X = μ X := σ.rk_eq_proj x.mono
  have pos {X} (x : Band σ X) : 0 ≤ μ X := rk x ▸ σ.rk_nonneg ..
  have top : Sub σ H v := ⟨IsTri.id_zero Q (isZero_zero D), b.2, .zero (isZero_zero D), v, by simp⟩
  have : Nonempty (Sub σ H v) := ⟨top⟩
  suffices ∃ S : Sub σ H v, μ S.A ≤ ⨅ T : Sub σ H v, μ T.A by
    refine this.imp fun S l X x p e => ?_
    obtain ⟨T, u, e, z⟩ := h.shrink S x p e
    have := l.trans (ciInf_le ⟨0, Set.forall_mem_range.2 fun T => pos (T.inPhaseInterval_sub_and_quotient b).1⟩ T)
    have := (tri_cone u).isIso_left.2 (by_contra fun n => by linarith [add (ext_cone u), (σ.proj_pos (θ := π / 2 - 7 / 4) (b := 1) (Sub.band_cone_of_comp_eq e).mono n : 0 < μ _)])
    exact zero_of_epi_comp u z
  have step (n : ℕ) (S : Sub σ H v) : ∃ (T : Sub σ H v) (u : _), u ≫ S.i = T.i ∧ μ T.A ≤ (⨅ T : Sub σ H v, μ T.A) + 1 / (n + 1) := by
    obtain ⟨U, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ T : Sub σ H v, μ T.A) (n.one_div_pos_of_nat (α := ℝ)))
    obtain ⟨T, u, e, z⟩ := h.shrink S U.above (S.i ≫ U.q) (by rw [H.map_comp, reassoc_of% S.fac, U.kill])
    obtain ⟨w, k⟩ := U.tri.lift T.i (by rwa [← e, Category.assoc])
    exact ⟨T, u, e, by linarith [add (ext_cone w), pos (Sub.band_cone_of_comp_eq k)]⟩
  choose next u e small using step
  obtain ⟨S, u, e, small⟩ : ∃ (S : ℕ → Sub σ H v) (u : ∀ n, (S (n + 1)).A ⟶ (S n).A), (∀ n, u n ≫ (S n).i = (S (n + 1)).i) ∧
    ∀ n : ℕ, μ (S (n + 1)).A ≤ (⨅ T : Sub σ H v, μ T.A) + 1 / (n + 1) := ⟨fun n => n.rec top next, fun _ => u _ _, fun _ => e _ _, fun _ => small _ _⟩
  have sum n : ∑ k ∈ .range n, σ.mass (cone (u k)) * cos 1 + σ.proj (-(3 / 4)) (S n).A ≤ σ.proj (-(3 / 4)) (S 0).A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [σ.mass_mul_cos_le' (θ := -(3 / 4)) (w := 1) (Sub.band_cone_of_comp_eq (e n)).mono zero_le_one (by linarith), σ.proj_additive (-(3 / 4)) (ext_cone (u n))]
  obtain ⟨L, p, comm, near, -⟩ := complete.limit (fun n => (S n).A) u (δ := fun n => σ.mass (cone (u n))) ⟨_, _, fun n => ⟨((S n).inPhaseInterval_sub_and_quotient b).1.1, (S n).below⟩⟩
    ((summable_mul_right_iff cos_one_pos.ne').1 (summable_of_sum_range_le (fun _ => mul_nonneg (σ.mass_nonneg _) cos_one_pos.le)
      fun n => (le_add_of_nonneg_right (σ.proj_nonneg ((S n).inPhaseInterval_sub_and_quotient b).1.mono)).trans (sum n))) fun _ => ⟨_, _, tri_cone _, le_rfl⟩
  have fac n : p n ≫ (S n).i = p 0 ≫ (S 0).i := n.rec rfl fun n ih => by rw [← e, reassoc_of% comm, ih]
  generalize p 0 ≫ (S 0).i = f at fac
  have low : σ.below (1 / 5) L := σ.below_of_approx fun ε ε0 => let ⟨n, k⟩ := (near ε ε0).exists; ⟨_, (S n).below.mono, .inr ⟨_, k⟩⟩
  have kill : v ≫ H.map (toCone f) = 0 := rank_eq_zero_iff.1 <| (rank_nonneg _).antisymm' <| le_of_forall_gt_imp_ge_of_dense fun ε ε0 => by
    obtain ⟨c, c0, le⟩ := h.le
    obtain ⟨n, C, g, t, l⟩ := (near (ε / c) (by positivity)).exists
    obtain ⟨k, e⟩ := t.desc ((S n).i ≫ toCone f) (by rw [reassoc_of% fac, (tri_cone f).zero])
    rw [show v ≫ H.map (toCone f) = ((S n).w ≫ H.map g) ≫ H.map k by rw [Category.assoc, ← H.map_comp, e, H.map_comp, reassoc_of% (S n).fac]]
    grw [rank_comp_le_mid, le, l, mul_div_cancel₀ _ c0.ne']
  obtain ⟨A, i, t⟩ := IsTri.cocone (toCone f ≫ σ.hiπ (-(7 / 4)) _)
  obtain ⟨_, _, t', -⟩ := (tri_cone f).octahedral_cocone (σ.isTri ..) t
  obtain ⟨w, k⟩ := h.lift (v := v) t (σ.above_hi ..).mono (by rw [H.map_comp, reassoc_of% kill, zero_comp])
  let T : Sub σ H v := ⟨t, t'.isExt.below₂ low (σ.below_lo ..).mono, σ.above_hi .., w, k⟩
  refine ⟨T, le_of_forall_pos_le_add fun ε ε0 => ?_⟩
  obtain ⟨n, c, l⟩ := (((tendsto_add_atTop_nat 1).eventually (near _ (half_pos ε0))).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos ε0))).exists
  have hi : σ.rk (π / 2 - 7 / 4) T.Z = _ := σ.rk_hi (cone f)
  linarith [add T.tri.isExt, add (S (n + 1)).tri.isExt, small n, rk (T.inPhaseInterval_sub_and_quotient b).2, rk ((S (n + 1)).inPhaseInterval_sub_and_quotient b).2, (σ.isNorm.coneLE_iff (tri_cone _)).1 c,
    σ.rk_le₃ ((ext_comp (fac (n + 1))).iso₃ (S _).tri.coneIso) (π / 2 - 7 / 4), σ.rk_le_mass (π / 2 - 7 / 4 + π) (cone (p (n + 1)))]

end IsRow

end FormsAsCovers.Summit.Robustness.Ranks
