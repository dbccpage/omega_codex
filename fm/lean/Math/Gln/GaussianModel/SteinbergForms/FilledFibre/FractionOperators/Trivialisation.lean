import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.BlockLinearAlgebra
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b U : Bop K} {θ ε δ η : ℝ} {R S T Z : Set Site} {X α : Type}

omit [SteinbergRankThree.Datum] in
theorem exists_room (c : R.Countable) : ∃ Q : Set Site, Q.Countable ∧ Q.Infinite ∧ Disjoint R Q := by
  have : Rᶜ.Infinite := fun f => Set.not_countable_univ (α := Site) (by simpa using c.union f.countable)
  obtain ⟨Q, s, c, i⟩ := this.exists_subset_countable_infinite
  exact ⟨Q, c, i, Set.subset_compl_iff_disjoint_left.1 s⟩

theorem exists_basis_off {G : Bop K} (g : IsProj G) (u : IsProj U) (r : G.rank = U.rank) (c : S.Countable) (o : G.On Sᶜ) (k : U.On Sᶜ) :
    ∃ v : Bop K, v.On Sᶜ ∧ Deep 0 v ∧ v * U = v ∧ ∀ a θ, (a * G).len θ ≤ (a * v).len θ := by
  obtain ⟨C, h⟩ := Copies.exists_off (k := 1) u g (by simpa) c k o
  refine ⟨C.v 0, (h 0).1, C.deep_v 0, C.v_mul 0, fun a θ => ?_⟩
  have := (C.deep_w 0).len_mul_right (θ := θ) (t := θ) (a * C.v 0)
  rwa [mul_assoc, ← Fin.sum_univ_one fun j => C.v j * C.w j, C.sum] at this

def Presented (S : Set Site) (θ η : ℝ) (t : X → Bop K) : Prop := ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (W : α → K.Map Unit β), ∀ x, ∃ j Y, ∃ a : Bop K,
  (W j).submodulePreimage Y = (val a).submodulePreimage (ball θ) ∧ Lies S Y ∧ Deep 0 a ∧ Through θ η (t x) a ∧ Through θ η a (t x)

theorem exists_trivial {J t : X → Bop K} (cZ : Z.Countable) (cR : R.Countable) (oJ : ∀ x, (J x).On Z) (ot : ∀ x, (t x).On Z) (oU : U.On Z)
    (u : IsProj U) (p : ∀ x, IsProj (J x)) (r : ∀ x, (J x).rank ≤ U.rank) (j : ∀ x, J x * t x = t x) (d : ∀ x, Deep 0 (t x)) (pos : 0 < θ) (e : 0 < η)
    (l : ∀ x, θ * (U.rank - η) ≤ (t x).len θ) (h : Presented (R \ Z) θ η t) :
    ∃ Q : Set Site, Q.Countable ∧ Disjoint R Q ∧ Nonempty (Trivial (Z ∪ Q) J t U θ (8 * η)) := by
  obtain ⟨_, _, _, _, W, h⟩ := h
  obtain ⟨G, Q₀, -, dQ, oG, g, rG, k⟩ := exists_general W cZ cR U.rank_nonneg U.rank_le_one e
  obtain ⟨v, ov, dv, vu, lv⟩ := exists_basis_off (S := R \ Z) g u rG (cR.mono Set.sdiff_subset) (oG.mono (by grind)) (oU.mono (by grind))
  have c (x) : U.rank - 4 * η ≤ (t x * v).count θ := by
    obtain ⟨w, _, _, m, o, i, a, b⟩ := h x
    have := (k w m o i pos).len_le g.deep (ot x) (rG ▸ j x ▸ (rank_mul_le_left ..).trans (r x)) (d x) i pos.le a b
    exact le_of_mul_le_mul_left (by linarith [l x, lv (t x) θ, ((d x).mul (θ := 0) dv).len_le pos.le]) pos
  obtain ⟨P, sP, cP, oP⟩ := ov.exists_countable
  obtain ⟨Q, cQ, iQ, dQ⟩ := exists_room (cR.union (cZ.union cP))
  have inv (x) : ∃ b : Bop K, b.On (Z ∪ P ∪ Q) ∧ Deep (-θ) b ∧ (J x - t x * v * b).rank ≤ 4 * η := by
    obtain ⟨b, -, db, -, rb⟩ := exists_near_inverse (p := t x * v) (p x) (by rw [← mul_assoc, j]) Set.countable_empty (by sites) (by sites) θ
    obtain ⟨g, f, o⟩ := GaussianFoundations.Nullstellensatz.exists_perm_on_union (cZ.union cP) iQ (by grind) (val b).graph
    refine ⟨g • b, by rwa [Bop.On, val_perm, ← Hom.map_graph], db.perm g, ?_⟩
    rw [← rank_perm g, smul_sub, smul_mul', smul_mul', (oJ x).fixed (by grind), (ot x).fixed (by grind), oP.fixed (by grind)] at rb
    linarith [c x, r x]
  choose b ob db rb using inv
  refine ⟨P \ Z ∪ Q, (cP.mono Set.sdiff_subset).union cQ, by simp only [Set.disjoint_left, Set.subset_def] at dQ sP ⊢; clear * - dQ sP; grind,
    ⟨v, (U * b ·), fun x => (oJ x).mono (by simp), fun x => (ot x).mono (by simp),
    oU.mono (by simp), oP.mono (by grind), fun x => (oU.mono (by simp)).mul ((ob x).mono (by grind)), u, pos.le, d, dv, fun x => u.deep.mul (db x), j, vu,
    fun x => by rw [← mul_assoc, u.idem], fun x => ?_, fun x => ?_⟩⟩
  · have a := rank_mul_add_rank_mul_le (t x * v) U (1 - b x * (t x * v))
    have q := (rank_mul_le_left _ (t x * v)).trans (rb x)
    rw [← mul_assoc _ U, mul_assoc _ v U, vu, mul_one_sub, mul_one_sub] at a
    rw [sub_mul, ← mul_assoc (J x), j, mul_assoc _ (b x)] at q
    rw [mul_assoc]; linarith [c x, count_le_rank θ (t x * v)]
  · rw [← mul_assoc, mul_assoc _ v U, vu]; linarith [rb x]

theorem exists_section [Finite α] {q : α → Bop K} {θ : α → ℝ} (c : S.Countable) (o : ∀ j, (q j).On Sᶜ) (oU : U.On Sᶜ) (u : IsProj U)
    (d : ∀ j, Deep 0 (q j)) (r : ∀ j, (q j).rank ≤ U.rank) (pos : ∀ j, 0 < θ j) (e : 0 < ε) :
    ∃ v : Bop K, v.On Sᶜ ∧ Deep 0 v ∧ v * U = v ∧ ∀ j, (q j).len (θ j) ≤ (q j * v).len (θ j) + θ j * ε := by
  choose T s cT oT using fun j => (o j).exists_countable
  obtain ⟨G, Q, -, dQ, oG, g, rG, k⟩ := exists_general (val <| q ·) (Set.countable_iUnion cT) c U.rank_nonneg U.rank_le_one e
  obtain ⟨v, ov, dv, vu, lv⟩ := exists_basis_off g u rG c (oG.mono (Set.union_subset (Set.iUnion_subset s) dQ.subset_compl_left)) oU
  refine ⟨v, ov, dv, vu, fun j => ?_⟩
  have := k j rfl (by sites) (d j) (pos j)
  linarith [this.len_le g.deep ((oT j).mono (Set.subset_iUnion T j)) (rG ▸ r j) (d j) (d j) (pos j).le (.refl ..) (.refl ..), lv (q j) (θ j)]

theorem exists_trim [Fintype α] {Φ : α → Bop K} {θ : α → ℝ} {k : ℕ} (cZ : Z.Countable) (cR : R.Countable) (oU : U.On Z) (u : IsProj U)
    (d : ∀ j, Deep 0 (Φ j)) (r : k * U.rank ≤ 1) (pos : ∀ j, 0 < θ j) (e : 0 < ε) :
    ∃ (G y : Bop K) (D : Copies k U G), D.On (R \ Z)ᶜ ∧ y.On Zᶜ ∧ Deep 0 y ∧
      (∀ t, k * U.rank * y.colen t ≤ ∑ j, ((Φ j).len (θ j) + θ j * ε)) ∧ ∀ j, (Φ j * y).len (θ j) ≤ (Φ j * G).len (θ j) + θ j * ε := by
  have lo := mul_nonneg k.cast_nonneg U.rank_nonneg
  obtain ⟨G, Q, -, dQ, oG, g, rG, h⟩ := exists_general (val <| Φ ·) cZ cR lo r e
  obtain ⟨D, oD⟩ := Copies.exists_off (S := R \ Z) u g rG (cR.mono Set.sdiff_subset) (oU.mono (by grind)) (oG.mono (by grind))
  choose y oy _ h using fun j => h j rfl (by sites) (d j) (pos j)
  simp only [rG] at h
  obtain ⟨z, oz, dz, a, b⟩ := exists_common .univ cZ oy θ
  refine ⟨G, z, D, oD, oz, dz, fun t => ?_, fun j => ?_⟩
  · grw [a t, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by linarith [h j, (Φ j * y j).len_nonneg (θ j), g.deep.len_mul_right (θ := θ j) (t := θ j) (Φ j)]
  · linarith [h j, b j (by simp) _ (d j), mul_nonneg lo ((y j).colen_nonneg (θ j))]

end SteinbergForms.Filling.Stage
