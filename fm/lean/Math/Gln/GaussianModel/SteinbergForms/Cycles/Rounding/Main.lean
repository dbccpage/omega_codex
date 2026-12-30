import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.FormAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.AbstractRounding

noncomputable section

namespace SteinbergForms.Forms
open GaussianFoundations Round Cx Set
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] {σ : Type} [Fintype σ] {m : ℕ}

theorem cohomology_eq (𝒜 : Forms K σ m) (F : Cx 𝒜.bundles) (j : ℤ) {L : 𝒜.Line} (h : 𝒜.IsLine L) (d : ∀ i, Disjoint (𝒜.sites (F.line i)) (𝒜.sites L))
    (o : ∀ i k, On (𝒜.sites L)ᶜ (F.d i k).graph) : 𝒜.cohomology F j (𝒜.width L) =
      𝒜.len (F.line · * L) (F.proj j) - 𝒜.len (F.line · * L) (F.d * F.proj (j - 1)) - 𝒜.len (F.line · * L) (F.d * F.proj j) := by
  obtain ⟨U, l, c, k⟩ := ((Laurent.lies_prod (x := (F.line : _ → 𝒜.Line)) (y := fun i k => (F.d i k : Op K))).2
    ⟨Laurent.lies_pi.2 fun i => ⟨_, (d i).subset_compl_right, 𝒜.placed.supports _⟩,
      Laurent.lies_pi.2 fun i => Laurent.lies_pi.2 fun k => Op.lies_iff.2 (o i k)⟩).exists_countable
  obtain ⟨g, p⟩ := Move.exists_place c (𝒜.countable L) (subset_compl_iff_disjoint_right.1 l)
  simp only [Laurent.lies_prod, Laurent.lies_pi] at k
  let Z := free (𝔅 := 𝒜.bundles) ⟨L, 𝒜.one_mem_iff.2 h⟩ Unit (-j)
  have A i : ((F ⊠ Z).move g).line i = F.line i.1 * L :=
    (Move.act_op (α := 𝒜.Line) smul_mul' ..).trans (congrArg₂ _ (p.1 (k.1 _)) (p.2 ⟨_, le_rfl, 𝒜.placed.supports L⟩))
  have aux {𝔅 : Bundles σ} (F : Cx 𝔅) (L n a b) : (F ⊠ free L Unit n).d a b = Move.left • F.d a.1 b.1 := by simp
  have B a b : ((F ⊠ Z).move g).d a b = F.d a.1 b.1 := Eq.trans (congrArg g.act (aux (𝔅 := 𝒜.bundles) F _ _ a b)) (p.1 (k.2 a.1 b.1))
  let G : Cx 𝒜.bundles := ⟨F.ι, (F.line · * L), (F.deg · + -j), F.d, fun i => A (i, ()) ▸ Cx.one_mem .., fun a b => by
    have := ((F ⊠ Z).move g).d_mem (a, ()) (b, ()); rwa [A, A, B] at this, F.square⟩
  have e := 𝒜.length.theory.tensor_pure (A := Z) (w := 𝒜.width L) (n := -j) ⟨fun _ => rfl, fun _ => rfl⟩
  rw [show Fintype.card Z.ι = 1 from rfl, Nat.cast_one, one_smul, neg_neg] at e
  rw [cohomology, ← e, Theory.h, Theory.tensor_ρ, tensor_id, ← Theory.move _ g, moveMap_id]
  refine (Theory.h_like (G := G) _ { e := Equiv.prodPUnit _, line i := (A i).symm, deg _ := rfl, d a b := congrArg _ (B a b).symm }).trans ?_
  have q n : G.proj n = F.proj (j + n) := by simp only [Cx.proj, G, add_neg_eq_iff_eq_add, add_comm n]
  rw [𝒜.length.h_eq, q, q, add_zero]; rfl

structure Gap (𝒜 : Forms K σ m) (E : Cx 𝒜.bundles) (b : ℤ) (c : ℕ) (η : ℝ) : Prop where
  nef (i) : 0 ≤ 𝒜.width (E.line i)
  le (j) : |j - b| ≤ c → ∀ k ≤ m * Fintype.card σ, 𝒜.cohomology E j k ≤ η

theorem Gap.out {𝒜 : Forms K σ m} {E b c η} (h : 𝒜.Gap E b c η) :
    E.Born 0 ∧ 0 ≤ η ∧ ∀ j, (j - b).natAbs ≤ c → ∀ k < m * Fintype.card σ + 1, (𝒜.length.theory.tw j k).h E ≤ η :=
  ⟨fun i s => neg_zero.trans_le (h.nef i s), (Theory.nonneg ..).trans (h.le b (by simp) 0 (by simp)),
    fun j l k u => h.le j (abs_le.2 (by omega)) k (by omega)⟩

variable (σ m) in
theorem exists_twist_le [NeZero m] (R : ℝ) : ∃ C ≥ 0, ∀ {K : Lin} [Tensor K] [Complete K] {𝒜 : Forms K σ m} {E b η},
    𝒜.Gap E b (2 * (m * Fintype.card σ + 1)) η → ∀ w : σ → ℝ, (∀ s, w s ∈ Icc 0 R) → 𝒜.cohomology E b w ≤ C * η := by
  refine ⟨Theory.spread (m * Fintype.card σ + 1) ⌈R - 0⌉₊, by simp, fun {_ _ _ 𝒜 E b η} h w l => ?_⟩
  obtain ⟨born, z, h⟩ := h.out
  obtain ⟨K, e⟩ := 𝒜.base.exists_extends
  refine e.twist_le born z (fun j u k v => ?_) (l · |>.1) (l · |>.2)
  rw [zero_add]; exact (e.twist _ born born _ fun _ => k.cast_nonneg).trans_le (h _ (by omega) k v)

variable (σ m) in
theorem exists_round [NeZero m] (l : ℕ) : ∃ c T : ℕ, ∀ R : ℝ, ∃ C ≥ 0, ∀ {K : Lin} [Tensor K] [Complete K] {𝒜 : Forms K σ m} {E b η}, 𝒜.Gap E b c η →
    ∀ R' : ℝ, ∀ ε > 0, ∃ (A : Cx 𝒜.bundles) (f : A ⟶ E), (∀ i, A.deg i ≤ b + c ∧ ∀ s, -T ≤ 𝒜.width (A.line i) s) ∧ ∀ j ≥ b - l, ∀ w : σ → ℝ, (∀ s, T ≤ w s) →
      ((∀ s, w s ≤ R) → 𝒜.cohomology A j w ≤ C * η + ε) ∧ (j ≤ b → (∀ s, w s ≤ R') → 𝒜.cohomology (cone f) j w ≤ ε) := by
  set n := m * Fintype.card σ + 1
  refine ⟨Theory.window n l + l + 8 * n + 1, Theory.loss n l, fun R => ⟨Theory.spread n ⌈R - Theory.loss n l⌉₊ * Theory.price n l, by positivity,
    fun {_ _ _ 𝒜 E b η} h R' ε y => ?_⟩⟩
  obtain ⟨born, z, h⟩ := h.out
  obtain ⟨K, e⟩ := 𝒜.base.exists_extends
  obtain ⟨p, B, D, k⟩ := e.round (e.cells 𝒜.base) born z b l h R R' y
  exact ⟨p.X, p.b, fun i => ⟨(D i).trans (by omega), B i⟩, k⟩

end SteinbergForms.Forms
