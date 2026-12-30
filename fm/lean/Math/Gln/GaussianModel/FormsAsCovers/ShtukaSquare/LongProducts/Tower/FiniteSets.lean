import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.StableHulls
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.StructureModule
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.ActionComparison
import Gln.GaussianModel.AllRanks.Variety.Cover.GradedFamilies

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Volume Grand.Count Filter Topology QuaternionForms
open FormsAsCovers.Blur.True (IsScalar)
open scoped Pointwise

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {A B C : Set F} {Λ Λ' ε : ℝ}

variable (K F) in
structure AutomorphicFormDictionary where
  k : SubField (lin F)
  [exact : Exact k]
  excess_eq (Λ : ℝ) (A : Set F) : excess (Op k.lin) Λ (toOp F '' A) ∅ = excess K Λ A ∅

attribute [instance] AutomorphicFormDictionary.exact

instance [Serves K F] : Nonempty (AutomorphicFormDictionary K F) := by
  have graph := (emb K F).toLin_graph
  have : Exact (emb K F).toLin.range := ⟨(hasProducts_iff.1 Products.out).1.image _, OpHom.sameConstants_iff.1 Serves.out⟩
  generalize (emb K F).toLin = σ at graph this
  have inj := (emb (Op σ.range.lin) (Op (lin F))).isometry.injective
  choose f e using fun a => (const_iff σ.range (x := toOp F (emb K F a))).1 ⟨_, trivial, graph a⟩
  let ψ := RingEquiv.ofBijective (⟨⟨⟨f, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, inj (by simp [e]), fun _ _ => inj (by simp [e])⟩ : K →+* _)
    ⟨fun a b (h : f a = f b) => ((toOp F).comp (emb K F)).isometry.injective ((e a).symm.trans (h ▸ e b)), fun b => by
      obtain ⟨G, -, h⟩ := (const_iff σ.range).2 ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := (Op.exists_graph (Γ := G)).2 ⟨σ.eq_iff.1 (by simpa [h] using Op.graph_fst), σ.eq_iff.1 (by simpa [h] using Op.graph_inr)⟩
      exact ⟨ofOp K a, inj ((e _).trans (Op.graph_inj.1 (by rwa [← graph, toOp_ofOp])))⟩⟩
  refine ⟨σ.range, fun Λ A => (excess_image_le ψ.toRingHom (toOp F).toRingHom (fun a => (e a).symm) A ∅).antisymm ?_ ▸ by simp⟩
  simpa [Set.image_image] using excess_image_le (Λ := Λ) ψ.symm.toRingHom (ofOp F).toRingHom
    (ψ.surjective.forall.2 fun a => by simpa using congrArg (ofOp F) (show emb _ _ (ψ a) = _ from e a)) (toOp F '' A) ∅

theorem tens_scalars (h : ∀ c ∈ C, IsScalar c) (A : Set F) : tens C A = C * od '' A := by rw [tens, Set.EqOn.image_eq_self fun c m => (h c m).ev_eq]

theorem excess_tens_row {r : ℕ} (f : C.Finite) (l : C.ncard ≤ r) (A B : Set F) : excess K Λ (tens C A) (tens C B) ≤ r * excess K Λ A B := by
  lift C to Finset F using f
  have := excess_biUnion («K» := K) (Λ := Λ) C (fun c => tens {c} A) (tens C B)
  rw [show ⋃ c ∈ C, tens {c} A = tens C A by ext; simp [mem_tens]] at this
  grw [this, Finset.sum_le_card_nsmul _ _ (excess K Λ A B) fun c m => (excess_mono le_rfl subset_rfl (tens_mono (Set.singleton_subset_iff.2 m) subset_rfl)).trans (by
    simpa using excess_tens_card («K» := K) (Λ := Λ) {c} id A B), ← l] <;> simp

theorem excess_increment (f : B.Finite) (s : A ⊆ B) (p : 0 < Λ) (o : Λ ≤ Λ') :
    Λ' * excess K Λ' A ∅ - Λ * excess K Λ A ∅ ≤ Λ' * excess K Λ' B ∅ - Λ * excess K Λ B ∅ := by
  lift A to Finset F using f.subset s
  lift B to Finset F using f
  have q := p.trans_le o
  refine le_of_forall_pos_le_add fun ε e => ?_
  have lo {Λ} (p : 0 < Λ) (S : Finset F) : ∃ y, corank K S (ideal K y) + Λ * ‖y‖ ≤ Λ * excess K Λ (S : Set F) ∅ + ε / 2 :=
    (exists_tail_lt («K» := K) (S := S) p (lt_add_of_pos_right _ (div_pos (half_pos e) p))).imp fun y h => by
      convert mul_le_mul_of_nonneg_left h.le p.le using 1 <;> simp [mul_add, mul_div_cancel₀ _ p.ne', Volume.tail]
  have hi {Λ} (p : 0 < Λ) (S : Finset F) (y) : Λ * excess K Λ (S : Set F) ∅ ≤ corank K S (ideal K y) + Λ * ‖y‖ :=
    (mul_le_mul_of_nonneg_left (tail_le p S y) p.le).trans_eq (by field_simp)
  obtain ⟨y, a⟩ := lo p A
  obtain ⟨z, b⟩ := lo q B
  obtain ⟨u, i, eu, ei, r⟩ := exists_lattice («K» := K) y z
  have := corank_submodular («K» := K) (U := B) (V := A) (A := A) (B := B) le_sup_right (le_inf le_rfl (finsetSpan_mono s)) (ideal K y) (ideal K z)
  obtain ⟨w, d⟩ := (ei.le (dvd_refl i)).2
  rw [← eu, ← ei] at this
  linear_combination a + b + this + hi q A i + hi p B u + Λ * r + mul_le_mul_of_nonneg_left (d ▸ rank_mul_le_left z w) (sub_nonneg.2 o)

namespace AutomorphicFormDictionary
variable (𝓓 : AutomorphicFormDictionary K F) {X Y : Sys (lin F)}

structure IsSpannedBy (X : Sys (lin F)) (A : Set F) : Prop where
  finite : A.Finite
  unit : ∃ s ∈ A, IsUnit s
  «over» : X.Over 𝓓.k ⊤
  rep : ∃ (Q : Sys (lin F)) (S : Finset _), Q.Over 𝓓.k 𝓓.k ∧ ↑S = toOp F '' A ∧ Rep 𝓓.k (X * Q) S

variable {𝓓}

theorem of_rep {S : Finset _} (f : A.Finite) (u : ∃ s ∈ A, IsUnit s) (e : ↑S = toOp F '' A) (r : Rep 𝓓.k X S) : 𝓓.IsSpannedBy X A :=
  ⟨f, u, let ⟨s, m, u⟩ := u; r.over (e.ge ⟨s, m, rfl⟩) (u.map _).ne_zero, 1, S, .one, e, by simpa⟩

variable (𝓓) in
theorem exists_of (f : A.Finite) (u : ∃ s ∈ A, IsUnit s) : ∃ X, 𝓓.IsSpannedBy X A ∧ ∃ Z, Rep 𝓓.k X Z ∧ 1 ∈ Z :=
  (exists_sys 𝓓.k (f.image (toOp F)).toFinset).imp fun _ r => ⟨of_rep f u (by simp) r, let ⟨s, m, u⟩ := u
    ⟨_, r.unit_mul (u.map (toOp F)).unit⁻¹.isUnit, Finset.mem_smul_finset.2 ⟨toOp F s, by simpa using ⟨s, m, rfl⟩, by simp⟩⟩⟩

theorem exists_set (o : X.Over 𝓓.k ⊤) : ∃ A, 𝓓.IsSpannedBy X A :=
  have ⟨Q, S, q, r, m⟩ := exists_rep o
  ⟨ofOp F '' S, S.finite_toSet.image _, ⟨_, ⟨1, m, rfl⟩, by simp⟩, o, Q, S, q, by simp [Set.image_image], r⟩

namespace IsSpannedBy

theorem one : 𝓓.IsSpannedBy 1 1 := of_rep Set.finite_one (by simp) (by ext; simp) .one

theorem hull (x : 𝓓.IsSpannedBy X A) (p : 0 < Λ) : X.hull 𝓓.k Λ = Λ * excess K Λ A ∅ := by
  obtain ⟨-, ⟨s, m, u⟩, o, Q, S, q, e, r⟩ := x
  rw [← 𝓓.excess_eq, ← e, ← Volume.tail, r.tail_eq p, tail_one_eq (Submodule.subset_span (e.ge ⟨s, m, rfl⟩)) fun _ _ => (u.map _).dvd, isUnit_iff_rank.1 (u.map _),
    Sys.hull_mul_const (Exact.rich _) o.source q p.le]
  field_simp

protected theorem tens (x : 𝓓.IsSpannedBy X A) (y : 𝓓.IsSpannedBy Y B) : 𝓓.IsSpannedBy (X * Y) (tens A B) := by
  obtain ⟨f, ⟨s, m, u⟩, o, Q, S, q, e, r⟩ := x
  obtain ⟨f', ⟨s', m', u'⟩, o', Q', S', q', e', r'⟩ := y
  refine ⟨finite_tens f f', ⟨_, mul_mem_tens m m', (u.map _).mul (u'.map _)⟩, o.mul o', Q * Q', S.image ev * S'.image od, q.mul q', by rw [image_tens, ← e, ← e']; simp [tens], ?_⟩
  have moved {X S} (r : Rep 𝓓.k X S) J : Rep 𝓓.k X (S.image (moveHom J)) := by
    obtain ⟨g, h⟩ := exists_move_on J S.countable_toSet
    exact (Finset.image_congr h).symm ▸ r.copy g
  rw [mul_mul_mul_comm]
  exact (moved r _).mul (moved r' _) (Finset.forall_mem_image.2 fun _ _ => Finset.forall_mem_image.2 fun _ _ => evenEmbedding_apart_oddEmbedding ..)

theorem smul {s} (x : 𝓓.IsSpannedBy X A) (u : IsUnit s) : 𝓓.IsSpannedBy X ((s * ·) '' A) :=
  have ⟨f, ⟨t, m, v⟩, o, Q, S, q, e, r⟩ := x
  ⟨f.image _, ⟨_, ⟨t, m, rfl⟩, u.mul v⟩, o, Q, _, q, by simp [e, ← Set.image_smul, Set.image_image], r.unit_mul (u.map (toOp F))⟩

theorem copy (x : 𝓓.IsSpannedBy X A) (g : 𝔖) : 𝓓.IsSpannedBy X ((g • ·) '' A) :=
  have ⟨f, ⟨t, m, v⟩, o, Q, S, q, e, r⟩ := x
  ⟨f.image _, ⟨_, ⟨t, m, rfl⟩, v.map (MulSemiringAction.toRingHom 𝔖 F g)⟩, o, Q, _, q, by simp [e, ← Set.image_smul, Set.image_image], r.copy g⟩

theorem mul (x : 𝓓.IsSpannedBy X A) (y : 𝓓.IsSpannedBy Y B) (a : ∀ s ∈ A, ∀ t ∈ B, s ⫫ t) : 𝓓.IsSpannedBy (X * Y) (A * B) := by
  obtain ⟨f, ⟨s, m, u⟩, o, Q, S, q, e, r⟩ := x
  obtain ⟨f', ⟨s', m', u'⟩, o', Q', S', q', e', r'⟩ := y
  refine ⟨f.mul f', ⟨_, Set.mul_mem_mul m m', u.mul u'⟩, o.mul o', Q * Q', S * S', q.mul q', by simp [Set.image_mul, e, e'], mul_mul_mul_comm X Q Y Q' ▸ r.mul r' fun _ m _ n => ?_⟩
  obtain ⟨s, i, rfl⟩ := e.le m
  obtain ⟨t, j, rfl⟩ := e'.le n
  exact (toOp F).apart ((toOp F).apart (a s i t j).symm).symm

theorem scalars (x : 𝓓.IsSpannedBy X A) (y : 𝓓.IsSpannedBy Y B) (a : ∀ s ∈ A, IsScalar s) : 𝓓.IsSpannedBy (X * Y) (A * B) := x.mul y fun s m _ _ => .of_fixed (a s m).2

theorem pow (x : 𝓓.IsSpannedBy X A) (a : ∀ s ∈ A, IsScalar s) (m : ℕ) : 𝓓.IsSpannedBy (X ^ m) (A ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using one
  | succ m h => simpa only [pow_succ'] using x.scalars h a

theorem covers (x : 𝓓.IsSpannedBy X A) (y : 𝓓.IsSpannedBy Y B) (l : A ⊆ B) : Sys.Covers 𝓓.k 0 Y X := fun M o Λ z => by
  obtain rfl | p := z.eq_or_lt
  · simp
  obtain ⟨C, c⟩ := exists_set o
  grw [(x.tens c).hull p, (y.tens c).hull p, l]; simp

end IsSpannedBy
end AutomorphicFormDictionary

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {𝒰 : Ultrafilter I}

theorem exists_counter {hull : (I → Sys Ω) → ℝ → ℝ} (b : ∀ {s : Set (Fam k 𝒰)}, s.Countable → ∃ (P : I → Sys Ω) (κ : I → ℝ), (∀ n, ∃ Z, Rep k (P n) Z ∧ 1 ∈ Z) ∧ (∀ n, 0 < κ n) ∧
    (∀ N, Systems k 𝒰 N → ∀ Λ ≥ 0, hull (P * N) Λ ≤ hull N Λ) ∧ ∀ N ∈ s, ∀ Λ ≥ 0, hullIn k 𝒰 (P * N) κ Λ = hull N Λ) :
    ∃ 𝓒 : Counter (Op k.lin) (Op Ω) 𝒰, ∀ {X M Λ}, (∀ n, Rep k (X n) (M n)) → 0 < Λ → 𝓒.tail M Λ = share k 𝒰 M * (hull X Λ / Λ) := by
  choose Y y using fun (M : I → Finset (Op Ω)) n => exists_sys k (M n)
  have read {X P : I → Sys Ω} {M Z : I → Finset (Op Ω)} {κ : I → ℝ} {Λ : ℝ} (h : ∀ n, Rep k (X n) (M n)) (r : ∀ n, Rep k (P n) (Z n) ∧ 1 ∈ Z n ∧ Sep (M n) (Z n)) (z : ∀ n, 0 < κ n)
      (e : ∀ Λ ≥ 0, hullIn k 𝒰 (P * toFam k 𝒰 X) κ Λ = hull (toFam k 𝒰 X) Λ) (p : 0 < Λ) :
      Tendsto (fun n => tail (Op k.lin) (Λ * κ n) (M n * Z n)) 𝒰 (𝓝 (share k 𝒰 M * (hull X Λ / Λ))) := by
    by_cases s : share k 𝒰 M = 0
    · rw [s, zero_mul]
      refine squeeze_zero (by simp) (fun n => ?_) (s ▸ tendsto_share k 𝒰 M)
      obtain ⟨_, m, d⟩ := exists_sample («K» := Op k.lin) (M n * Z n).finite_toSet
      rw [← tail_one_mul (r n).2.1 (M n), tail_one_eq m d]; exact tail_le_norm d
    have x := systems_of_share h s
    rw [toFam_eq x] at e
    refine ((tendsto_share k 𝒰 M).mul ((e Λ p.le ▸ tendsto_hullIn (.mul (.of_forall fun n => (r n).1.over (r n).2.1) x) z p.le).div_const Λ)).congr fun n => ?_
    rw [((h n).mul (r n).1 (r n).2.2).tail_eq (mul_pos p (z n)), tail_one_mul (r n).2.1, mul_comm (X n), div_div, mul_comm Λ]; rfl
  have off {P} {α : Type} [Countable α] (M : α → Finset (Op Ω)) : (∃ Z, Rep k P Z ∧ 1 ∈ Z) → ∃ Z, Rep k P Z ∧ 1 ∈ Z ∧ ∀ a, Volume.Sep (M a) Z := fun ⟨Z, r, o⟩ =>
    have ⟨g, h⟩ := exists_apart_copy ((↑) : Z → Op Ω) fun s : Σ a, M a => s.2.1
    ⟨_, r.copy g, Finset.mem_smul_finset.2 ⟨1, o, smul_one g⟩, fun a s m => Finset.forall_mem_image.2 fun t n => (h.apply ⟨t, n⟩).symm.apply ⟨a, s, m⟩⟩
  have same {X M Λ} (h : ∀ n, Rep k (X n) (M n)) (p : 0 < Λ) : share k 𝒰 M * (hull (Y M) Λ / Λ) = share k 𝒰 M * (hull X Λ / Λ) := by
    obtain ⟨P, κ, r, z, -, e⟩ := b (s := {toFam k 𝒰 X, toFam k 𝒰 (Y M)}) (by simp)
    choose Z r using fun n => off (fun _ : Unit => M n) (r n)
    simp only [forall_const] at r
    exact tendsto_nhds_unique (read (y M) r z (e _ (by simp)) p) (read h r z (e _ (by simp)) p)
  refine ⟨⟨fun M Λ => share k 𝒰 M * (hull (Y M) Λ / Λ), fun _ => False, False.elim, fun {s} c => ?_⟩, same⟩
  have := c.to_subtype
  obtain ⟨P, κ, r, z, small, e⟩ := b (c.image fun M => toFam k 𝒰 (Y M))
  choose Z r o a using fun n => off (fun M : s => M.1 n) (r n)
  have one : 1 ≤ Z := fun n => Finset.one_subset.2 (o n)
  refine ⟨Z, κ, one, fun g M a Λ p => ?_, fun M m => ⟨⟨z, ⟨(a · ⟨M, m⟩)⟩, read (y M) (fun n => ⟨r n, o n, a n ⟨M, m⟩⟩) z (e _ ⟨M, m, rfl⟩)⟩, False.elim⟩⟩
  rw [same (X := Y M * P) (M := M * g • Z) (fun n => (y M n).mul ((r n).copy _) (a.1 n)) p, Counting.share_mul (one_le_copy one g), mul_comm (Y M)]
  obtain s | s := (ge_of_tendsto' (tendsto_share k 𝒰 M) fun _ => tail_nonneg).eq_or_lt
  · simp [← s]
  grw [small _ (systems_of_share (y M) s.ne') Λ p.le]

theorem Counting.exists_of_bases {hull : (I → Sys Ω) → ℝ → ℝ} (b : ∀ s : Set (Fam k 𝒰), s.Countable → ∃ (P : I → Sys Ω) (κ : I → ℝ), (∀ n, ∃ Z, Rep k (P n) Z ∧ 1 ∈ Z) ∧ (∀ n, 0 < κ n) ∧
    (∀ N, Systems k 𝒰 N → ∀ Λ ≥ 0, hull (P * N) Λ ≤ hull N Λ) ∧ ∀ N ∈ s, (∀ Λ ≥ 0, hullIn k 𝒰 (P * N) κ Λ = hull N Λ) ∧
    ((∀ ε > 0, ∃ Λ > 0, hull N Λ ≤ ε * Λ) → ∀ (Y : I → Sys Ω) σ c Λ, (∀ᶠ n in 𝒰, (Y n).IsSub k (P n * N.1 n)) →
      Tendsto (fun n => (Y n).rank / (P n * N.1 n).rank) 𝒰 (𝓝 σ) → Tendsto (fun n => ((P n * N.1 n).size - (Y n).size) / (P n * N.1 n).rank / κ n) 𝒰 (𝓝 c) →
      0 < σ → 0 ≤ Λ → hull N Λ ≤ σ * hull Y Λ + c)) : ∃ 𝓢 : Counting k 𝒰, 𝓢.hull = hull :=
  have ⟨𝓒, e⟩ := exists_counter (hull := hull) fun c => let ⟨P, κ, r, p, s, h⟩ := b _ c; ⟨P, κ, r, p, s, fun N m => (h N m).1⟩
  ⟨⟨_, 𝓒, e, b _⟩, rfl⟩

end

end FormsAsCovers.Blur.Long
