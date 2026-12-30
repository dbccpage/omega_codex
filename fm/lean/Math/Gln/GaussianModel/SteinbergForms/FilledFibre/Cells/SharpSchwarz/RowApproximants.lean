import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.WeightBounds

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField ordOp)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {T T' : Set Site} {Y : Set (Pt (m + 1))} {Z Z' W : Set G}
  {s : Leaf.Stage} {t C θ ε : ℝ}

theorem Weighted.eventually_mem {κ : Type} [Finite κ] {f : κ → L.Fun} {w} (h : Weighted T Y C θ f w) (b : Leaf.Bounded Y) (x : Fixed Y) (n : 0 ≤ θ + C) (p : 0 < ε)
    {ι : Type} [Finite ι] {V : ι → Set _} (a : ∀ j, Affinoid (V j) ∧ V j ⊆ Y) : ∀ᶠ s in atTop, ∀ k, f k ∈ L.span s fun i =>
      {f | (∀ j, Almost s (V j) ((-C - ε) * σ.N i) ((θ + C) * σ.N i) f) ∧ ∀ z ∈ Y, ‖f z‖₊ ≤ (pw (-(3 * ε)) * max (w k z) (pw θ)) ^ σ.N i} := by
  obtain ⟨t, fin, cov, H⟩ := h.exists_cover b x n p
  choose fx u H using fun V : t => H V V.2
  obtain ⟨_, _⟩ := (fin.fintype, Fintype.ofFinite ι)
  filter_upwards [L.eventually_level, eventually_all.2 fx, eventually_all.2 fun j => (a j).1.fixes] with s l x y k
  have := (mem_span_almost (A := Sum.elim V fun U : t => U ∩ Y)
    (a := Sum.elim (fun _ => -C) (u · k)) (e := Sum.elim (fun _ => θ + C) 0) l (Sum.forall.2 ⟨y, x⟩) (fun _ => p) (Sum.forall.2 ⟨fun j => h.low (a j).2 k, fun V => (H V k).2.1⟩)
    (Sum.forall.2 ⟨fun j => by simpa using (h.isSection k).near _ (a j).2 (a j).1, fun V => by simpa using (H V k).2.1.near⟩))
  apply span_mono _ this
  refine fun _ => .of_forall fun i f m _ _ => ⟨fun j => m (.inl j), fun z o => ?_⟩
  obtain ⟨U, c, d⟩ := cov o
  grw [val_iff.1 (m (.inr ⟨U, c⟩)).1 z ⟨d, o⟩, ← (H ⟨U, c⟩ k).2.2 z ⟨d, o⟩, ← pw_add]; exact le_of_eq (by dsimp; ring_nf)

variable (s Z') in
structure Rows (Φ : Pair L L' T T') where
  α : Type
  [fintype : Fintype α]
  term : α → Φ.κ
  f : α → ∀ i, L.Idx i → Pt (m + 1) → Cl
  g : α → ∀ i, L'.Idx i → Pt (m + 1) → Cl
  left (k) : IsRow s (f k)
  right (k) : IsRow s (g k)
  level : L.level ≤ s.2
  out (Z : Set G) : ∃ x : α → Bop K, (∀ k, Deep 0 (x k)) ∧ ∀ q q', IsTest s q → IsTest s q' → (L.cut s.2 Z • L.read s q) (Φ.slice (L'.cut s.2 Z' • L'.read s q')) =
    ∑ k, (ordOp K L.chart fun i => .of fun u v => q i (f k i v) u) * (ordOp K L'.chart fun i => .of fun u v => q' i (g k i v) u) * x k

variable {Φ : Pair L L' T T'}

variable (Z') in
theorem exists_rows₂ {Λ Λ' : Φ.κ → _} (a : ∀ k, Φ.fst k ∈ L.span s (Λ k)) (b : ∀ k, Φ.snd k ∈ L'.span s (Λ' k)) (l : L.level ≤ s.2)
    (coef : ∀ k, Deep 0 (Φ.coef k)) : ∃ R : Rows Z' s Φ, ∀ᶠ i in σ.𝒰, ∀ k, (∀ u, R.f k i u ∈ Λ (R.term k) i) ∧ ∀ u, R.g k i u ∈ Λ' (R.term k) i := by
  choose J _ f x r rd using fun k => ((Φ.on_fst k).mono (Φ.disjoint.subset_compl_right.trans subset_union_left)).exists_sum Φ.right.2 (Φ.disjoint.symm.mono_right Φ.left.1) (a k)
  choose J' _ g x' r' rd' using fun k => mem_span_iff.1 (b k)
  have w {Z} : (L.cut s.2 Z).On T'ᶜ := on_cut.mono (subset_union_left.trans (Φ.left.1.trans Φ.disjoint.subset_compl_right))
  have z {L : Setting K (m + 1) Γ G} {Z y} (h : ‖y‖ ≤ 1) : Deep 0 (L.cut s.2 Z * (L.cut s.2 univ * y)) :=
    (deep_zero_iff.2 norm_cut).mul ((deep_zero_iff.2 norm_cut).mul (θ := 0) (deep_zero_iff.2 h))
  have c {y : Bop K} (h : y.On T'ᶜ) (a) := (h.commute_ordOp L'.chart (disjoint_compl_left.mono_right (subset_union_right.trans Φ.right.1)) a).left_comm
  refine ⟨⟨Σ k, J k × J' k, (·.1), fun k => f _ k.2.1, fun k => g _ k.2.2, fun _ => (r _ _).1, fun _ => (r' _ _).1, l, fun Z =>
    ⟨_, fun k => (z (L := L) (Z := Z) (r _ k.2.1).2.2.1).mul ((z (L := L') (Z := Z') (r' _ k.2.2).2.2).mul (θ := 0) (coef k.1)), fun q q' t t' => ?_⟩⟩,
    eventually_all.2 fun k => (r _ k.2.1).2.1.and (r' _ k.2.2).2.1⟩
  simp only [Pair.map_slice, Fintype.sum_sigma, Fintype.sum_prod_type_right, rd, rd', map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, op_smul_eq_mul,
    read_ofRow t (r _ _).1, read_ofRow t' (r' _ _).1, (commute_cut _).left_comm, Finset.sum_mul, Finset.mul_sum, mul_assoc, c w, c (r _ _).2.2.2]

namespace Rows
attribute [instance] fintype
variable (R : Rows Z' s Φ)

abbrev Vec := Σ i : σ, R.α × L.Idx i × L'.Idx i → Cl

def tap (p : R.Vec) (z : Pt (m + 1)) (q : (Pt (m + 1) → Cl) → Cl) : Cl := ∑ y, p.2 y * R.f y.1 p.1 y.2.1 z * q (R.g y.1 p.1 y.2.2)

def shadow (Z : Set G) : Filter R.Vec :=
  (⨅ j : {j : Set _ × _ × ℝ // s.Fixes (· ∈ j.1) ∧ IsTest s j.2.1 ∧ Low (Φ.slice (L'.cut s.2 Z' • L'.read s j.2.1)) Z j.1 j.2.2},
    𝓟 {p | ∀ z ∈ j.1.1, ∀ u, ‖R.tap p z (j.1.2.1 p.1 · u)‖ ≤ (ℓ : ℝ) ^ (-(j.1.2.2 * σ.N p.1))}) ⊓ comap (·.1) σ.𝒰 ⊓ 𝓟 {p | ∀ y, ‖p.2 y‖ ≤ 1}

theorem tendsto : Tendsto (·.1) (R.shadow Z) σ.𝒰 := tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
theorem integral : ∀ᶠ p in R.shadow Z, ∀ y, ‖p.2 y‖ ≤ 1 := mem_inf_of_right (mem_principal_self _)

theorem shadow_mono (l : W ⊆ Z) : R.shadow W ≤ R.shadow Z := inf_le_inf_right _ <| inf_le_inf_right _ <|
  iInf_mono' fun j => ⟨⟨j.1, j.2.1, j.2.2.1, j.2.2.2.of_le l .rfl le_rfl⟩, le_rfl⟩

variable {q : ∀ i, (Pt (m + 1) → Cl) → L'.Idx i → Cl} (h : IsTest s q)
include h

theorem eventually (x : s.Fixes (· ∈ Y)) (l : Low (Φ.slice (L'.cut s.2 Z' • L'.read s q)) Z Y t) :
    ∀ᶠ p in R.shadow Z, ∀ z ∈ Y, ∀ u, ‖R.tap p z (q p.1 · u)‖ ≤ (ℓ : ℝ) ^ (-(t * σ.N p.1)) :=
  mem_inf_of_left (mem_inf_of_left (mem_iInf_of_mem ⟨(Y, q, t), x, h, l⟩ (mem_principal_self _)))

theorem eventually_of_cover {ι : Type} [Finite ι] {Z : ι → Set G} {Y : ι → Set (Pt (m + 1))} (x : ∀ i, s.Fixes (· ∈ Y i))
    (l : ∀ i, Low (Φ.slice (L'.cut s.2 Z' • L'.read s q)) (Z i) (Y i) t) :
    ∀ᶠ p in R.shadow W, ∀ z, (∀ k ∈ W, ∃ i, k ∈ Z i ∧ z ∈ Y i) → ∀ u, ‖R.tap p z (q p.1 · u)‖ ≤ (ℓ : ℝ) ^ (-(t * σ.N p.1)) := by
  have this (I : Set ι) (c : W ⊆ ⋃ i ∈ I, Z i) := R.eventually (Y := {z | ∀ i ∈ I, z ∈ Y i}) h (fun _ _ _ e => forall_congr fun i => congrArg (_ → ·) (x i e))
    ((Low.biUnion I.toFinite fun i m => (l i).of_le (V := {z | ∀ i ∈ I, z ∈ Y i}) .rfl (fun _ k => k i m) le_rfl).of_le c .rfl le_rfl)
  exact (eventually_all.2 fun I => eventually_imp_distrib_left.2 (this I)).mono fun p H z c =>
    H {i | z ∈ Y i} (fun k m => let ⟨i, a, b⟩ := c k m; mem_biUnion b a) z fun _ => id

theorem low (n : MeasurableSet Z) (H : ∀ᶠ p in R.shadow Z, ∀ z ∈ Y, ∀ u, ‖R.tap p z (q p.1 · u)‖ ≤ (ℓ : ℝ) ^ (-(t * σ.N p.1))) :
    Low (Φ.slice (L'.cut s.2 Z' • L'.read s q)) Z Y t := low_of_test R.level n fun c C => by
  obtain ⟨⟨I, U⟩, ⟨fin, u⟩, H⟩ := (((hasBasis_iInf_principal_finite _).inf ((basis_sets _).comap _)).inf_principal _).eventually_iff.1 H
  have : Fintype I := fin.fintype
  obtain ⟨x, int, E⟩ := R.out Z
  have d : Disjoint L.chart.sites L'.chart.sites := Finset.disjoint_coe.1 (Φ.disjoint.mono (subset_union_right.trans Φ.left.1) (subset_union_right.trans Φ.right.1))
  replace E {q q'} (a : IsTest s q) (b : IsTest s q') := (E q q' a b).trans (Fintype.sum_congr _ _ fun k =>
    congrArg (· * x k) (SteinbergRankThree.ordOp_kronecker (K := K) _ _ d (ordinary_test a (R.left k)) (ordinary_test b (R.right k))).symm)
  obtain ⟨F, G⟩ := And.intro (eventually_all.2 fun k => row_bdd (R.left k)) (eventually_all.2 fun k => row_bdd (R.right k))
  choose p P N using fun j : I => exists_testOn (f := fun i (u : R.α × _) => R.f u.1 i u.2) (F.mono fun _ m u => (m u.1 u.2).2) s j.1.1.1
  have X (j k) : TestOn s j.1.1.1 fun i f u => p j i f (k, u) := ⟨isTest_comp (P j).1 _, (P j).le.mono fun _ h f l _ => h f l _⟩
  rw [E C.1 h]
  refine deep_integral (𝕜 := s.1) (C := ℓ) (t := fun j : I × R.α => j.1.1.1.2.2) _ int
    (fun j k => (ordinary_test (X j.1 j.2).1 (R.left k)).kronecker (ordinary_test j.1.1.2.2.1 (R.right k)))
    (fun j => ((isTest_cut_smul_read (X j.1 j.2).1 j.1.1.2.1 R.level n Φ.left.1 (X _ _).le).deep j.1.1.2.2.2).of_eq (E (X _ _).1 j.1.1.2.2.1)) ?_
  filter_upwards [F, G, eventually_all.2 N, eventually_all.2 fun j => (P j).mem.and j.1.2.2.1.mem, C.formOn, h.mem, u] with i F G N P r r' u
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply]
  refine ⟨fun k u v => ⟨mul_mem ((r u.1).mem _ (F k v.1)) (r' _ (G k v.2) _), fun j => mul_mem ((P _).1 _ (F k v.1) _) ((P _).2 _ (G k v.2) _)⟩, fun v k l w => ?_⟩
  obtain ⟨b, e⟩ := (r w.1).sum (fun y : R.α × L.Idx i × L'.Idx i => F y.1 y.2.1) fun y => mul_mem (r' _ (G y.1 y.2.2) w.2) (k y).1
  simp only [mul_rotate (c ..), ← e]
  refine (r w.1).norm_le b (p_rpow_pos _) fun z m => le_of_eq_of_le (congrArg _ ?_) (H (x := ⟨i, v⟩) ⟨⟨mem_iInter₂.2 fun j m z o w => ?_, u⟩, (k · |>.2)⟩ z m w.2)
  · rw [Finset.sum_apply]; exact Fintype.sum_congr _ _ fun _ => by dsimp; ring
  obtain ⟨c, c₁, e⟩ := N ⟨j, m⟩ z o
  refine le_of_eq_of_le (congrArg _ ?_) (Local.sum_le (s := .univ) (p_rpow_pos _).le fun y _ => (norm_mul_le_of_le (c₁ y) (l (⟨j, m⟩, y.1) (y.2, w))).trans_eq (one_mul _))
  simp only [Prod.forall] at e; simp only [tap, e, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; congr! 2; ring

end Rows
end SteinbergForms.Filling.Cells
