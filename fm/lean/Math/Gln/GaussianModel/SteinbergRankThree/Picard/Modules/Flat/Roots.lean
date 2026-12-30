import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.TestSheaves

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {R T : ℕ → Frame Ω G P} {β γ : ℕ → Profile G} (s : IsStem 𝓕 R γ) {Y : ℕ → Sys Ω} {p : ℕ → Sys Ω × ℝ} {Q : ℕ → Set Site}

variable (𝓕 p) in
abbrev weight (n : ℕ) : ℝ := (p n).2 * 𝓕.unit n ^ 2

theorem eventually_filled {κ} {N A : ℕ → Ω.Sub Unit} (s : 𝓕.Sized κ N A) (y : 𝓕.Over Y) : ∀ᶠ p in 𝓕.bases, ∀ {Q} {g : Copy v.variety}, g.Off Q →
    (∀ n, On (Q n) (N n) ∧ On (Q n) (A n)) → (∀ᶠ n in 𝓕.𝒰, g.sys n = (p n).1 * Y n) →
      𝓕.Filled (κ * g.rank) (weight 𝓕 p) (N ⊓ g.source) (A ⊔ g.kernel) := by
  obtain z | x := s.zero_or_over
  · refine .of_forall fun p Q g o a _ => .inl fun ε e => (s.little_iff_portion.2 z ε e).mono fun n l => ?_
    refine (excess_inf_sup_of_on_compl₂ (a n).1 (a n).2 (On.compl (g.on_source n) (o.disjoint n)) (On.compl (g.on_kernel n) (o.disjoint n))).trans_le ?_
    exact (mul_le_mul_of_nonneg_right l (o.pos n).le).trans_eq (mul_assoc ..)
  filter_upwards [𝓕.bases_isBase, (x.mul y).eventually_bases_stabilisesHulls] with p b l Q g o a e
  exact .inr ⟨p, _, b, x.mul y, l, e.mono fun n e => ⟨(sys_mul_of_disjoint (o.disjoint n) (a n).1 (a n).2 (g.on_source n) (g.on_kernel n)).symm.trans
    ((congrArg _ e).trans (mul_left_comm ..)), rfl⟩⟩

variable (Y p) in
structure Rooted where
  copy : Copy v.variety
  null : ℕ → Ω.Sub Unit
  pos (n) : 0 < weight 𝓕 p n
  off : copy.Off s.copy.sites
  sys_eq : ∀ᶠ n in 𝓕.𝒰, copy.sys n = (p n).1 * Y n
  mild : 𝓕.Mild copy.sys
  equivalent : 𝓕.Equivalent copy.sys Y
  le (n) : null n ≤ (s.copy.mul copy).source n
  on_null (n) : On ((s.copy.mul copy).sites n) (null n)
  filled : 𝓕.Filled (s.copy.rank * copy.rank) (weight 𝓕 p) (s.copy.mul copy).source (s.copy.mul copy).kernel
  relations : 𝓕.Relations (s.copy.rank * copy.rank) (weight 𝓕 p) (s.copy.mul copy).source (s.copy.mul copy).kernel null

theorem IsStem.eventually_rooted (y : 𝓕.Mild Y) : ∀ᶠ p in 𝓕.bases, (∀ n, 0 < (p n).2) → ∀ g : Copy v.variety, g.Off s.copy.sites →
    (∀ᶠ n in 𝓕.𝒰, g.sys n = (p n).1 * Y n) → ∃ r : Rooted s Y p, r.copy = g := by
  filter_upwards [eventually_filled s.tempered.toSized y.over, 𝓕.bases_isBase] with p f b z g o e
  replace f := f o (fun n => ⟨s.copy.on_source n, s.copy.on_kernel n⟩) e
  have w (n) : 0 < weight 𝓕 p n := mul_pos (z n) (pow_pos (𝓕.unit_pos n) 2)
  have q := b.null.equivalent_mul y.over
  have k : ∀ᶠ n in 𝓕.𝒰, Y n * (p n).1 = g.sys n := e.mono fun n e => (e.trans (mul_comm ..)).symm
  replace q : 𝓕.Equivalent g.sys Y := ⟨q.left.congr k, q.right, fun {Z Λ} m l =>
    (congrFun (𝓕.hull_congr (k.mono fun n e => congrArg (Z n * ·) e.symm)) Λ).trans (q.hull_eq m l)⟩
  have m := q.symm.mild y
  obtain ⟨Λ, r⟩ := (f.slow_relations (s.tempered.mul o m) w).exists
  have l (n) := mul_nonneg (w n).le (Λ n).cast_nonneg
  exact ⟨⟨g, _, w, o, e, m, q, fun n => (isMinimiser (Copy.const _ n) (l n) _).le,
    fun n => on_minimiser (l n) (Copy.on_source _ n) ((s.copy.mul g).on_kernel n), f, r⟩, rfl⟩

namespace Rooted

variable {s} (r : Rooted s Y p)

@[simps] def root (n : ℕ) : Root Ω G P :=
  ⟨R n, (s.copy.mul r.copy).source n, r.null n, (s.copy.mul r.copy).sites n, weight 𝓕 p n * (s.copy.rank n * r.copy.rank n)⟩

theorem tempered : 𝓕.Tempered (s.copy.rank * r.copy.rank) (s.copy.mul r.copy).source (s.copy.mul r.copy).kernel := s.tempered.mul r.off r.mild

theorem unit_pos (n) : 0 < (r.root n).unit := mul_pos (r.pos n) (r.tempered.pos n)

theorem size : ∃ C, ∀ᶠ n in 𝓕.𝒰, exc (r.root n).source (r.root n).null ≤ C * (r.root n).unit :=
  ⟨1 + _, (r.relations.corank 1 one_pos).mono fun _ h => (sub_le_iff_le_add.1 h).trans_eq (add_mul ..).symm⟩

theorem on_all (n) : On (r.root n).sites (r.root n).source ∧ On (r.root n).sites ((s.copy.mul r.copy).kernel n) ∧ On (r.root n).sites (r.null n) :=
  ⟨(s.copy.mul r.copy).on_source n, (s.copy.mul r.copy).on_kernel n, r.on_null n⟩

variable (T β) in
def Fills : Prop := 𝓕.Filled (s.copy.rank * (fun n => rk (T n).space) * r.copy.rank) (weight 𝓕 p)
  (fun n => (R n).D (T n) (β n) ⊓ r.copy.source n) (s.copy.mul r.copy).kernel

theorem _root_.SteinbergRankThree.Picard.Modules.Flat.constants_frame (m : ∀ n, T n ∈ v.frames) (d : ∀ n, Disjoint (Q n) (T n).sites) :
    𝓕.Constants (fun n => rk (T n).space) Q (fun n => (T n).space) ⊥ :=
  ⟨⟨fun n => (T n).rk_pos, fun n => v.const_space (m n), fun _ => Class.bot _, 1, by simp⟩, fun _ => Class.bot _,
    fun n => On.compl (T n).on_space (d n), fun _ => Class.bot _⟩

variable (s) in
theorem _root_.SteinbergRankThree.Picard.Modules.Flat.IsStem.eventually_fills (y : 𝓕.Over Y) (m : ∀ n, T n ∈ v.frames) (d : ∀ n, Disjoint (R n).sites (T n).sites)
    (f : ∀ n, S.Fits (R n) (β n) ∧ S.Fits (T n) (β n)) : ∀ᶠ p in 𝓕.bases, ∀ r : Rooted s Y p, (∀ n, Disjoint (T n).sites (r.copy.sites n)) →
      r.Fills T β := by
  have t := (s.tempered.const (constants_frame m d) fun n => ⟨s.copy.on_source n, s.copy.on_kernel n⟩).mono
    (fun n => v.const_D (s.mem n) (m n) (d n) (f n).1 (f n).2) fun n => Frame.D_le ..
  rw [sup_bot_eq] at t
  exact (eventually_filled t.toSized y).mono fun p h r d => h ⟨r.off.pos, fun n => (r.off.disjoint n).union_left (d n)⟩
    (fun n => ⟨Frame.on_D .., On.mono (s.copy.on_kernel n) Set.subset_union_left⟩) r.sys_eq

variable {h a : ℕ} (X : TestSheafData 𝓕 h R β) (o : r.copy.Off X.sites) (l : a ≤ h) (f : r.Fills (X.frame a) β)
include o l f

theorem tight_edge : 𝓕.Tight (s.copy.rank * r.copy.rank * X.κ) (weight 𝓕 p) ((X.sheaf s a).mul r.copy).low ((s.copy.mul r.copy).kernel ⊔ X.rel a)
    (r.null ⊔ X.rel a) := by
  have d (n) := (X.apart_mul s o n).symm.mono_right ((X.test n).sites_le a)
  have c := constants_frame (𝓕 := 𝓕) (fun n => (X.test n).mem a) d
  have le (n) := le_inf_iff.1 ((R n).D_le (X.frame a n) (β n))
  have t := (r.tempered.const c fun n => (r.on_all n).imp_right And.left).mono (N' := fun n => (R n).D (X.frame a n) (β n) ⊓ r.copy.source n)
    (fun n => Class.inf _ (v.const_D (s.mem n) (Test.mem ..) ((d n).mono_left Set.subset_union_left) (X.fits n) (X.fits_test n l)) (r.copy.const n))
    fun n => le_inf (inf_le_inf_right _ (le n).1) (inf_le_of_left_le (le n).2)
  rw [sup_bot_eq] at t; rw [Fills, mul_right_comm] at f
  have x := f.tight t (.of_forall r.pos) r.relations.const fun ε e => (r.relations.null ε e).mono fun n k => by
    have := c.excess_inf_sup_apply_eq_mul (N := r.null) (fun n => (r.on_all n).2.symm) n
    simp only [sup_bot_eq, Pi.inf_apply, Pi.bot_apply, excess_bot₂] at this k ⊢
    have _ := (X.frame a n).rk_pos
    grw [inf_le_left (b := r.copy.source n), (le n).2, inf_comm, this, ← inf_eq_right.2 (r.le n), k, mul_assoc]; rfl
  have z (n) := ((X.apart_mul s o n).symm.mono_right (Set.sdiff_subset (t := (X.frame a n).sites))).union_left Set.disjoint_sdiff_right
  have q : 𝓕.Constants (X.κ / fun n => rk (X.frame a n).space) (fun n => (r.root n).sites ∪ (X.frame a n).sites) (X.coef a) (X.rel a) :=
    ⟨⟨fun n => div_pos (X.pos n) (Frame.rk_pos _), X.const_coef a, fun n => v.const_le (Test.const_rel ..), (X.size l).imp fun C k => k.mono fun n k => by
      simpa [X.excess_coef_eq_excess_test_coef, ← mul_div_assoc, le_div_iff₀' (X.frame a n).rk_pos] using k⟩, fun n => Test.const_rel .., fun n => On.compl (X.on_coef a n) (z n),
      fun n => On.compl (Test.on_rel ..) (z n)⟩
  have on (n) := And.intro (Class.inf (On ((r.root n).sites ∪ (X.frame a n).sites))
    (On.mono ((R n).on_D _ (β n)) (Set.union_subset_union_left _ Set.subset_union_left)) (On.mono (r.copy.on_source n) fun _ m => .inl (.inr m)))
    ((r.on_all n).2.imp (On.mono · (Set.subset_union_left (t := (X.frame a n).sites))) (On.mono · (Set.subset_union_left (t := (X.frame a n).sites))))
  convert (x.const r.pos t.toSized q on).congr (q.sized t.toSized fun n => (on n).imp_right And.left).1 (N' := ((X.sheaf s a).mul r.copy).low)
    fun n => ⟨q.const n, le_sup_right, ?_⟩ using 1
  · ext n; have := (X.frame a n).rk_pos; simp only [Pi.mul_apply, Pi.div_apply]; field_simp
  have e : ((X.sheaf s a).mul r.copy).low n = (R n).space ⊓ ((X.frame a n).space ⊓ X.coef a n) ⊓ r.copy.source n ⊓ (X.rel a n ⊔ X.edge a n) := rfl
  have i {Z : Ω.Sub Unit} (z : On (X.sites n) Z) := On.indep z (r.copy.on_source n) (o.disjoint n)
  have ⟨_, _⟩ := le n
  rw [X.edge_eq l] at e
  generalize ((X.sheaf s a).mul r.copy).low n = W at e
  have k : W ≤ ⊥ ⊔ X.rel a n ⊔ (R n).D (X.frame a n) (β n) ⊓ X.coef a n := by rw [bot_sup_eq, ← sup_inf_assoc_of_le _ le_sup_right]; order
  have := le_sup_inf_of_indep k (by order) bot_le (i (On.mono (X.on_rel a n) Set.subset_union_left)) <| i <| Class.inf _
    (On.mono (Frame.on_D ..) fun _ m => (m.imp_right (Test.sites_le _ _ ·)).symm) (On.mono (X.on_coef a n) fun _ m => .inl m.1)
  simp only [Pi.inf_apply]; constructor <;> order

theorem realised : ((X.sheaf s a).mul r.copy).Realised 𝓕 (X.unit s * r.copy.rank) (weight 𝓕 p) (r.null ⊔ X.rel a) := by
  have c := X.constants l (X.apart_mul s o)
  have on (n) := (r.on_all n).imp_right And.left
  refine ⟨.of_forall r.pos, (X.tempered s l).mul o r.mild, ?_, X.relations s o l r.on_null r.mild r.pos r.relations, ?_, ?_⟩ <;>
    rw [TestSheafData.mul_kernel, mul_right_comm]
  · exact X.mul_source s ▸ r.filled.const r.tempered.toSized c on
  · rw [show ((X.sheaf s a).mul r.copy).top = (s.copy.mul r.copy).source ⊓ fun n => (X.test n).space a from
      funext fun _ => (inf_assoc ..).trans (inf_comm ..)]
    exact (r.filled.tight r.tempered (.of_forall r.pos) r.relations.const r.relations.null).const r.pos r.tempered.toSized
      ⟨⟨X.pos, fun n => Test.const_space .., c.kernel, c.size.imp fun C k => k.mono fun n k => by
        grw [← k, Test.le, le_sup_left (a := (X.test n).coef a) (b := X.rel a n)]⟩, c.const,
        fun n => On.compl (Test.on_space ..) (X.apart_mul s o n).symm, c.on_kernel⟩ r.on_all
  · exact r.tight_edge X o l f

theorem gives : ((X.sheaf s a).mul r.copy).Gives 𝓕 (X.unit s * r.copy.rank) (weight 𝓕 p) (fun n => (X.test n).space a ⊓ (r.root n).source)
    fun n => X.rel a n ⊔ (r.root n).rootRelations (X.frame a n) (β n) :=
  X.gives s o l r.on_null (r.realised X o l f) (fun n => le_inf (r.le n) le_rfl) fun _ => inf_le_right

end Rooted

end

end SteinbergRankThree.Picard.Modules.Flat
