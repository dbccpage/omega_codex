import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.Heights.ValuesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Heights.Huge
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Set
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {u : MainLog} {Λ θ η μ : ℝ}
  {X X' : Sys (Fun E)} {Y Y' M M' : Samp ℋ.K ℋ.Q.P} {v : Weight ℋ.Q.P} {T : Set Site} {N N' : Space ℋ.K ℋ.Q.P}

@[simp] theorem w_mem : ℋ.Q.w ∈ ℋ.means := .inl rfl
@[simp] theorem γ_mem : ℋ.γ ∈ ℋ.means := .inr rfl

theorem generic_of_mem (h : v ∈ ℋ.means) (u) : (ℋ.sample u).IsGeneric v := by obtain rfl | rfl := h; exacts [ℋ.generic_points u, ℋ.generic_gauss u]

theorem isMean_of_mem (h : v ∈ ℋ.means) : v.IsMean := (generic_of_mem h 0).isMean

section
variable {ι : Type} [Finite ι] {A : (Fun E).Sub ι} {B : ℋ.Q.P → ℋ.K.Sub ι} (b : ℋ.Values u A B) (h : v ∈ ℋ.means)
include b h

theorem Values.of_mem : (ℋ.sample u).Values v (Fun.map (ℋ.emb u) A) B := by obtain rfl | rfl := h; exacts [b.points, b.gauss]

theorem Values.share_emb (J) : v.share B (ℋ.emb u J) = exc (Fun.const E J) A := by
  exact ((generic_of_mem h u).mean_excess₂ ((Values.const J).of_mem h) (b.of_mem h)).trans (Emb.excess_hom_eq ..)

end

theorem Values.reduces {A B} (b : ℋ.Values u A B) (N) : ℋ.Reduces u (sys (Fun.const E N) A) (sampledSystem₂ (ℋ.emb u N) B) := ⟨N, A, B, b, rfl, rfl⟩

theorem reduces_iff {N A} : ℋ.Reduces u (sys (Fun.const E N) A) Y ↔ ∃ B, ℋ.Values u A B ∧ sampledSystem₂ (ℋ.emb u N) B = Y := by
  refine ⟨?_, fun ⟨B, b, e⟩ => e ▸ b.reduces N⟩
  rintro ⟨N', A', B, b, e, rfl⟩
  obtain ⟨g, k, rfl⟩ := sys_eq_iff.1 e
  obtain rfl : perm g N' = N := dist_eq_zero.1 (by rw [← (Fun.const E).dist_eq]; simpa using k)
  have := b.hasLim
  exact ⟨_, b.perm g, by simp⟩

namespace Reduces

theorem exists_off (h : ℋ.Reduces u X Y) (c : T.Countable) : ∃ (N A B : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U N ∧ On U A ∧ (∀ z, On U (B z)) ∧
    ℋ.Values u A B ∧ sys (Fun.const E N) A = X ∧ sampledSystem₂ (ℋ.emb u N) B = Y := by
  obtain ⟨N, A, B, b, rfl, rfl⟩ := h
  have := b.hasLim
  obtain ⟨U, k, o⟩ := b.hasLim.out
  obtain ⟨V, k', n, a⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
  obtain ⟨g, d⟩ := Site.exists_disjoint (k.union k') c
  exact ⟨_, _, _, _, (k.union k').image g, d, On.image (On.inr n) g, On.image (On.inr a) g, fun z => On.image (On.inl (o z)) g, b.perm g, by simp, by simp⟩

protected theorem one : ℋ.Reduces u 1 1 := by simpa [Sys.one_def, Samp.one_def] using (Values.bot (ℋ := ℋ) (u := u)).reduces ⊤

protected theorem mul (h : ℋ.Reduces u X Y) (k : ℋ.Reduces u X' Y') : ℋ.Reduces u (X * X') (Y * Y') := by
  obtain ⟨N, A, B, U, c, -, n, a, o, b, rfl, rfl⟩ := h.exists_off countable_empty
  obtain ⟨N', A', B', U', -, d, n', a', o', b', rfl, rfl⟩ := k.exists_off c
  have := b.hasLim; have := b'.hasLim
  rw [sys_mul_of_disjoint d (by simpa) a (by simpa) a', sampled_mul_of_disjoint d (by simpa) o (by simpa) o']
  simpa using (b.sup b').reduces (N ⊓ N')

protected theorem pow (h : ℋ.Reduces u X Y) : ∀ n : ℕ, ℋ.Reduces u (X ^ n) (Y ^ n)
  | 0 => .one
  | n + 1 => (h.pow n).mul h

theorem close (h : ℋ.Reduces u X Y) (k : ℋ.Reduces u X Y') (m : v ∈ ℋ.means := by simp) : Y.Close v Y' := by
  obtain ⟨N, A, B, b, rfl, rfl⟩ := h
  obtain ⟨C, c, rfl⟩ := reduces_iff.1 k
  exact ⟨_, B, C, b.hasLim, c.hasLim, rfl, rfl, ((generic_of_mem m u).values_iff (c.of_mem m)).1 (b.of_mem m)⟩

theorem isLattice (h : ℋ.Reduces u X Y) : ℋ.IsLattice u X Y := ⟨Y, h, .refl Y⟩

end Reduces

variable (ℋ u) in
theorem reduces_plain (s) : ℋ.Reduces u (prod S j s) (ℋ.plain u s) := by
  induction s using Multiset.induction with
  | empty => exact .one
  | cons m s h => simpa [plain, Sample.member] using ((Values.member m).reduces ⊤).mul h

@[simp] theorem plain_add (s t) : ℋ.plain u (s + t) = ℋ.plain u s * ℋ.plain u t := Sample.plain_add _

variable (ℋ u) in
theorem isLattice_plain (s) : ℋ.IsLattice u (prod S j s) (ℋ.plain u s) := (ℋ.reduces_plain u s).isLattice

namespace IsLattice

protected theorem one : ℋ.IsLattice u 1 1 := Reduces.one.isLattice

protected theorem mul : ℋ.IsLattice u X M → ℋ.IsLattice u X' M' → ℋ.IsLattice u (X * X') (M * M')
  | ⟨_, e, i⟩, ⟨_, e', i'⟩ => ⟨_, e.mul e', i.mul i'⟩

variable (l : ℋ.IsLattice u X M)
include l

theorem iso (i : M.Iso M') : ℋ.IsLattice u X M' := l.imp fun _ h => ⟨h.1, h.2.trans i⟩

theorem of_mem (h : v ∈ ℋ.means) : (ℋ.sample u).IsLattice v ((Fun.map (ℋ.emb u)).sysMap X) M := by
  obtain ⟨_, ⟨N, A, B, b, rfl, rfl⟩, i⟩ := l
  exact ⟨_, ⟨ℋ.emb u N, _, B, b.hasLim, b.of_mem h, by simp, rfl⟩, i⟩

theorem hasRank (h : v ∈ ℋ.means) : M.HasRank v X.rank := by simpa using (l.of_mem h).hasRank (generic_of_mem h u)

theorem mean_rank (h : v ∈ ℋ.means) : v M.rank = X.rank := by simpa using (l.of_mem h).mean_rank (generic_of_mem h u)

theorem balancedAt (b : Y.BalancedAt v θ η μ) (h : v ∈ ℋ.means := by simp) (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity) :
    (Y * M).BalancedAt v θ η μ := b.mul (l.hasRank h) p q X.rank_nonneg

end IsLattice

namespace Holds

protected theorem one : ℋ.Holds u 1 1 := ⟨.one, .one⟩

variable (n : ℋ.Holds u X N)
include n

protected theorem mul (k : ℋ.Holds u X' N') (d : Disjoint N.sites N'.sites) : ℋ.Holds u (X * X') (N * N') :=
  ⟨n.valid.mul k.valid d, Space.toSample_mul n.valid k.valid d ▸ n.lattice.mul k.lattice⟩

theorem rank_eq : N.rank = X.rank := by simpa [n.valid.rank_toSample] using n.lattice.mean_rank w_mem

theorem share_eq (h : v ∈ ℋ.means) {R} (l : R ≤ N.source) : v.share N.kernel R = ℋ.Q.w.share N.kernel R := by
  have := n.valid.hasLim
  obtain ⟨_, ⟨C, A, B, b, rfl, rfl⟩, i⟩ := n.lattice
  have := b.hasLim
  obtain ⟨N', Φ, φ, e⟩ := Samp.iso_iff.1 i.symm
  obtain ⟨g, e, e'⟩ := sample_eq_iff.1 e
  have l' : Φ.relImage R ≤ N' := φ.relImage_le
  have key {v} (h : v ∈ ℋ.means) : v.share N.kernel R = exc (Fun.const _ (perm g (Φ.relImage R))) (Fun.map (ℋ.emb u) A) := by
    rw [← v.share_relImage φ l, ← (generic_of_mem h u).share_eq (b.of_mem h), ← v.share_inf_kernel l', ← v.share_emb (perm g),
      ← v.share_inf_kernel (e ▸ (perm g).mono l') B]
    simp only [e']
  rw [key h, key w_mem]

end Holds

variable [Complete E] [IsRich E]

theorem IsLattice.hull_le (l : ℋ.IsLattice u X M) (h : v ∈ ℋ.means) (r : 0 < X.rank) (p : 0 ≤ Λ := by positivity) :
    M.hull v Λ ≤ X.hull (surface S j).const Λ * X.rank := by
  obtain ⟨_, ⟨N, A, B, b, rfl, rfl⟩, i⟩ := l
  have := b.hasLim
  rw [Sys.rank_sys] at r
  rw [← i.hull_eq v p, Samp.hull_sampled (A := B) (w := v) (N := ℋ.emb u N) (l := p), Sys.hull_sys, Sys.rank_sys, div_mul_cancel₀ _ r.ne', surface_const]
  have : Nonempty {J : (Fun E).Sub Unit // (Fun.const E).range J} := ⟨⊤, Class.top _⟩
  refine le_ciInf ?_
  rintro ⟨_, J, -, rfl⟩
  simpa [b.share_emb h] using v.hull_le Λ (ℋ.emb u N) B (ℋ.emb u J)

theorem Holds.exists_relations (n : ℋ.Holds u X N) (Λ : ℝ) (p : 0 ≤ Λ := by positivity) :
    ∃ R ≤ N.source, On N.sites R ∧ ∀ v ∈ ℋ.means, exc N.source R + Λ * v.share N.kernel R ≤ X.hull (surface S j).const Λ * N.rank := by
  have := n.valid.hasLim
  have k := ℋ.Q.w.isMinimiser Λ N.source N.kernel
  refine ⟨_, k.le, ℋ.Q.w.on_minimiser Λ n.valid.source_on n.valid.kernel_on, fun v h => ?_⟩
  rw [n.share_eq h k.le, k.eq, ← Samp.hull_sampled (A := N.kernel) (w := ℋ.Q.w) (N := N.source) (l := p), n.rank_eq]
  exact n.lattice.hull_le w_mem (n.rank_eq ▸ n.valid.rank_pos)

variable (x : X.Over (surface S j).const (surface S j).field)
include x

theorem Reduces.exists_exact (h : ℋ.Reduces u X Y) : ∃ (N A B : _) (_ : HasLim A) (_ : HasLim B), sampledSystem₂ N A = Y ∧ ℋ.Reduces u X (sampledSystem₂ N B) ∧
    (∀ z, (sampledSystem₂ N B).rank z = X.rank) ∧ ∀ v ∈ ℋ.means, (v fun z => dist (B z) (A z)) = 0 := by
  obtain ⟨N, A, C, c, rfl, rfl⟩ := h
  have := c.hasLim
  obtain ⟨B, b, r⟩ := ℋ.exists_values_le u ((surface S j).field.inf (const_mem_field S j N) (Sys.over_sys.1 x).2.1) inf_le_left
  have := b.hasLim
  obtain ⟨T, t, n, o⟩ := exists_common_sites (ℋ.emb u N) C
  obtain ⟨f, i, new⟩ := Site.exists_new ℕ t
  have compl (z) : ∃ D, On (T ∪ .range f) D ∧ ℋ.emb u N ⊓ D = ⊥ ∧ ℋ.emb u N ⊓ C z ⊔ D = C z := by
    obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (k := ⊤) (X := ℋ.emb u N ⊓ C z) auxiliaryOperator_top
    obtain ⟨g, fix, into⟩ := exists_perm_into (U := .range f) t (infinite_of_injective_forall_mem i fun n => ⟨⟨n, rfl⟩, new n⟩) D
    have p := congrArg (perm g ·) d.inf_eq_bot; have q := congrArg (perm g ·) d.sup_eq_top
    simp only [Hom.map_inf, Hom.map_sup, On.fixed n fix, On.fixed (o z) fix] at p q
    exact ⟨perm g D ⊓ C z, Class.inf _ into (On.inl (o z)), by rw [inf_comm _ (C z), ← inf_assoc, p]; simp,
      by rw [← sup_inf_assoc_of_le _ inf_le_right, q]; simp⟩
  choose D o p q using compl
  have := HasLim.of_on (t.union (countable_range f)) o
  have d {v} (h : v ∈ ℋ.means) : (v fun z => dist (B z ⊔ D z) (C z)) = 0 := by
    refine le_antisymm (le_of_le_of_eq (v.mono fun z => ?_) (((generic_of_mem h u).mean_dist (b.of_mem h) (((Values.const N).inf c).of_mem h)).trans
      (dist_self _))) (v.nonneg fun _ => dist_nonneg)
    simpa only [q, dist_self, add_zero] using dist_sup_sup (B z) (D z) (ℋ.emb u N ⊓ C z) (D z)
  have k {v} (h : v ∈ ℋ.means) := ((generic_of_mem h u).values_iff (c.of_mem h)).2 (d h)
  refine ⟨_, C, _, inferInstance, inferInstance, rfl, Values.reduces ⟨inferInstance, k w_mem, k γ_mem⟩ N, fun z => ?_, @d⟩
  rw [Samp.rank_sampledSystem, Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm (ℋ.emb u N), sup_inf_assoc_of_le _ (r z).1, inf_comm _ (ℋ.emb u N), p, sup_bot_eq, (r z).2,
    (Fun.const E).rk_eq, (ℋ.emb u).rk_eq]

theorem Reduces.exists_holds (h : ℋ.Reduces u X Y) (c : T.Countable) :
    ∃ N, ℋ.Holds u X N ∧ Disjoint T N.sites ∧ ℋ.Reduces u X N.toSample₂ ∧ ∀ v ∈ ℋ.means, Y.Close v N.toSample₂ := by
  obtain ⟨C, A, B, a, b, rfl, h, r, k⟩ := h.exists_exact x
  obtain ⟨N, n, d, -, e⟩ := Space.exists_off r x.pos c
  exact ⟨N, ⟨n, e ▸ h.isLattice⟩, d, e ▸ h, fun v m => .symm ⟨C, B, A, b, a, e.symm, rfl, k v m⟩⟩

theorem IsLattice.exists_holds (l : ℋ.IsLattice u X M) (c : T.Countable) : ∃ N, ℋ.Holds u X N ∧ Disjoint T N.sites ∧ ∀ v ∈ ℋ.means, M.Close v N.toSample₂ := by
  obtain ⟨Y, h, i⟩ := l
  obtain ⟨C, A, B, _, _, rfl, h, r, k⟩ := h.exists_exact x
  obtain ⟨C', Φ, φ, rfl⟩ := Samp.iso_iff.1 i
  have i := Samp.iso_sampled_relImage φ B
  obtain ⟨N, n, d, -, e⟩ := Space.exists_off (fun z => (congrFun i.rank_eq z).symm.trans (r z)) x.pos c
  refine ⟨N, ⟨n, _, h, e ▸ i⟩, d, fun v m => .symm ⟨_, _, _, inferInstance, inferInstance, e.symm, rfl, ?_⟩⟩
  exact le_antisymm (le_of_le_of_eq (v.mono fun z => by simpa using dist_relImage Φ Φ (B z) (A z)) (k v m)) (v.nonneg fun _ => dist_nonneg)

variable (ℋ u) in
theorem exists_reduces : ∃ Y, ℋ.Reduces u X Y := by
  obtain ⟨_, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x
  rw [surface_const] at n
  obtain ⟨N, -, rfl⟩ := n
  exact (ℋ.exists_values u a).elim fun _ b => ⟨_, b.1.reduces N⟩

variable (ℋ u) in
theorem exists_holds (c : T.Countable) : ∃ N, ℋ.Holds u X N ∧ Disjoint T N.sites ∧ ℋ.Reduces u X N.toSample₂ :=
  (ℋ.exists_reduces u x).elim fun _ h => (h.exists_holds x c).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end RankTwoForms.Heights.Huge
