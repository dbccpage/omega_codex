import Gln.GaussianModel.RankTwo.Points.Values.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Embedding
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin K) {ι : Type} [Finite ι] {α : Type*} {Λ : ℝ}

theorem sysOver_eq (X : Sys Ω) : sysOver S f X = (fnEmb S f).sysMap X := rfl

@[simp] theorem sysOver_sys (N A : Ω.Sub Unit) : sysOver S f (sys N A) = sys (fnOver S f N) (fnOver S f A) := (fnEmb S f).sysMap_sys N A
@[simp] theorem sysOver_one : sysOver S f 1 = 1 := (fnEmb S f).sysMap.map_one
@[simp] theorem sysOver_mul (X Y : Sys Ω) : sysOver S f (X * Y) = sysOver S f X * sysOver S f Y := (fnEmb S f).sysMap.map_mul X Y
@[simp] theorem sysOver_pow (X : Sys Ω) (n : ℕ) : sysOver S f (X ^ n) = sysOver S f X ^ n := (fnEmb S f).sysMap.map_pow X n
@[simp] theorem sysOver_prod (s : Finset α) (X : α → Sys Ω) : sysOver S f (∏ a ∈ s, X a) = ∏ a ∈ s, sysOver S f (X a) := map_prod (fnEmb S f).sysMap X s
@[simp] theorem rank_sysOver (X : Sys Ω) : (sysOver S f X).rank = X.rank := (fnEmb S f).rank_sysMap
@[simp] theorem size_sysOver (X : Sys Ω) : (sysOver S f X).size = X.size := (fnEmb S f).size_sysMap

theorem hull_eq_rawHull [Complete K] {P : Type} {w : Weight P} {A : P → K.Sub ι} {X} (h : ∀ J, w.share A J = exc (Fun.const K J) X) (Λ N) :
    w.hull Λ N A = rawHull (Fun.const K).range Λ (Fun.const K N) X :=
  Function.Surjective.iInf_congr (fun J => ⟨Fun.const K J, J, trivial, rfl⟩) (fun ⟨_, J, _, e⟩ => ⟨J, Subtype.ext e⟩) fun J => by
    rw [h, (Fun.const K).excess_hom_eq]

theorem share_ultrafilterLimitMean (A : ℕ → K.Sub ι) (J) : (ultrafilterLimitMean (hyperfilter ℕ)).share A J = exc (Fun.const K J) (ulim _ A) :=
  ultrafilterLimitMean_eq (tendsto_exc_ultralimit _ (fun _ => J) A)

variable [ValuedField K]

theorem rawHull_fnOver {N : Ω.Sub ι} (n : S.const N) (X) (l : 0 ≤ Λ := by positivity) :
    rawHull (Fun.const K).range Λ (fnOver S f N) (fnOver S f X) = rawHull S.const Λ N X := by
  obtain ⟨A, _, e⟩ := exists_ultralimit_eq (S.toFun X)
  have := S.toSurf.rawHull (N := N) (A := X) n trivial l
  rw [S.surf.const_eq] at this
  refine Eq.trans ?_ this
  change rawHull _ _ _ (Fun.map f (S.toFun X)) = rawHull _ _ (S.toFun N) (S.toFun X)
  rw [fnOver_const S f n, S.toFun_const n, ← e, ← hull_eq_rawHull (share_ultrafilterLimitMean A), ← Weight.hull_emb _ f, hull_eq_rawHull (share_ultrafilterLimitMean _)]; simp

theorem hull_sysOver {X : Sys Ω} (x : X.Over S.const ⊤) (l : 0 ≤ Λ := by positivity) : (sysOver S f X).hull (Fun.const K).range Λ = X.hull S.const Λ := by
  rw [sysOver, Sys.hull_sys, rawHull_fnOver S f x.source _]; exact congrArg _ ((fnEmb S f).excess_hom_eq ..)

theorem over_sysOver {X : Sys Ω} (x : X.Over S.const ⊤) : (sysOver S f X).Over (Fun.const K).range (fnField S f) :=
  Sys.over_sys.2 ⟨⟨_, trivial, (fnOver_const S f x.source).symm⟩, fnOver_mem S f _, x.pos.trans_eq ((fnEmb S f).excess_hom_eq ..).symm⟩

namespace Sample
variable {S f} (Q : Sample S f) (w : Weight Q.P) {s t : Multiset Member} {m : Member} {n : ℕ} {z : Q.P}

section
omit [ValuedField K]

@[simp] theorem plain_zero : Q.plain 0 = 1 := rfl
@[simp] theorem plain_cons : Q.plain (m ::ₘ s) = Q.member m * Q.plain s := by simp [plain]
@[simp] theorem plain_singleton : Q.plain {m} = Q.member m := by simp [plain]
@[simp] theorem plain_add : Q.plain (s + t) = Q.plain s * Q.plain t := by simp [plain]
@[simp] theorem plain_replicate : Q.plain (.replicate n m) = Q.member m ^ n := by simp [plain]
@[simp] theorem plain_nsmul : Q.plain (n • s) = Q.plain s ^ n := by simp [plain, Multiset.map_nsmul, Multiset.prod_nsmul]
@[simp] theorem size_member : (Q.member m).size = 1 := by simp [member]
@[simp] theorem rank_member : (Q.member m).rank z = 1 / 2 := by norm_num [member, exc, Q.rk_value]
@[simp] theorem size_plain : (Q.plain s).size = 1 := by induction s using Multiset.induction <;> simp [*]
@[simp] theorem rank_plain : (Q.plain s).rank z = (1 / 2) ^ s.card := by induction s using Multiset.induction <;> simp [*, pow_succ']

end

variable {Q w} {X X' : Sys (Fun K)} {Y Y' M M' : Samp K Q.P} {N : K.Sub Unit} {A : (Fun K).Sub Unit} {B : Q.P → K.Sub Unit}

theorem evaluates_sys (a : Q.Values w A B) (N) [HasLim B] : Q.Evaluates w (sys (Fun.const K N) A) (sampledSystem₂ N B) := ⟨N, A, B, ‹_›, a, rfl, rfl⟩

theorem evaluates_iff : Q.Evaluates w (sys (Fun.const K N) A) Y ↔ ∃ (B : _) (_ : HasLim B), Q.Values w A B ∧ sampledSystem₂ N B = Y := by
  refine ⟨?_, fun ⟨B, _, a, e⟩ => e ▸ evaluates_sys a N⟩
  rintro ⟨N', A', B, _, a, e, rfl⟩
  obtain ⟨g, n, rfl⟩ := sys_eq_iff.1 e
  obtain rfl : perm g N' = N := (Fun.const K).eq_iff.1 (by simpa using n)
  exact ⟨_, inferInstance, Tracks.copy a g, sampled_perm ..⟩

namespace Evaluates

theorem exists_off (e : Q.Evaluates w X Y) {T : Set Site} (c : T.Countable) : ∃ (N A B : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U N ∧ On U A ∧
    (∀ z, On U (B z)) ∧ Q.Values w A B ∧ sys (Fun.const K N) A = X ∧ sampledSystem₂ N B = Y := by
  obtain ⟨N, A, B, _, v, rfl, rfl⟩ := e
  obtain ⟨⟨U, u, n, b⟩, V, u', a⟩ := And.intro (exists_common_sites N B) (exists_on A)
  obtain ⟨g, d⟩ := Site.exists_disjoint (u.union u') c
  exact ⟨_, _, _, _, (u.union u').image g, d, On.image (On.inl n) g, On.image (On.inr a) g, fun z => On.image (On.inl (b z)) g, Tracks.copy v g, by simp, sampled_perm ..⟩

protected theorem one : Q.Evaluates w 1 1 := by simpa [Sys.one_def, Samp.one_def] using evaluates_sys (Q.values_bot w) ⊤

protected theorem mul (e : Q.Evaluates w X Y) (e' : Q.Evaluates w X' Y') : Q.Evaluates w (X * X') (Y * Y') := by
  obtain ⟨N, A, B, U, u, -, n, a, b, v, rfl, rfl⟩ := e.exists_off Set.countable_empty
  obtain ⟨N', A', B', U', u', d, n', a', b', v', rfl, rfl⟩ := e'.exists_off u
  have := HasLim.of_on u b; have := HasLim.of_on u' b'
  rw [sampled_mul_of_disjoint d n b n' b', sys_mul_of_disjoint d ((Fun.const K).on n) a ((Fun.const K).on n') a', ← Hom.map_inf]
  exact evaluates_sys (Tracks.sup v v') _

protected theorem prod {s : Finset α} {X : α → Sys (Fun K)} {Y : α → Samp K Q.P} (e : ∀ a ∈ s, Q.Evaluates w (X a) (Y a)) :
    Q.Evaluates w (∏ a ∈ s, X a) (∏ a ∈ s, Y a) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons a s _ ih => simp only [Finset.prod_cons, Finset.forall_mem_cons] at e ⊢; exact e.1.mul (ih e.2)

protected theorem pow (e : Q.Evaluates w X Y) (n : ℕ) : Q.Evaluates w (X ^ n) (Y ^ n) := by simpa using Evaluates.prod (s := .range n) fun _ _ => e

theorem exists_evaluates_isSub (e : Q.Evaluates w X Y) (s : X'.IsSub (Fun.const K).range X) : ∃ Y', Q.Evaluates w X' Y' ∧ Y'.IsSub Y := by
  obtain ⟨N, A, B, _, a, rfl, rfl⟩ := e
  obtain ⟨_, N', A', ⟨J, -, rfl⟩, l, rfl, e⟩ := s
  obtain ⟨g, n, rfl⟩ := sys_eq_iff.1 e
  exact ⟨sampledSystem₂ (perm g J) B, by simpa using evaluates_sys a (perm g J), Samp.isSub_sampled_of_le ((Fun.const K).le_iff.1 (by
    rw [← n, (Fun.const K).map_perm]; exact (perm g).mono l))⟩

theorem exists_sys_sub (e : Q.Evaluates w X Y) (s : Y'.IsSub Y) : ∃ X', Q.Evaluates w X' Y' ∧ X'.IsSub (Fun.const K).range X := by
  obtain ⟨N, A, B, _, a, rfl, rfl⟩ := e
  obtain ⟨J, l, rfl⟩ := Samp.isSub_iff.1 s
  exact ⟨_, evaluates_sys a J, _, _, _, ⟨J, trivial, rfl⟩, (Fun.const K).mono l, rfl, rfl⟩

theorem of_le {v : Weight Q.P} (e : Q.Evaluates w X Y) (l : v.ae ≤ w.ae) : Q.Evaluates v X Y :=
  let ⟨N, A, B, b, a, e⟩ := e; ⟨N, A, B, b, Tracks.of_le a l, e⟩

theorem size_eq (e : Q.Evaluates w X Y) : Y.size = X.size := by obtain ⟨N, A, B, _, a, rfl, rfl⟩ := e; simp

theorem hasRank (e : Q.Evaluates w X Y) (h : Q.IsGeneric w) : Y.HasRank w X.rank := by
  obtain ⟨N, A, B, _, a, rfl, rfl⟩ := e
  rw [Samp.hasRank_iff_tendsto, Sys.rank_sys]; exact (h.type.tendsto_excess (Q.values_const w N) a).congr fun z => (Samp.rank_sampledSystem ..).symm

theorem hull_eq_rawHull (e : Q.Evaluates w X Y) (h : Q.IsGeneric w) (l : 0 ≤ Λ := by positivity) :
    Y.hull w Λ = rawHull (Fun.const K).range Λ X.source X.kernel := by
  obtain ⟨N, A, B, _, a, rfl, rfl⟩ := e
  obtain ⟨g, p, q⟩ := Sys.exists_perm (Fun.const K N) A
  rw [p, q, unnormalisedHull_perm, Samp.hull_sampled .., Points.hull_eq_rawHull (h.share_eq a)]

end Evaluates

variable (Q w)

theorem evaluates_member (m) : Q.Evaluates w (sysOver S f (S.sys m)) (Q.member m) := by
  simpa [Members.sys, member, fnOver] using evaluates_sys (Q.values_member w m) ⊤

theorem evaluates_plain (s) : Q.Evaluates w (sysOver S f (S.prod s)) (Q.plain s) := by
  induction s using Multiset.induction with
  | empty => simpa using Evaluates.one
  | cons m s ih => simpa using (Q.evaluates_member w m).mul ih

variable {Q w}

theorem IsGeneric.exists_evaluates (h : Q.IsGeneric w) (x : X.Over (Fun.const K).range (fnField S f)) : ∃ Y, Q.Evaluates w X Y ∧ ∀ z, Y.rank z = X.rank := by
  obtain ⟨_, A, rfl⟩ := X.exists_rep
  obtain ⟨⟨N, -, rfl⟩, a, -⟩ := Sys.over_sys.1 x
  obtain ⟨B, _, b, r⟩ := h.exists_values_le ((fnField S f).inf (const_mem_fnField S f N) a) inf_le_left
  obtain ⟨C, _, c, -⟩ := h.exists_values a
  obtain ⟨T, t, n, o⟩ := exists_common_sites N C
  obtain ⟨u, i, new⟩ := Site.exists_new ℕ t
  have (z : Q.P) : ∃ D, On (T ∪ .range u) D ∧ D ≤ C z ∧ N ⊓ D = ⊥ ∧ N ⊓ C z ⊔ D = C z := by
    obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (k := ⊤) (X := N ⊓ C z) auxiliaryOperator_top
    obtain ⟨g, fix, into⟩ := exists_perm_into (U := .range u) t (Set.infinite_of_injective_forall_mem i fun n => ⟨⟨n, rfl⟩, new n⟩) D
    have p := congrArg (perm g ·) d.inf_eq_bot; have q := congrArg (perm g ·) d.sup_eq_top
    simp only [Hom.map_inf, Hom.map_sup, On.fixed n fix, On.fixed (o z) fix] at p q
    exact ⟨perm g D ⊓ C z, Class.inf _ into (On.inl (o z)), inf_le_right, by rw [inf_comm _ (C z), ← inf_assoc, p]; simp,
      by rw [← sup_inf_assoc_of_le _ inf_le_right, q]; simp⟩
  choose D o _ p q using this
  have := HasLim.of_on (t.union (Set.countable_range u)) o
  refine ⟨_, evaluates_sys (B := fun z => B z ⊔ D z) (Tracks.of_dist c ?_) N, fun z => ?_⟩
  · refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (dist_self (Fun.const K N ⊓ A) ▸ h.type.tendsto_dist b (Tracks.inf (Q.values_const w N) c))
    simpa only [q, dist_self, add_zero] using dist_sup_sup (B z) (D z) (N ⊓ C z) (D z)
  · rw [Samp.rank_sampledSystem, Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm N, sup_inf_assoc_of_le _ (r z).1, inf_comm _ N, p, sup_bot_eq, (r z).2, (Fun.const K).rk_eq]

theorem Evaluates.isLattice (e : Q.Evaluates w X Y) : Q.IsLattice w X Y := ⟨Y, e, .refl Y⟩

variable (Q w) in
theorem isLattice_plain (s) : Q.IsLattice w (sysOver S f (S.prod s)) (Q.plain s) := (Q.evaluates_plain w s).isLattice

theorem IsGeneric.exists_isLattice (h : Q.IsGeneric w) (x : X.Over (Fun.const K).range (fnField S f)) : ∃ M, Q.IsLattice w X M ∧ ∀ z, M.rank z = X.rank :=
  (h.exists_evaluates x).imp fun _ => .imp_left (·.isLattice)

namespace IsLattice

protected theorem one : Q.IsLattice w 1 1 := Evaluates.one.isLattice

protected theorem mul : Q.IsLattice w X M → Q.IsLattice w X' M' → Q.IsLattice w (X * X') (M * M')
  | ⟨_, e, i⟩, ⟨_, e', i'⟩ => ⟨_, e.mul e', i.mul i'⟩

protected theorem pow (l : Q.IsLattice w X M) (n : ℕ) : Q.IsLattice w (X ^ n) (M ^ n) := let ⟨_, e, i⟩ := l; ⟨_, e.pow n, i.pow n⟩

protected theorem prod {s : Finset α} {X : α → Sys (Fun K)} {M : α → Samp K Q.P} (l : ∀ a ∈ s, Q.IsLattice w (X a) (M a)) :
    Q.IsLattice w (∏ a ∈ s, X a) (∏ a ∈ s, M a) := by choose! Y e i using l; exact ⟨_, .prod e, .prod i⟩

variable (l : Q.IsLattice w X M)
include l

theorem iso (i : M.Iso M') : Q.IsLattice w X M' := l.imp fun _ => .imp_right (·.trans i)
theorem of_le {v : Weight Q.P} (le : v.ae ≤ w.ae) : Q.IsLattice v X M := l.imp fun _ => .imp_left (·.of_le le)
theorem size_eq : M.size = X.size := let ⟨_, e, i⟩ := l; i.size_eq ▸ e.size_eq

omit l [Complete Ω] [ValuedField K] in
theorem iso_sub {P : Type} {Y Y' M : Samp K P} (i : Y.Iso M) (s : Y'.IsSub Y) : ∃ M', Y'.Iso M' ∧ M'.IsSub M := by
  obtain ⟨N, N', A, R, _, r, rfl, rfl⟩ := i
  obtain ⟨J, l, rfl⟩ := Samp.isSub_iff.1 s
  have e (X) : (J.comap .fst ⊓ R).relImage X = R.relImage J ⊓ R.relImage X := by
    rw [← r.relImage_inf bot_le, relImage, relImage, Lin.Sub.comap_inf, inf_left_comm, inf_assoc]
  have r' : GraphIso (J.comap .fst ⊓ R) ⊥ J ⊥ (R.relImage J) :=
    ⟨le_antisymm (map_le_iff.2 inf_le_left) fun x m => let ⟨y, p, q⟩ := mem_map.1 (r.source.ge (l m)); mem_map.2 ⟨y, ⟨mem_comap.2 (q ▸ m), p⟩, q⟩,
      le_bot_iff.1 (r.kernel ▸ by gcongr; simp), rfl, le_bot_iff.1 (r.slack ▸ by gcongr; simp)⟩
  have (R : K.Sub (Unit ⊕ Unit)) : HasLim fun z => R.relImage (A z) := by unfold relImage; infer_instance
  exact ⟨_, Samp.iso_sampled_relImage r' A, Samp.isSub_iff.2 ⟨_, r.relImage_le, sampled_congr (by simp [e])⟩⟩

theorem exists_isLattice_isSub (s : X'.IsSub (Fun.const K).range X) : ∃ M', Q.IsLattice w X' M' ∧ M'.IsSub M :=
  let ⟨_, e, i⟩ := l; let ⟨_, e, s⟩ := e.exists_evaluates_isSub s; (iso_sub i s).imp fun _ => .imp_left (⟨_, e, ·⟩)

theorem exists_sys_sub (s : M'.IsSub M) : ∃ X', Q.IsLattice w X' M' ∧ X'.IsSub (Fun.const K).range X :=
  let ⟨_, e, i⟩ := l; let ⟨_, i, s⟩ := iso_sub i.symm s; (e.exists_sys_sub s).imp fun _ => .imp_left (⟨_, ·, i.symm⟩)

variable (h : Q.IsGeneric w)
include h

theorem hasRank : M.HasRank w X.rank := let ⟨_, e, i⟩ := l; (e.hasRank h).congr i.rank_eq.symm
theorem mean_rank : w M.rank = X.rank := by have := h.isMean; simpa using (l.hasRank h).mean_eq

theorem hull_eq_rawHull (p : 0 ≤ Λ := by positivity) : M.hull w Λ = rawHull (Fun.const K).range Λ X.source X.kernel :=
  let ⟨_, e, i⟩ := l; (i.hull_eq w).symm.trans (e.hull_eq_rawHull h)

theorem hull_eq (r : 0 < X.rank) (p : 0 ≤ Λ := by positivity) : M.hull w Λ = X.rank * X.hull (Fun.const K).range Λ := by
  rw [l.hull_eq_rawHull h, Sys.hull, mul_div_cancel₀ _ r.ne']

theorem hull_fibre_le (r : 0 < X.rank) (p : 0 ≤ Λ := by positivity) : (M.map red).hull w Λ ≤ X.rank * X.hull (Fun.const K).range Λ :=
  (M.hull_map_le w red).trans_eq (l.hull_eq h r)

omit l

theorem hull_sysOver {X : Sys Ω} (l : Q.IsLattice w (sysOver S f X) M) (x : X.Over S.const ⊤) (p : 0 ≤ Λ := by positivity) :
    M.hull w Λ = X.rank * X.hull S.const Λ := by rw [l.hull_eq h (over_sysOver S f x).pos, rank_sysOver, Points.hull_sysOver S f x]

theorem hull_fibre_sysOver_le {X : Sys Ω} (l : Q.IsLattice w (sysOver S f X) M) (x : X.Over S.const ⊤) (p : 0 ≤ Λ := by positivity) :
    (M.map red).hull w Λ ≤ X.rank * X.hull S.const Λ := (M.hull_map_le w red).trans_eq (l.hull_sysOver h x)

end IsLattice
end Sample
end RankTwoForms.Points
