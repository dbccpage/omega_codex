import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.ThetaCodeGaloisExtension
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace LanglandsGroupTheory.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter SteinbergRankThree.Constants.Points
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants.Small (Sums IsStable IsCover Extends)

variable {L L' L'' : Lin} [World L] [World L'] [World L''] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Θ'' : Integers.Theta L''}
  {Z Z' Z'' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'} {N'' : Cover Θ'' Z''} {ι κ : Type} [Finite ι] [Finite κ] {F c : SubField L} {A : L.Sub ι}

variable (N F c) in
def Interpolated (A : L.Sub ι) : Prop := ∀ ⦃S : Set Site⦄, S.Countable → ∀ ε > 0,
  ∃ (T : _) (n w : ℕ) (m Γ : _) (K : Fin (n + 1) → L.Sub (Fin w)), S ⊆ Tᶜ ∧ c Γ ∧ (∀ a, F (K a)) ∧
    SteinbergRankThree.Constants.Points.Presents T m ε Γ K fun a => N.act (Z.real (3 * a)) A

variable (N F) in
structure IsBase : Prop extends IsStable N F where
  theta (t) : F (Θ.A t)
  packings : (F ⊓ constants L).HasPackings
  swaps : (F ⊓ constants L).Swaps F
  interpolated {ι : Type} [Finite ι] {A : L.Sub ι} : F A → Interpolated N F (F ⊓ constants L) A

namespace IsBase
variable (h : IsBase N F) (lo : F ⊓ constants L ≤ c) (hi : c ≤ constants L)
include h

theorem field_le : Θ.field ≤ constants L ⊔ F := fieldOf_le.2 ⟨le_sup_left, fun t => SubField.sup_right (h.theta t)⟩

include hi in
theorem stable : IsStable N (c ⊔ F) where
  le := sup_le (hi.trans N.act.constants_le) h.le
  act_mem z _ x := by
    suffices l : c ⊔ F ≤ (N.act z).preimage (c ⊔ F) from (l x).2
    refine sup_le ?_ ?_ <;> intro _ _ _ x
    exacts [⟨N.act.constants_le (hi x), SubField.sup_left ((N.act.const z (hi x)).symm ▸ x)⟩, ⟨h.le x, SubField.sup_right (h.act_mem z x)⟩]

include lo

open Nullstellensatz.Constants in
theorem swaps_sup (s : c.Swaps c) : c.Swaps (c ⊔ F) := (swaps_baseConstants s).mono le_rfl (sup_le le_baseConstantPart (le_baseConstants_of_swaps (h.swaps.mono lo le_rfl)))

theorem sup_property_of_left (s : c.Rich) : (c ⊔ F).Rich := ⟨s.packings.mono le_sup_left, (h.swaps_sup lo s.swaps).mono le_sup_left le_rfl⟩

include hi

theorem interpolated_sup (a : (c ⊔ F) A) : Interpolated N F c A := by
  intro S s ε e
  obtain ⟨κ, _, B, R, f, b, r, d⟩ : ∃ (κ : Type) (_ : Finite κ) (B R : L.Sub κ) (f : _), F B ∧ c R ∧ dist A ((B ⊓ R).map f) < ε / 2 := by
    rw [← F.gen_members] at a
    obtain ⟨α, _, p, g, R, r, d⟩ := SubField.exists_expr a (half_pos e)
    exact ⟨_, _, _, R, _, F.comap (F.sigma fun a => F.perm_mem _ (g a).2.2), r, d⟩
  obtain ⟨U, u, oA, oR⟩ := Site.exists_large ((eventually_on A).and (eventually_on R))
  obtain ⟨T, n, w, m, Γ, K, l, g, k, p⟩ := h.interpolated b (s.union u) _ (half_pos e)
  rw [Set.union_subset_iff] at l
  have a := (h.stable hi).le a
  have mem := N.field.inf (h.le b) (N.act.constants_le (hi r))
  refine ⟨T, n, w, m, _, K, l.1, c.map (c.inf (lo g) (c.right r)), k,
    add_halves ε ▸ ((p.inf_const (On.mono oR l.2)).map_mat f).of_near (fun _ => N.act.on _ a (On.mono oA l.2)) fun i => ?_⟩
  rw [← (N.act (Z.real (3 * i))).dist_eq a (N.field.map mem), PHom.map_map _ f mem, PHom.map_inf _ (h.le b) (N.act.constants_le (hi r)),
    N.act.const _ (hi r), dist_comm] at d
  exact d.le

theorem sup_inf_constants : (c ⊔ F) ⊓ constants L = c := by
  refine le_antisymm ?_ (le_inf le_sup_left hi)
  refine fun ι _ A a => (c.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨T, n, w, m, Γ, K, -, g, -, p⟩ := h.interpolated_sup lo hi a.1 Set.countable_empty _ (half_pos e)
  simp only [N.act.const _ a.2] at p
  have eq : (⊤ : L.Sub (Fin w)).tens A = A.right _ := by ext; simp
  refine exists_near_of_tens (h.packings.mono lo) g (V := ⊤) (On.indep_compl (Class.top _) (p.off 0)) ?_
  rw [eq, ← p.glue_const (p.off 0), rk_top]
  exact p.near.trans_lt (mul_lt_mul_of_pos_right (half_lt_self e) (p.card ▸ mul_pos (by positivity) p.pos))

end IsBase

structure Interpolates (𝔽 : SmallField N) : Prop extends IsCover 𝔽 where
  sums {ι : Type} [Finite ι] {A : L.Sub ι} {S : Set Site} {ε : ℝ} : 𝔽.field A → S.Countable → On S A → 0 < ε →
    ∃ (n w : ℕ) (m Γ : _) (K : L.Sub (Fin w)), 𝔽.field Γ ∧ 𝔽.field K ∧ Sums N S n m ε Γ K A

variable (N) in
theorem eventually_interpolates [HasCopies L] (theta : ∀ t, RankTwoForms.finitary (Θ.A t)) : ∀ᶠ 𝔽 : SmallField N in atTop, Interpolates 𝔽 := by
  obtain ⟨P, le, part, served⟩ := SteinbergRankThree.Constants.Small.exists_kernels N
  filter_upwards [SteinbergRankThree.Constants.Small.eventually_isCover N theta, SmallField.eventually_ge part le] with 𝔽 cover le
  refine ⟨cover, fun a s o e => ?_⟩
  obtain ⟨n, w, m, Γ, K, g, k, h⟩ := 𝔽.isStable.exists_sums served le a s o e
  exact ⟨n, w, m, Γ, K, g, le k, h⟩

variable {𝔽 : SmallField N} {j : PartialFieldEmb 𝔽.field L'} {f : Z' →ₜ* Z} (e : Extends 𝔽 N' j f)
include e

theorem presents {S n w m ε Γ} {K : L.Sub (Fin w)} (h : Sums N S n m ε Γ K A) (g : 𝔽.field Γ) (k : 𝔽.field K) (a : 𝔽.field A) :
    SteinbergRankThree.Constants.Points.Presents Sᶜ m ε (j Γ) (fun i : Fin (n + 1) => j (N.act (f (Z'.real (3 * i))) K)) fun i => N'.act (Z'.real (3 * i)) (j A) := by
  simp only [e.act _ a]
  refine (h.presents fun i i' ne => lt_of_lt_of_le ?_ (Z.abs_pos_sub_le ..)).map j g (fun _ => 𝔽.act_mem _ k) fun _ => 𝔽.act_mem _ a
  have : (1 : ℝ) ≤ |(i : ℝ) - i'| := Nat.pairwise_one_le_dist (Fin.val_injective.ne ne)
  simp only [e.pos, Z'.pos_real, ← mul_sub, abs_mul]
  norm_num; linarith

theorem const_mem (a : 𝔽.field A) (n : Neutral A) : (j.range ⊓ constants L') (j A) := ⟨j.range_self a, e.const a n⟩

namespace Interpolates
variable (h : Interpolates 𝔽)
include h

open Nullstellensatz.Constants in
theorem isBase : IsBase N' j.range := by
  have rich : (𝔽.field ⊓ constants L).Rich := ⟨𝔽.packings, 𝔽.swaps.mono le_rfl inf_le_left⟩
  have isRich_field₂ := rich.range (j.restrict inf_le_left)
  have le : (j.restrict (F := 𝔽.field ⊓ constants L) inf_le_left).range ≤ j.range ⊓ constants L' :=
    (PartialFieldEmb.range_le _).2 fun _ _ _ x => const_mem e x.1 x.2
  refine ⟨⟨j.range_le.2 fun _ _ _ => e.mem, ?_⟩, fun t => e.theta t ▸ j.range_self (h.theta t), isRich_field₂.packings.mono le,
    (swaps_baseConstants isRich_field₂.swaps).mono le (j.range_le.2 fun _ _ _ x => rich.compatible_with_map j inf_le_left (fun _ _ X x => ⟨X, x, rfl⟩) x (le_baseConstants_of_swaps 𝔽.swaps x)), ?_⟩
  · rintro _ _ z _ ⟨X, x, rfl⟩
    exact ⟨_, 𝔽.act_mem _ x, (e.act z x).symm⟩
  · rintro _ _ _ ⟨A, a, rfl⟩ S s ε pos
    obtain ⟨U, u, o⟩ := exists_on A
    obtain ⟨n, w, m, Γ, K, g, k, sums⟩ := h.sums a (s.union u) (On.inr o) pos
    exact ⟨_, n, w, m, _, _, (compl_compl (S ∪ U)).symm ▸ Set.subset_union_left, const_mem e g sums.neutral,
      fun _ => j.range_self (𝔽.act_mem _ k), presents e sums g k a⟩

theorem exists_sup {j' : PartialFieldEmb 𝔽.field L''} {f' : Z'' →ₜ* Z} (e' : Extends 𝔽 N'' j' f') {c : SubField L'} (σ : PartialFieldEmb c L'')
    (hi : c ≤ constants L') (hi' : σ.range ≤ constants L'')
    (lo : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → c (j X) ∧ σ (j X) = j' X) :
    ∃ τ : PartialFieldEmb (c ⊔ j.range) L'', (∀ {ι : Type} [Finite ι] {X : L'.Sub ι}, c X → τ X = σ X) ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, 𝔽.field X → τ (j X) = j' X := by
  have test {L : Lin} [World L] {Θ : Integers.Theta L} {Z} {N : Cover Θ Z} {ι : Type} [Finite ι] {A X : L.Sub ι} {T n w m ε Γ}
      {K : Fin (n + 1) → L.Sub (Fin w)} (p : SteinbergRankThree.Constants.Points.Presents T m ε Γ K fun a => N.act (Z.real (3 * a)) A) (a : N.field A) (x : Neutral X)
      (o : On Tᶜ X) : dist (rk (A ⊓ X)) (rk (Γ ⊓ X.right _) / w) ≤ ε := by
    have same z : rk (N.act z A ⊓ X) = rk (A ⊓ X) := by
      rw [← (N.act z).rk_eq (N.field.inf a (N.act.constants_le x)), PHom.map_inf _ a (N.act.constants_le x), N.act.const _ x]
    have := p.abs_sum_le o
    simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_mul, Nat.abs_cast, Nat.card_fin] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine (σ.exists_sup (j'.comp j.symm fun _ _ _ => j.symm_mem) ?_).imp fun τ t =>
    ⟨t.1, fun x => (t.2 (j.range_self x)).trans (congrArg (j' ·) (j.symm_apply_apply x))⟩
  rintro ι _ _ X ⟨A, a, rfl⟩ x
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨S, s, oA, oX⟩ := Site.exists_large ((eventually_on A).and (eventually_on X))
  obtain ⟨n, w, m, Γ, K, g, k, sums⟩ := h.sums a s oA (half_pos pos)
  obtain ⟨mem, eq⟩ := lo g sums.neutral
  have one := test (presents e sums g k a) (e.mem a) (hi x) (by simpa)
  have two := test (presents e' sums g k a) (e'.mem a) (hi' (σ.range_self x)) (σ.on x (by simpa))
  rw [← σ.rk_eq (c.inf mem (c.right x)), PHom.map_inf _ mem (c.right x), PHom.map_right _ x, eq] at one
  rw [PartialFieldEmb.comp_apply, j.symm_apply_apply a]
  exact (dist_triangle_right ..).trans ((add_le_add two one).trans (add_halves ε).le)

end Interpolates

end LanglandsGroupTheory.Constants
