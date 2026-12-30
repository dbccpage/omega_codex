import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.ExchangeOfLimits
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Lemmas

noncomputable section
namespace SteinbergRankThree.Descent.Steps
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid RankTwoForms.Hybrid.Fibre

section
variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {R : Set Site} {I : Type}

def Gains (S : Surf k) (S' : Surf k') (δ : Deg f f' R) (α : S.SystemClass₂) : Prop :=
  ∀ ⦃Y : (Fun k).Sub Unit⦄, S.V.Subsheaf Y → On Rᶜ Y → S'.V.Subsheaf (δ.upow _ Y) ∧ dot (1, 0) (S'.chern (δ.upow _ Y)) ≤ dot α (S.chern Y)

namespace Gains
variable {S : Surf k} {S' : Surf k'} {δ : Deg f f' R} {α : S.SystemClass₂} (h : Gains S S' δ α)
include h

theorem tiltHt_le {Y B : (Fun k).Sub Unit} {Λ : ℝ} (r : On Rᶜ Y) (y : S'.V.field (δ.upow _ Y)) (b : S.V.Subsheaf B) (l : 0 ≤ Λ) :
    ∑ i, tiltHt Λ ((S'.V.height i).emb (δ.upow _ Y)) ≤ dot α (S.chern B) + 2 * Λ * dist B Y := by
  obtain ⟨g, fix, o⟩ := exists_perm_off δ.countable r B
  obtain ⟨s, h⟩ := h ((subsheaf_perm g).2 b) o
  have d := (δ.upow _).dist_le o r
  rw [← fix, (perm g).dist_eq, fix, dist_comm] at d
  have a i := tiltHt_le_add l ((S'.V.height i).emb (δ.upow _ Y)) ((S'.V.height i).emb (δ.upow _ (perm g B)))
  have c i := Norms.skewHt_le l l (s.2 i) ((S'.V.height i).emb (δ.upow _ (perm g B)))
  simp only [PartialRankEmbedding.dist_eq _ y s.1] at a
  simp [Norms.skewHt_self] at c
  simp only [← poles_eq_chern, poles_perm, dot_rulings_left, poles_fst s, Pi.one_apply] at h ⊢
  rw [Fin.sum_univ_two]
  linarith [a 0, a 1, c.1, c.2, mul_le_mul_of_nonneg_left d l]

theorem tilt_le {N A B : (Fun k).Sub Unit} {Λ : ℝ} (n : On Rᶜ N) (a : On Rᶜ A) (e : (sys (δ.upow _ N) (δ.upow _ A)).rank = (sys N A).rank)
    (x : (sys (δ.upow _ N) (δ.upow _ A)).Over S'.V.const S'.V.field) (b : S.Fixed (sys N B)) (le : B ≤ N) (l : 0 ≤ Λ) :
    ∑ i, (S'.V.height i).tilt (sys (δ.upow _ N) (δ.upow _ A)) Λ ≤ (exc N B * dot α (S.cls (sys N B)) + 2 * Λ * dist B (N ⊓ A)) / exc N A := by
  obtain ⟨c, y, -⟩ := Sys.over_sys.1 x
  obtain ⟨c₀, y₀, -, s⟩ := fixed_sys.1 b
  have m := Falling.map_inf (δ.upow _) n a e
  rw [Sys.rank_sys, Sys.rank_sys] at e
  simp only [Height.tilt_sys _ (S'.V.le c) y, ← PHom.map_inf _ (S'.V.le c) y, e, ← Finset.sum_div, ← m]
  rw [← dot_smul_right, ← Chern.kernel c₀ y₀]
  rw [inf_of_le_right le] at s ⊢
  exact div_le_div_of_nonneg_right (h.tiltHt_le (Class.inf _ n a) (m ▸ Class.inf _ (S'.V.le c) y) s l) (exc_nonneg ..)

theorem exists_limit {U : Units I} {X X'} (x : (U.fam S).Rational X) (x' : (U.fam S').Rational X')
    (t : ∀ᶠ i in U.𝒰, ∃ N A, On Rᶜ N ∧ On Rᶜ A ∧ sys N A = X i ∧ sys (δ.upow _ N) (δ.upow _ A) = X' i ∧ (X' i).rank = (X i).rank) :
    ∃ q, (∀ {Y β}, U.Tends Y β → (U.fam S).inter ((U.fam S).cls Y * (U.fam S).cls X) = dot β q) ∧ ∑ i, (U.fam S').deg X' i ≤ dot α q := by
  obtain ⟨s, mem, t⟩ := t.exists_mem
  have (i : I) : ∃ N A, sys N A = X i ∧ (i ∈ s → On Rᶜ N ∧ On Rᶜ A ∧ sys (δ.upow _ N) (δ.upow _ A) = X' i ∧ (X' i).rank = (X i).rank) := by
    by_cases m : i ∈ s
    · obtain ⟨N, A, a, b, c, d⟩ := t i m; exact ⟨N, A, c, fun _ => ⟨a, b, d⟩⟩
    · obtain ⟨N, A, e⟩ := (X i).exists_rep; exact ⟨N, A, by rw [e], (absurd · m)⟩
  choose N A e k using this
  obtain rfl := funext e
  obtain ⟨B, l, t, c⟩ := x.exists_converges
  obtain ⟨q, -, -, w⟩ := exists_weak (fun i => (nef_cls _).smul (inv_pos.2 (U.pos i)).le) (Units.tendsto_fst c)
  have ⟨share, lo, hi⟩ := Varieties.Limit.tendsto_share x.over (.of_forall l) t
  refine ⟨q, fun {Y β} y => ?_, ?_⟩
  · rw [(lo.cls_le x.over c.rational).antisymm (hi.cls_le c.rational.over x)]; exact tendsto_nhds_unique (y.tendsto_dot c) (w β)
  refine le_of_tendsto' (x := atTop) (f := fun Λ : ℕ => ∑ i, (U.fam S').tilt X' i Λ) (tendsto_finsetSum _ fun i _ =>
    tendsto_atTop_ciSup (fun a b l => x'.over.tilt_mono i a.cast_nonneg (Nat.cast_le.2 l)) (x'.bdd i)) fun Λ => ?_
  refine (le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => x'.over.tendsto_tilt i Λ.cast_nonneg) ((share.mul (w α)).add (t.const_mul (2 * Λ : ℝ))) ?_).trans (by simp)
  filter_upwards [mem, x'.over, c.term] with i m o b
  obtain ⟨n, a, e, r⟩ := k i m
  rw [← e] at o r ⊢
  have p := U.pos i
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (h.tilt_le n a r o b (l i) (mul_nonneg Λ.cast_nonneg p.le)) p.le).trans_eq ?_
  rw [dot_smul_right]; field_simp

end Gains
end

namespace Gains

theorem dot_limit {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {A : RankTwoForms.Ground} {X Y q} (h : (terms 𝒰 A).IsLim X Y) (x : (A.upow 𝒰).S.Fixed X)
    (y : ((Units.one 𝒰).fam A.S).Rational Y) (l : letI 𝓕 := (Units.one 𝒰).fam A.S; ∀ {Z β}, (Units.one 𝒰).Tends Z β → 𝓕.inter (𝓕.cls Z * 𝓕.cls Y) = dot β q) (γ) :
    dot ((A.diag 𝒰).cl γ) ((A.upow 𝒰).S.cls X) = dot γ q :=
  dot_of_fixed _ (fun _ z => (dot_terms h x y z).2.trans (l (dot_terms h x y z).1)) γ

section
variable {A C C' : RankTwoForms.Ground} {f : A.Hom C} {f' : A.Hom C'} {R : Set Site} {δ : Deg f.emb f'.emb R} {α : C.S.SystemClass₂} {I : Type}

theorem comap {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {g : SitedFieldEmbedding E k} {g' : SitedFieldEmbedding E k'} {ε : Deg g g' R} {T T' β σ σ'}
    (h : Gains T T' ε β) (a : C.S.IsChange T σ) (b : C'.S.IsChange T' σ') (c : a.cl α = β) (e : ∀ X : C.k.Sub Unit, On Rᶜ X → ε (σ X) = σ' (δ X)) : Gains C.S C'.S δ α := by
  intro Y y r
  have s := subsheaf_deg δ r y
  have l := (h (a.subsheaf y) (SitedFieldEmbedding.on _ r)).2
  have : ε.upow _ (Fun.map σ Y) = Fun.map σ' (δ.upow _ Y) := by
    obtain ⟨Y, _, o, rfl⟩ := exists_ultralimit_on r
    have := δ.hasLim o
    simp only [SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_ultralimit, δ.degenerationUltrapower_ultralimit _ o, ε.degenerationUltrapower_ultralimit _ fun i => σ.on (o i), e _ (o _)]
  rw [this, ← poles_eq_chern, ← poles_eq_chern, ← a.cl_poles y, ← b.cl_poles s, ← c] at l
  exact ⟨s, by simpa [poles_eq_chern] using l⟩

theorem gains_ultrapower_of_unbounded (h : Gains C.S C'.S δ α) (𝒰 : Ultrafilter I)
    [Unbounded (𝒰 : Filter I)] : Gains (C.upow 𝒰).S (C'.upow 𝒰).S (δ.upow 𝒰) ((C.diag 𝒰).cl α) := by
  intro X s r
  have s' : (C'.upow 𝒰).S.V.Subsheaf ((δ.upow 𝒰).upow _ X) := subsheaf_deg (f := f.upow 𝒰) (f' := f'.upow 𝒰) (δ.upow 𝒰) r s
  have rank : exc ⊤ ((δ.upow 𝒰).upow _ X) = exc ⊤ X := by simp [exc, PSpec.rk_eq _ r]
  refine ⟨s', ?_⟩
  rw [chern_eq, chern_eq, dot_smul_right, dot_smul_right, rank]
  obtain z | p := (exc_nonneg ⊤ X).eq_or_lt
  · simp only [← z, zero_mul, le_rfl]
  have x := fixed_sys.2 ⟨Class.top _, s.1, p, (top_inf_eq X).symm ▸ s⟩
  have x' := (fixed_sys (S := (C'.upow 𝒰).S)).2 ⟨Class.top _, s'.1, p.trans_eq rank.symm, by rwa [top_inf_eq]⟩
  obtain ⟨Y, _, y, o, e⟩ := exists_ultralimit_mem_on ((terms 𝒰 C).field s.1) ((terms 𝒰 C).toPPoint.on s.1 r)
  have := (δ.upow (hyperfilter ℕ)).hasLim o
  have ⟨l, a⟩ := rational_terms x y e.symm
  have ⟨l', a'⟩ := rational_terms (Y := fun i => δ.upow _ (Y i)) x' (fun i => field_deg δ (o i) (y i)) (by rw [terms_deg δ r s.1, ← Deg.degenerationUltrapower_ultralimit _ _ o]; exact congrArg _ e.symm)
  obtain ⟨q, w, le⟩ := h.exists_limit a a' (.of_forall fun i => ⟨⊤, Y i, Class.top _, o i, rfl, by simp, by simp [exc, PSpec.rk_eq _ (o i)]⟩)
  obtain ⟨q', -, d, w'⟩ := Units.exists_limit a'
  have := dot_limit (q := q') l' x' a' (fun t => by simpa only [sysMap_id, cl_refl] using w' (.refl _) t) (1, 0)
  rw [dot_limit l x a w]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ le) p.le
  simpa [dot, d, add_comm] using this

theorem upow (h : Gains C.S C'.S δ α) (𝒰 : Ultrafilter I) : Gains (C.upow 𝒰).S (C'.upow 𝒰).S (δ.upow 𝒰) ((C.diag 𝒰).cl α) := by
  obtain ⟨𝒱, l⟩ := Ultrafilter.exists_le ((𝒰 : Filter I) ×ˢ (atTop : Filter ℕ))
  have t : Tendsto Prod.fst (𝒱 : Filter (I × ℕ)) 𝒰 := tendsto_fst.mono_left l
  have : Unbounded (𝒱 : Filter (I × ℕ)) := ⟨_, tendsto_snd.mono_left l⟩
  have e (C : RankTwoForms.Ground) : (FieldUltraproduct.reindex (fun _ => C.k) t).comp (C.diag 𝒰).emb = (C.diag 𝒱).emb := SitedFieldEmbedding.ext fun _ _ _ => FieldUltraproduct.reindex_ultrapowerDiagonal ..
  have c (C : RankTwoForms.Ground) := (C.diag 𝒰).change.cancel (C.diag 𝒱).change (e C)
  refine comap (f := f.upow 𝒰) (f' := f'.upow 𝒰) (h.gains_ultrapower_of_unbounded 𝒱) (c C) (c C') (Prod.ext rfl (IsChange.prim_prim _ _ _ (e C) _)) fun X r => ?_
  obtain ⟨X, _, o, rfl⟩ := exists_ultralimit_on r
  have := δ.hasLim o
  obtain ⟨_, cS, oS⟩ := HasLim.exists_on X
  have : HasLim fun x : I × ℕ => X x.1 := .of_on cS fun _ => oS _
  change δ.upow 𝒱 (FieldUltraproduct.reindex (fun _ => C.k) t (ulim 𝒰 X)) = FieldUltraproduct.reindex (fun _ => C'.k) t (δ.upow 𝒰 (ulim 𝒰 X))
  rw [δ.degenerationUltrapower_ultralimit _ o, FieldUltraproduct.reindex_ultralimit, FieldUltraproduct.reindex_ultralimit, δ.degenerationUltrapower_ultralimit _ fun _ => o _]

end

variable {A C C' : Multi} {f : A.Hom C} {f' : A.Hom C'} {R : Set Site} {δ : Deg f.emb f'.emb R} {n : ℕ} {u : ℕ → ℕ} {j : Fin n} {α : (C.S j).SystemClass₂}

open Falling in
theorem fibre_le (h : Gains (C.S j) (C'.S j) δ α) (p : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop) {X X'} (t : ∀ i, δ.Takes (X i) (X' i))
    (x : (C.scaled u n).Rational X) : dot (1, 0) (C'.fibre u X' j) ≤ dot α (C.fibre u X j) := by
  have : NeZero n := j.neZero
  have := Unbounded.of_tendsto (Fun.tendsto_tuples j)
  have x' := Deg.rational top t x
  have r := ((isSlice C j).arrow u).rational x; have r' := ((isSlice C' j).arrow u).rational x'
  obtain ⟨q, w, le⟩ := (upow (f := f.ground j) (f' := f'.ground j) h (Fun.tuples n)).exists_limit (U := Units.of u)
    (X := fun i => (X i).map (slice C j).toPPoint) (X' := fun i => (X' i).map (slice C' j).toPPoint) r r' <| by
    filter_upwards [x.over, x'.over] with i o o'
    obtain ⟨N, Y, oN, oY, e, e', rank⟩ := t i
    rw [← e] at o rank ⊢; rw [← e'] at o' rank ⊢
    have k {C : Multi} {N Y} (o : (sys N Y).Over (C.var n).const (C.var n).field) : C.field n N ∧ C.field n Y :=
      C.var_field n ▸ ⟨(C.var n).le (Sys.over_sys.1 o).1, (Sys.over_sys.1 o).2.1⟩
    have ⟨a, b⟩ := k o; have ⟨a', b'⟩ := k o'
    rw [Sys.map_sys _ a b, Sys.map_sys _ a' b']
    refine ⟨_, _, (slice C j).toPPoint.on a oN, (slice C j).toPPoint.on b oY, rfl, (congrArg₂ sys (slice_deg δ j oN a) (slice_deg δ j oY b)).symm, ?_⟩
    simp only [Sys.rank_sys] at rank ⊢
    exact ((slice C' j).exc_apply_apply a' b').trans (rank.trans ((slice C j).exc_apply_apply a b).symm)
  rw [← (isSlice C j).dot_fibre p x, ← (isSlice C' j).dot_fibre p x']
  obtain rfl := ext_fixed (β := q) fun Y y => (dot_project p y _).trans (w (tends_line p y))
  refine le_of_eq_of_le ?_ le
  have d (i) : (project u _ ((((C'.upow _).S j).V.family.scale u).cls fun i => (X' i).map (slice C' j).toPPoint)).1 i = _ := (project_fst ..).trans (Varieties.degree_cls r' i)
  simp only [dot, IsChange.cl_fst, IsChange.cl_snd, map_zero, inner_zero_left, mul_zero, sub_zero, Pi.one_apply, one_mul, d, Fin.sum_univ_two]
  exact add_comm ..

end Gains
end SteinbergRankThree.Descent.Steps
