import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Main
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.NarrowBases
import Gln.GaussianModel.RankTwo.Multipliers.Jets.GreatestMinimiser
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Set

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {S : GenericSurface Ω} {V : Variety Ω' (Fin 2)} {X O : Sys Ω} {ν ν' y z ε κ δ r : ℝ}
  {P : Stage Ω → Prop}

theorem eventually_stages : (∀ᶠ x in stages S, P x) ↔ ∀ᶠ w in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ σ > 0, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop,
    ∀ᶠ t in atTop, ∀ O κ, IsPieceBase S t σ z ε O κ → P ⟨w, ε, δ, r, κ, O⟩ := by
  simp only [stages, eventually_bind, eventually_map, eventually_principal, Prod.forall, mem_Ioi]; rfl

namespace Exact

theorem small {c : ℝ} (p : 0 < c := by positivity) : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ x ≤ c := Ioc_mem_nhdsGT p

theorem layerOf_sys (e : Change S.variety V) (x : X.Over S.const ⊤) (p : 0 < ν) (q : 0 < ν') :
    layerOf V.const (e.sys X) ν ν' = e.sys (layerOf S.const X ν ν') := by
  obtain ⟨g, n, a⟩ := sys_eq_iff.1 (e.sys X).sys_source.symm
  have c {C : Ω.Sub Unit} (c : S.const C) : V.const (perm g (e C)) := SubField.perm_mem _ g (e.const c)
  have k (A B : Ω.Sub Unit) : exc (e A) (e B) = exc A B := e.exc_apply_apply trivial trivial
  have H {t : ℝ} (l : 0 ≤ t) : rawHull V.const t (e X.source) (e X.kernel) = rawHull S.const t X.source X.kernel := e.rawHull x.source trivial l
  have h {ν : ℝ} (p : 0 < ν) : minimiser V.const ν (perm g (e X.source)) (perm g (e X.kernel)) = perm g (e (minimiser S.const ν X.source X.kernel)) :=
    have m := isMinimiser x.source p.le X.kernel
    Jets.minimiser_eq (A := X.kernel) ⟨p.le, c x.source, c m.mem, (perm g).mono (e.mono trivial trivial m.le),
      by rw [unnormalisedHull_perm, H p.le]; simpa [k] using m.eq⟩ x.source p one_pos (fun _ t => by rw [unnormalisedHull_perm, H t, mul_one]) (by simp [k])
  rw [layerOf, layerOf, ← n, ← a]
  erw [h p, h q]
  rw [Change.sys, Sys.map_sys e.toPPoint trivial trivial]
  refine (sys_eq_iff.2 ⟨g, rfl, ?_⟩).symm
  exact (congrArg _ (e.map_sup trivial trivial)).trans (Hom.map_sup ..)

theorem isBaseAt_of_sys {t t'} (e : Change S.variety V) (o : O.Over S.const ⊤) (b : V.IsBaseAt t' y z ε (e.sys O) κ) (p : 0 < z)
    (i : ∀ X ∈ t, e.sys X ∈ t') : S.variety.IsBaseAt t y z ε O κ := by
  have h {X : Sys Ω} (x : X.Over S.const ⊤) {Λ : ℝ} (l : 0 ≤ Λ) : (e.sys O * e.sys X).hull V.const (Λ * κ) = (O * X).hull S.variety.const (Λ * κ) := by
    rw [← e.hull_sys (o.mul x) (mul_nonneg l b.pos.le), show e.sys (O * X) = _ from Sys.map_mul _ S.variety.le o x]
  refine ⟨o, b.pos, b.one_le, fun i Λ l => e.tilt_sys i o l ▸ b.tilt i Λ l, fun x a l => ?_, fun m x a l => ?_⟩
  · rw [← h x l, ← e.hull_eq x (fun i => (a i).1) l]; exact b.lower (e.over_sys x) a l
  · rw [← h x l, ← e.hull_eq x (fun i => p.trans_le (a i)) l]; exact b.upper (i _ m) (e.over_sys x) a l

theorem exists_isPieceBase (e : Change S.variety V) (p : 0 < ε) :
    ∃ σ > 0, ∀ z > 0, ∀ t t', ∃ O κ, IsPieceBase S t σ z ε O κ ∧ V.IsBaseAt t' (σ * z) z ε (e.sys O) κ := by
  classical
  refine (e.hasBases ε p).imp fun σ => .imp_right fun h z q t t' => ?_
  obtain ⟨s, s', ν, ν', κ, w, p, l, -, r, b⟩ := h z q (t.image e.sys ∪ t')
  have k (X : Sys Ω) : (e.sys X).rank = X.rank := (Sys.rank_sys ..).trans (e.exc_apply_apply trivial trivial)
  simp only [layerOf_sys e (S.over_prod s) p (p.trans l), k] at r b
  have o : (layerOf S.const (S.prod s) ν ν').Over S.const ⊤ := by
    have := b.over.pos
    rw [Sys.rank_mul, k, layerOf, Sys.rank_sys] at this
    exact Sys.over_sys.2 ⟨(isMinimiser (S.over_prod s).source p.le _).mem, trivial, pos_of_mul_pos_left this (Sys.rank_nonneg _)⟩
  rw [← show e.sys _ = e.sys _ * e.sys _ from Sys.map_mul _ S.variety.le o (S.over_prod s')] at b
  refine ⟨_, κ, ⟨isBaseAt_of_sys e (o.mul (S.over_prod s')) b q fun X m => Finset.mem_union_left _ (Finset.mem_image_of_mem _ m),
    _, S.isPieceOf_layer s s' p l.le, ?_, (Member.total_le_weight _).trans w⟩, b.mono Finset.subset_union_right le_rfl le_rfl le_rfl⟩
  rw [S.prod_add, Sys.rank_mul, Sys.rank_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right r (Sys.rank_nonneg _)

theorem exists_stage (e : Change S.variety V) (h : ∀ᶠ x in stages S, P x) : ∀ᶠ w in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∃ σ > 0, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0,
    ∀ᶠ r in atTop, ∀ t, ∃ O κ, V.IsBaseAt t (σ * z) z ε (e.sys O) κ ∧ P ⟨w, ε, δ, r, κ, O⟩ := by
  filter_upwards [eventually_stages.1 h] with w h
  filter_upwards [h, self_mem_nhdsWithin] with ε h p
  refine (exists_isPieceBase e p).imp fun σ ⟨s, k⟩ => ⟨s, ?_⟩
  filter_upwards [h σ s, self_mem_nhdsWithin] with z h q
  refine h.mono fun δ h => h.mono fun r h t' => h.exists.elim fun t h => ?_
  obtain ⟨O, κ, a, b⟩ := k z q t t'
  exact ⟨O, κ, b, h O κ a⟩

theorem of_completes (h : ∀ᶠ w in 𝓝[>] 0, ∃ η > 0, ∀ σ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∀ ε O κ, 0 < ε → ε ≤ η →
    S.Completes (skew δ r) (skew δ r).mirror σ η O κ → P ⟨w, ε, δ, r, κ, O⟩) : ∀ᶠ x in stages S, P x := by
  refine eventually_stages.2 (h.mono fun w ⟨η, p, h⟩ => ?_)
  filter_upwards [S.eventually_completes p, small p] with ε k e σ s
  filter_upwards [k σ s, small p] with z k q
  obtain ⟨θ, k, t, -⟩ := ((k _ (mul_pos s q.1)).and (small p)).exists
  filter_upwards [h σ s, small t] with δ h ⟨d, l⟩
  filter_upwards [h, eventually_gt_atTop 0, eventually_ge_atTop θ⁻¹] with r h r0 r1
  have : δ / r ≤ θ * δ := by grw [← r1]; simp [mul_comm]
  filter_upwards [k (skew δ r) (skew δ r).mirror (by simp [GenericSurface.AreSmallAndSkew, Fin.forall_fin_two, d, r0, l, this])] with t k O κ ⟨b, s, a, c, n⟩
  exact h ε O κ e.1 e.2 (k O κ s b a c n)

theorem degree_blocks (d : 0 < δ) (p : 0 < r) (m k) : Member.degree (blocks δ r m k) = ![m * δ + k * δ / r, m * δ / r + k * δ] := by
  ext i; fin_cases i <;> simp [blocks, d, p, mul_div_assoc]

end Exact
open Exact

variable (S) in
structure Stage.Valid (x : Stage Ω) : Prop where
  w : 0 < x.w
  ε : 0 < x.ε
  δ : 0 < x.δ
  r : 0 < x.r
  κ : 0 < x.κ
  «over» : x.O.Over S.const ⊤
  piece : ∃ s, IsPieceOf S.const x.O (S.prod s)

theorem Stage.Valid.over_base {x : Stage Ω} (h : x.Valid S) : (x.base S).Over S.const ⊤ := h.over.mul (S.over_prod _)

theorem Stage.n_le {x : Stage Ω} (w : 0 < x.w) (d : 0 < x.δ) : x.n * x.δ ≤ x.w := (le_div_iff₀ d).1 (Nat.floor_le (by positivity))

theorem Stage.le_n {x : Stage Ω} (d : 0 < x.δ) : x.w ≤ (x.n + 1) * x.δ := (div_le_iff₀ d).1 (Nat.lt_floor_add_one _).le

theorem eventually_valid : ∀ᶠ x in stages S, x.Valid S := of_completes <| (small one_pos).mono fun _ w => ⟨1, one_pos, fun _ _ =>
  (small one_pos).mono fun _ d => (eventually_gt_atTop 0).mono fun _ r _ _ _ e _ c => ⟨w.1, e, d.1, r, c.pos, c.over, c.piece.imp fun _ => And.left⟩⟩

theorem tendsto_δ : Tendsto Stage.δ (stages S) (𝓝[>] 0) := fun s m => of_completes (P := (·.δ ∈ s)) <| .of_forall fun _ => ⟨1, one_pos, fun _ _ =>
  Eventually.mono m fun _ h => .of_forall fun _ _ _ _ _ _ _ => h⟩

variable {E : Lin} [Tensor E] {j : SitedFieldEmbedding S.const.lin E}

theorem sysMap_prod (s) : (fn S j).sysMap (S.prod s) = prod S j s := by simp [prod, Members.prod, Members.sys, map_multiset_prod, Function.comp_def]

variable [Complete E] [IsRich E] (j)

theorem frequently_bases (h : ∀ᶠ x in stages S, P x) (p : 0 < z) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∃ᶠ p in bases S j z,
    ∃ x, P x ∧ x.δ = δ ∧ x.r = r ∧ ((fn S j).sysMap (x.base S), x.κ) = p := by
  classical
  obtain ⟨e, k⟩ := exists_change S j
  have k (X) : e.sys X = (fn S j).sysMap X := congrArg₂ sys (k _) (k _)
  have s := small (c := z / 3)
  obtain ⟨w, h, w0, w1⟩ := ((exists_stage e h).and s).exists
  obtain ⟨ε, ⟨σ, -, h⟩, -, e1⟩ := (h.and s).exists
  obtain ⟨y, h, -, y1⟩ := (h.and s).exists
  filter_upwards [h, s] with δ h ⟨d, _⟩
  filter_upwards [h, eventually_ge_atTop 1] with r h r1 n
  obtain ⟨t, n⟩ := eventually_bases_iff.1 n
  obtain ⟨O, κ, b, h⟩ := h (t.image (prod S j (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊) * ·))
  have l : ⌊w / δ⌋₊ * δ ≤ w := Stage.n_le (x := ⟨w, ε, δ, r, κ, O⟩) w0 d
  have l' : ⌊w / δ⌋₊ * δ / r ≤ w := (div_le_self (by positivity) r1).trans l
  refine n _ κ (((b.mono le_rfl le_rfl y1 e1).isUpperBaseAt_of_isBaseAt.mul (d := 2 * w) ((Degrees.prod _).mono fun i => ?_) fun _ => Finset.mem_image_of_mem _).mono le_rfl
    (by linarith)) ⟨_, h, rfl, rfl, ?_⟩
  · rw [← Member.degree, degree_blocks d (by positivity)]; fin_cases i <;> simp <;> linarith
  · rw [k, Stage.base, map_mul, sysMap_prod]; rfl

end RankTwoForms.Heights
