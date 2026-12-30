import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Points
import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.Independence

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Maass GaussianFoundations.Flag Finset MeasureTheory Filter Topology
open Remote.DeFinettiTheory (IsPower isFace_max zero_le_const law_isModule law_zero law_add)

variable {K L N : Lin} [Tensor K] [Tensor L] [Sited N] {e : SitedFieldEmbedding K L} {P : Shape} {M : Model P L} {j : ℕ} {ι κ : Type} [Finite ι] [Finite κ]

theorem rk_tens_of_closure {A : Set (N.Sub ι)} {B : Set (N.Sub κ)} {X Y} (x : X ∈ closure A) (y : Y ∈ closure B) (i : Indep X Y)
    (h : ∀ X ∈ A, ∀ Y ∈ B, ∀ g k, Indep (perm g X) (perm k Y) → rk ((perm g X).tens (perm k Y)) = rk (perm g X) * rk (perm k Y)) :
    rk (X.tens Y) = rk X * rk Y := by
  obtain ⟨S, T, s, t, d, ox, oy⟩ := i.exists_countable
  obtain ⟨u, x, tx⟩ := mem_closure_iff_seq_limit.1 x; obtain ⟨v, y, ty⟩ := mem_closure_iff_seq_limit.1 y
  obtain ⟨A, a, oa⟩ := HasLim.exists_on u; obtain ⟨B, b, ob⟩ := HasLim.exists_on v
  obtain ⟨g, k, f, f', d⟩ := Site.exists_move_apart s t a b d
  replace tx : Tendsto (fun n => perm g (u n)) atTop (𝓝 X) := ((perm g).continuous.tendsto' _ _ (On.fixed ox f)).comp tx
  replace ty : Tendsto (fun n => perm k (v n)) atTop (𝓝 Y) := ((perm k).continuous.tendsto' _ _ (On.fixed oy f')).comp ty
  exact tendsto_nhds_unique ((tendsto_rk (Lin.Sub.tendsto_tens tx ty)).congr fun n =>
    h _ (x n) _ (y n) g k (On.indep (On.image (oa n) g) (On.image (ob n) k) d)) ((tendsto_rk tx).mul (tendsto_rk ty))

variable (M) in
def HasField : Prop := ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (τ : SitedFieldEmbedding E M.N) (ρ : _), img τ.toEmb ρ = M.y (some 1)

theorem key_le (h : HasField M) (m : M.IsModule) (zero : IsPower M 0) (ih : IsPower M j) (j0 : 0 < j) :
    key j M + j * (M.y (some (j + 1))).mean ≤ j ∧ (j ≤ key j M + j * (M.y (some (j + 1))).mean → IsPower M (j + 1)) := by
  obtain ⟨E, _, _, τ, ρ, y⟩ := h
  have emb := Map.isEmb_ofEmb (ι := Unit) τ.toEmb
  have pos : Pos ρ := by simpa only [← y, Pos, LawSupportedIn, emb.law] using M.pos (some 1)
  have st : IsState (P.sites {0}) ρ := ⟨fun s => τ.on_iff.1 (by simpa only [← y] using! M.on_one s), pos.isWeight,
    by rw [← emb.mean]; exact (congrArg _ y).trans m.mean⟩
  simp only [IsPower, P.statePower_zero, ← y, ← P.img_statePower pos.isWeight] at zero ih ⊢
  have j1 : (1 : ℝ) ≤ j := by simpa
  have g := ((pos.statePower P.toSpins (j + 1)).map (.ofEmb τ.toEmb)).gibbs (M.pos (some (j + 1)))
  simp only [emb.mean, (P.isState_statePower st _).mean] at g
  have l := sum_cross_le P.toSpins st pos τ (M.y (some (j + 1))) j0
  simp only [key, zero, entropy_one, ih]
  exact ⟨by nlinarith [g.1], fun k => g.2 (by nlinarith)⟩

variable [Complete L] [IsRich L]

theorem law_face {ν : Law (Model P L)} (hi : P.hi (some 0) = 1) (mean : ∀ o, ν.mean (fun M => (M.y o).mean) = 1) (k : ∀ j, 0 ≤ ν.mean (key j)) (d) :
    ∃ Z, IsFace Model.cut Z ∧ (∀ t, (ν.p t).norm ∈ Z) ∧ (∀ M ∈ Z, M.IsModule) ∧
    ∀ M ∈ Z, HasField M → ∀ j ≤ d + 1, IsPower M j := by
  induction d with
  | zero =>
    refine ⟨_, isFace_max (a := 1) Model.isFace_module (.mean (.var (some 0))) fun M _ => by simpa using mean_mono (zero_le_const hi M),
      fun t => ⟨law_isModule hi mean k t, show 1 ≤ ((ν.p t).y _).mean by simp [law_zero hi mean]⟩, fun _ => And.left, fun M m _ j l => ?_⟩
    interval_cases j
    exacts [eq_of_le_of_mean_le (zero_le_const hi M) (by simpa using m.2), (P.statePower_one (M.pos _).isWeight).symm]
  | succ d ih =>
    obtain ⟨Z, face, mem, mod, pow⟩ := ih
    have r := (rising_key (P := P) (K := L) (d + 1)).add ((Rising.mean (.var (some (d + 1 + 1)))).mul (d + 1).cast_nonneg)
    have step M m p := key_le p (mod M m) (pow M m p 0 (by simp)) (pow M m p _ le_rfl) d.succ_pos
    have le M (m : M ∈ Z) := (Remote.DeFinettiTheory.exists_point (e := .id L) IsRich.out IsRich.out face mod m (M.flat.family _) r).elim
      fun M' ⟨m, _, l, p⟩ => let ⟨_, τ, ρ, _, y⟩ := p.exists_field; l.trans (step M' m ⟨_, _, inferInstance, τ, ρ, y⟩).1
    refine ⟨_, isFace_max face r le, fun t => ⟨mem t, (ν.eq_of_le r.1 (fun t => le (ν.p t).norm (mem t)) ?_ t).ge⟩, fun M m => mod M m.1, fun M m p j l => ?_⟩
    · exact (le_add_of_nonneg_left (k _)).trans (law_add mean (rising_key _).1 _ _).ge
    obtain rfl | l := l.eq_or_lt
    exacts [(step M m.1 p).2 m.2, pow M m.1 p j (by omega)]

theorem exists_field [Complete K] [IsRich K] {Z : Set (Model P L)} (face : IsFace Model.cut Z) (mod : ∀ M ∈ Z, M.IsModule) (m : M ∈ Z)
    {Θ} (p : IsPacking Θ) (h : Over e Θ M) {f : Model P L → ℝ} (r : Rising f) : ∃ M' ∈ Z, Over e Θ M' ∧ f M ≤ f M' ∧
      (∀ s t, rk (M'.y none s ⊓ M'.y (some 1) t) = rk (M'.y none s) * rk (M'.y (some 1) t)) ∧
      ∃ (E : Extension K) (τ : SitedFieldEmbedding E.Ω M'.N) (ρ : _) (U : Chart e M'.i), τ.comp E.j = M'.i.comp e ∧ img τ.toEmb ρ = M'.y (some 1) ∧
        ∀ ⦃ι : Type⦄ [Finite ι] (X : E.Ω.Sub ι), U.has (τ X) := by
  obtain ⟨M, m, h, le, stable⟩ := exists_stable face m h r
  obtain ⟨U, closed, y⟩ := h.chart
  let D := U.has ⊓ M.expressions
  have dp {ι : Type} [Finite ι] (g) {X : M.N.Sub ι} : D X → D (perm g X) := fun ⟨u, _, x, e⟩ => ⟨U.has_perm g u, _, x.copy g, by rw [e]⟩
  have free {ι κ : Type} [Finite ι] [Finite κ] {a : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr .univ a) {X : M.N.Sub κ} (d : D X) (i : Indep (a M) X) :
      rk ((a M).tens X) = rk (a M) * rk X := by
    by_cases hb : X = ⊥; · simp [hb]
    by_cases ht : X = ⊤; · simp [ht, mul_comm]
    obtain ⟨has, b, x', rfl⟩ := d
    obtain ⟨c, q, o⟩ := exists_cut p h (mod M m) ((mod M m).submodule x') hb ht
    rw [q i, stable c (o U y has) x]
  let C := D.closure
  have st {ι : Type} [Finite ι] (g) {X : M.N.Sub ι} (x : C X) : C (perm g X) := map_mem_closure (perm g).continuous x fun _ => dp g
  have mul {ι κ : Type} [Finite ι] [Finite κ] {X : M.N.Sub ι} {Y : M.N.Sub κ} (x : C X) (y : C Y) (i : Indep X Y) : rk (X.tens Y) = rk X * rk Y :=
    rk_tens_of_closure x y i (by rintro _ ⟨-, a, x, rfl⟩ Y y g k; exact free (x.copy g).univ (dp k y))
  have steps t : C (M.y (some 1) t) := (M.near _).isIn (D.closed_closure _) (fun t => subset_closure ⟨y t, _, .var t rfl, rfl⟩) t
  refine ⟨M, m, h, le, fun s t => ?_, ?_⟩
  · rw [← rk_tens_of_closure ((M.near none).isIn isClosed_closure (fun t => subset_closure (Set.mem_range_self t)) s) (steps t)
      (P.indep (M.on_y none s) (M.on_one t) (by simp)), ← rk_reindex (.prodPUnit Unit), Lin.Sub.tens_unit, Lin.Sub.pow_unit]
    rintro _ ⟨s, rfl⟩ Y y g k; exact free (.copy g (.var (o := none) s trivial)) (dp k y)
  let _ : Tensor C.lin := { toSited := C.stableClassSited st, rk_tens := fun {_ _ _ _ S X Y} x y => by
                              rw [← C.rk_incl]
                              simpa [Lin.Sub.tens] using mul (C.incl_mem X) (C.incl_mem Y) ⟨S, (C.on_incl @st).2 x, (C.on_incl @st).2 y⟩ }
  have := C.complete_lin D.closed_closure
  let τ : SitedFieldEmbedding C.lin M.N := ⟨C.emb, C.incl_perm st⟩
  have onto {ι : Type} [Finite ι] {X : M.N.Sub ι} (x : C X) : ∃ Y, τ Y = X := ⟨C.toLin X x, rfl⟩
  obtain ⟨j, q⟩ := exists_fEmb_lift τ (M.i.comp e) fun _ _ X => onto (subset_closure ⟨U.has_const X, _, .const (e X), rfl⟩)
  obtain ⟨ρ, k⟩ := Shadow.exists_img (C := M.y (some 1)) τ.toEmb fun t => onto (steps t)
  exact ⟨⟨C.lin, j⟩, τ, ρ, U, q, k, fun ι _ X => closure_minimal (fun _ => And.left) (closed ι) (C.incl_mem X)⟩

end RankTwoForms.Algebraicity₂.DeFinettiTheory
