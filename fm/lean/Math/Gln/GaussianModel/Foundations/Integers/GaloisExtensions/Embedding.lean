import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.BoundedHeights
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.FiniteHeightDensity
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Defs
import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.Limit.Swaps

noncomputable section
namespace GaussianFoundations.Integers.Twist.Setting
open Lin.Sub Filter Topology Galois Criterion
variable {L L' M M' : Lin} [World L] [World L'] [Tensor M] [Complete M] [Tensor M'] {G : Type} [Group G] [MetricSpace G]
  (D : Setting L M G) (Λ : Power M M') [Λ.Termwise]

theorem exists_limit (Γ : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun _ => 1) L') : ∃ l : PartialFieldEmb (D.Kb Λ) L',
    ∀ {ι : Type} [Finite ι] {X : ℕ → M.Sub ι}, (∀ n, D.ρ.fixed (X n)) → D.Kb Λ (Λ.lim X) → Γ.To (fun n => D.e (X n)) (l (Λ.lim X)) := by
  have rep {ι : Type} [Finite ι] {Y : M'.Sub ι} (y : D.Kb Λ Y) := (star_apply Λ).1 (D.Kb_le_star_fixed Λ y)
  have (ι : Type) [Finite ι] (Y : M'.Sub ι) : ∃ Z, ∀ X : ℕ → M.Sub ι, (∀ n, D.ρ.fixed (X n)) → D.Kb Λ Y → Λ.lim X = Y → Γ.To (fun n => D.e (X n)) Z := by
    by_cases y : D.Kb Λ Y; swap; exact ⟨⊥, fun _ _ h => (y h).elim⟩
    obtain ⟨X, x, rfl⟩ := rep y
    obtain ⟨Z, z⟩ := Γ.exists_lim (X := fun n => D.e (X n)) fun ε hε => by
      obtain ⟨U, ⟨C, u⟩, d⟩ := D.exists_bounded_near_of_Kb_lim Λ y hε
      exact ⟨C, d.mono fun n d => ⟨_, (u n).ht_le.1, by rw [D.e.dist_eq (u n).1 (x n), dist_comm]; exact d.le, by simpa using (u n).ht_le.2⟩⟩
    exact ⟨Z, fun U u _ e => z.congr_dist (by simpa only [D.e.dist_eq (u _) (x _)] using Λ.lim_eq_iff.1 e)⟩
  choose f h using this
  replace h {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} (x y) := h ι _ X x y rfl
  refine ⟨⟨⟨⟨f _, fun a b => ?_, fun g _ a => ?_, fun g _ a => ?_⟩, fun a => ?_⟩, fun g _ a => ?_⟩, h⟩ <;> obtain ⟨X, x, rfl⟩ := rep a
  · obtain ⟨Y, y, rfl⟩ := rep b
    simpa using (h (fun n => D.ρ.fixed.inf (x n) (y n)) (by simpa using (D.Kb Λ).inf a b)).unique
      (((h x a).inf (h y b)).congr (.of_forall fun n => (D.e.map_inf (x n) (y n)).symm))
  · simpa using (h (fun n => D.ρ.fixed.map (f := g) (x n)) (by simpa using (D.Kb Λ).map a)).unique
      (((h x a).map g).congr (.of_forall fun n => (D.e.map_map g (x n)).symm))
  · simpa using (h (fun n => D.ρ.fixed.comap (f := g) (x n)) (by simpa using (D.Kb Λ).comap a)).unique
      (((h x a).comap g).congr (.of_forall fun n => (D.e.map_comap g (x n)).symm))
  · exact tendsto_nhds_unique ((h x a).tendsto_rk.congr fun n => D.e.rk_eq (x n)) (Λ.tendsto_rk X)
  · simpa using (h (fun n => D.ρ.fixed.perm_mem g (x n)) (by convert (D.Kb Λ).perm_mem g a; simp)).unique
      ((Γ.to_perm g (h x a)).congr (.of_forall fun n => (D.e.map_perm g (x n)).symm))

variable [Theory] [HasLimits] [HasRoots] [IsTopologicalGroup G] [CompactSpace G]

theorem exists_embedding : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (i : SitedFieldEmbedding M L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
    (∀ {ι : Type} [Finite ι] {X : M.Sub ι}, D.ρ.fixed X → i X = φ (D.e X)) ∧
    ∀ {ι : Type} [Finite ι] (B : M.Sub ι), ∀ ε > 0, ∃ A C, dist B A ≤ ε ∧
      ∀ s g, Bdl (i (D.β s (D.ρ g A))) ∧ ht (i (D.β s (D.ρ g A))) ≤ C * Real.exp s := by
  obtain ⟨M', _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => M
  have := Ultra.complete Λ
  obtain ⟨t, neg, bot, le⟩ := D.exists_low Λ
  obtain ⟨L₁, _, ⟨Γ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨φ, keeps, -, copies⟩ := Γ.exists_ext
  obtain ⟨l, lim⟩ := D.exists_limit Λ Γ
  have height {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {a : ℕ → ℝ} {C} (x : ∀ n, D.HasExponentialHeightBound (X n) (a n)) (m : D.Kb Λ (Λ.lim X))
      (h : Tendsto a atTop (𝓝 C)) : Bdl (l (Λ.lim X)) ∧ ht (l (Λ.lim X)) ≤ C :=
    (lim (x · |>.1) m).ht_le_of_tendsto (.of_forall fun n => by simpa using (x n).ht_le) (h.mono_left Nat.hyperfilter_le_atTop)
  have strict : Γ.Strict ≤ l.range.toClass := by
    rintro ι _ Z ⟨Y, z, y⟩
    choose X x e using fun n => D.e.range_apply.1 (D.const (y n))
    have m := D.Kb_lim_of_height_bound Λ (C := 0) fun n => ⟨x n, fun t => by rw [D.β_const t (x n) (e n ▸ y n), e, zero_mul]; exact neutral_iff_le.1 (y n)⟩
    exact ⟨_, m, (lim x m).unique (by simpa only [e] using z)⟩
  have r : (D.Kb Λ).Rich := rich_of_rich_range l <| .of_hasSwaps
    (fun ι _ _ => let ⟨Φ, p, n⟩ := World.exists_packing (L := L) ι; ⟨_, p.hom φ.toHom, strict ⟨_, copies Φ, fun _ => n⟩⟩)
    ((Γ.exactSwaps fun _ => D.swaps).mono strict).hasSwaps le_rfl
  obtain ⟨L₂, _, ψ, τ₀, keeps', swaps, const, hτ₀⟩ := HasRoots.out D.galExt (l.comp ((D.twist Λ t).toPartialFieldEmb _) (D.twist_mem Λ neg))
    (Γ.hasSwaps_neutral fun _ => D.swaps) D.rich fun ι _ X x => closed_neutral.of_dist fun ε hε => by
      obtain ⟨Y, ⟨C, y⟩, d⟩ := D.dense x ε hε
      have m := D.twist_mem Λ neg y.1
      exact ⟨_, neutral_iff_le.2 (height (fun n => y.flow (t n)) m (by simpa using (Real.tendsto_exp_atBot.comp bot).const_mul C)),
        ((l.dist_eq (D.twist_mem Λ neg x) m).trans ((D.twist Λ t).dist_eq X Y)).trans_lt d⟩
  obtain ⟨H, E, _, -⟩ := D.compositum _ (D.twist_mem Λ neg)
  obtain ⟨Ω, _, _, j, τ, hτ⟩ := ((Theory.out M').facts E r).extend (ψ.toFieldEmbedding.compPartialFieldEmb l)
  have low ⦃ι : Type⦄ [Finite ι] (B : M.Sub ι) := SubField.sup_right (F := D.Kb Λ) ((D.twist Λ t).range_self B)
  obtain ⟨g, hg⟩ := D.conjugate (j.compPartialFieldEmb τ₀) (τ.comp ((D.twist Λ t).toPartialFieldEmb _) fun _ _ B _ => low B)
    fun x => (hτ (D.twist_mem Λ neg x)).trans (congrArg (j ·) (hτ₀ x).symm)
  have built {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {C} (h : D.Built t X C) :
      (D.Kb Λ ⊔ (D.twist Λ t).range) (Λ.lim X) ∧ ∃ Y, τ (Λ.lim X) = j Y ∧ Bdl Y ∧ ht Y ≤ C := by
    induction h with
    | base h =>
      have m := D.Kb_lim_of_height_bound Λ h
      obtain ⟨b, k⟩ := height h m tendsto_const_nhds
      exact ⟨E.le m, _, hτ m, ψ.bdl_iff.2 b, (ψ.ht_eq b).trans_le k⟩
    | low B h => exact ⟨low B, _, hg B, (const trivial).1, (const trivial).2.trans_le h.le⟩
    | inf _ _ h k =>
      obtain ⟨⟨m, Y, e, b, k⟩, m', Y', e', b', k'⟩ := And.intro h k
      rw [Λ.lim_inf trivial trivial]
      exact ⟨Class.inf _ m m', Y ⊓ Y', by simp [m, m', e, e'], Bdl.inf b b', (ht_inf_le b b').trans (add_le_add k k')⟩
    | map f _ h =>
      obtain ⟨m, Y, e, b, k⟩ := h
      rw [Λ.lim_map f trivial]; exact ⟨Class.map _ m, Y.map f, by simp [m, e], Bdl.map b, (ht_map_le f b).trans k⟩
    | comap f _ h =>
      obtain ⟨m, Y, e, b, k⟩ := h
      rw [Λ.lim_comap f trivial]; exact ⟨Class.comap _ m, Y.comap f, by simp [m, e], Bdl.comap b, (ht_comap_le f b).trans k⟩
    | mono c _ h => exact let ⟨m, Y, e, b, k⟩ := h; ⟨m, Y, e, b, k.trans c⟩
  have mem ⦃ι : Type⦄ [Finite ι] (B : M.Sub ι) := le (SitedFieldEmbedding.range_self _ B)
  have near {ι : Type} [Finite ι] {B : M.Sub ι} {ε C} : D.Near t B ε C → ∃ Y, dist (τ (diag Λ B)) (j Y) ≤ ε ∧ Bdl Y ∧ ht Y ≤ C := by
    rintro ⟨X, x, d⟩
    obtain ⟨m, Y, e, b⟩ := built x
    exact ⟨Y, by rw [← e, τ.dist_eq (mem B) m]; exact le_of_tendsto (Λ.tendsto_dist _ _) (d.mono fun _ => le_of_lt), b⟩
  have good := low_of_le bot le
  obtain ⟨i, hi⟩ := j.exists_lift ⟨τ.compEmb (diag Λ).toEmb mem, fun g X => by simp [τ.map_perm g (mem X)]⟩ fun ι _ B =>
    j.range.closed.of_dist fun ε hε =>
      let ⟨Y, d, _⟩ := near (good.near B (half_pos hε)).choose_spec; ⟨_, j.range_self Y, d.trans_lt (half_lt_self hε)⟩
  replace hi {ι : Type} [Finite ι] (B : M.Sub ι) : τ (diag Λ B) = j (i B) := (hi B).symm
  refine ⟨L₂, _, ψ.comp φ, i, keeps'.comp keeps, swaps, fun {_ _ X} x => j.eq_iff.1 ?_, fun B ε hε => ?_⟩
  · have m : D.Kb Λ (diag Λ X) := by simpa [twist_apply, diag_apply] using D.twist_mem Λ (s := fun _ => 0) (fun _ => le_rfl) x
    rw [← hi, hτ m]
    exact congrArg (fun Y => j (ψ Y)) ((lim (fun _ => x) m).unique (copies _))
  obtain ⟨A, C, d, small⟩ := good.exists_small B hε
  refine ⟨A, C, d, fun s g => bdl_and_height_le_of_approximation fun η hη => ?_⟩
  obtain ⟨Y, d, b, k⟩ := near (small.translate s g η hη)
  exact ⟨Y, b, by rwa [hi, j.dist_eq, dist_comm] at d, by linarith⟩

end GaussianFoundations.Integers.Twist.Setting
