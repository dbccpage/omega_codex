import Gln.GaussianModel.Foundations.Moduli.Integers.Smooth
import Gln.GaussianModel.Foundations.Moduli.Invariant.Main
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Swaps

noncomputable section
namespace GaussianFoundations.Moduli
open Filter Galois SmoothCurve GaussianFoundations.Flow Integers

namespace SpecZ

theorem exists_rich_extension {L Φ : Lin} [Tensor L] [Complete L] [Tensor Φ] [Complete Φ] {K N : SubField L} (h : IsGaloisExt K N) (r : K.Rich)
    (σ : PartialFieldEmb K Φ) (rich : (⊤ : SubField Φ).Rich) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding Φ Ω) (τ : PartialFieldEmb N Ω),
      (⊤ : SubField Ω).Rich ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, K X → τ X = j (σ X) := by
  obtain ⟨Ω, _, _, j, τ, ext⟩ := h.extend r σ
  replace rich : j.range.Rich := rich.image j
  replace rich := ((h.hasRoots r τ (F := j.range) fun _ _ _ m => ext m ▸ j.range_self _).isGaloisExt rich.1).rich_of_intermediate rich le_sup_left le_rfl
  obtain ⟨M, l, l', rich⟩ : ∃ M, j.range ≤ M ∧ τ.range ≤ M ∧ M.Rich := ⟨_, le_sup_left, le_sup_right, rich⟩
  obtain ⟨i, e⟩ := M.incl.exists_lift j fun _ _ X => M.range_incl.ge (l (j.range_self X))
  exact ⟨M.lin, _, inferInstance, i, M.toLin.comp τ fun _ _ X m => l' ⟨X, m, rfl⟩, .of_image M.incl (show M.incl.range.Rich from M.range_incl.symm ▸ rich),
    fun m => M.incl.eq_iff.1 (((M.incl_toLin (l' ⟨_, h.le m, rfl⟩)).trans (ext m)).trans (e _).symm)⟩

theorem exists_finite {L Φ : Lin} [Tensor L] [Complete L] [Tensor Φ] [Complete Φ] {K F : SubField L} {K' : SubField Φ} (h : FiniteOver K F)
    (rich : K.Rich) (isRich_field₂ : (⊤ : SubField Φ).Rich) (ρ : PartialFieldEmb K Φ) (le : ρ.range ≤ K') :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding Φ Ω) (σ : PartialFieldEmb F Ω), (⊤ : SubField Ω).Rich ∧
      (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, K X → σ X = j (ρ X)) ∧ ∀ M ≤ σ.range ⊔ K'.image j, FiniteOver (K'.image j) M := by
  obtain ⟨L', _, _, i, N, G, _, _, _, _, ⟨E⟩, sub⟩ := h
  obtain ⟨Ω, _, _, j, τ, isRich_field₂, ext⟩ := exists_rich_extension ⟨G, _, _, inferInstance, inferInstance, inferInstance, ⟨E⟩⟩ (rich.image i)
    (ρ.comp (inverse (i.toPartialFieldEmb K)) (by rintro _ _ _ ⟨X, m, rfl⟩; exact (inverse_apply (i.toPartialFieldEmb K) m).symm.subst m)) isRich_field₂
  replace ext ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (m : K X) : τ (i X) = j (ρ X) :=
    (ext ⟨X, m, rfl⟩).trans (congrArg (fun X => j (ρ X)) (inverse_apply (i.toPartialFieldEmb K) m))
  obtain ⟨H, E', -⟩ := (Galois.Theory.out L').compositum (fun _ : Unit => E) (fun _ => τ) (K'.image j) (fun _ => rich.image i)
    (by rintro _ _ _ _ ⟨X, m, rfl⟩; exact ⟨_, le ⟨X, m, rfl⟩, (ext m).symm⟩)
  have same (M : SubField Ω) : M.image (.id Ω) = M := by ext; simp
  refine ⟨Ω, _, ‹_›, j, τ.comp (i.toPartialFieldEmb F) fun _ _ X m => sub ⟨X, m, rfl⟩, isRich_field₂, ext, fun M l =>
    ⟨Ω, _, ‹_›, .id Ω, _, H, _, _, inferInstance, inferInstance, by rw [same]; exact ⟨E'⟩, (same M).trans_le (l.trans (sup_le ?_ le_sup_left))⟩⟩
  exact fun _ _ _ ⟨X, m, e⟩ => SubField.sup_right (SubField.mem_iSup () ⟨_, sub ⟨X, m, rfl⟩, e⟩)

variable {L₀ L L₁ : Lin} [World L₀] [HasCopies L₀] [World L] [Sheaves L] [Places L] [World L₁] {Θ : Theta L₀} {ι : Type} [Finite ι]

theorem act_ext (R : SpecZ L Θ) (φ : Ext L L₁) {Θ₁ : Theta L₁} (e : ∀ t, φ (R.ext (Θ.A t)) = Θ₁.A t) (ξ) {X : L.Sub ι} (m : R.curve.Alg X) :
    Θ₁.field (φ X) ∧ Θ₁.cover.act (line.real ξ) (φ X) = φ (R.smooth.flow ξ X) := by
  have n {ι : Type} [Finite ι] {X : L.Sub ι} (k : R.curve.C X) := φ.neutral_iff.2 (R.curve.C.neutral k)
  let M := agree ((Θ₁.cover.act (line.real ξ)).comp (φ.toFieldEmbedding.toPartialFieldEmb (Θ₁.field.preimage φ.toFieldEmbedding)) fun _ _ _ => id) (φ.toFieldEmbedding.compPartialFieldEmb (R.smooth.translation ξ))
  refine (R.curve.alg_le M.closed (fun _ _ X k => ⟨⟨Θ₁.constants_le (n k), R.curve.alg_of_const k⟩, ?_⟩) (fun g z => M.perm_mem g ?_) m).imp_left And.left
  · exact (Θ₁.cover.act.const _ (n k)).trans (congrArg (φ ·) (R.curve.tr_const k).symm)
  · rw [R.code_eq]
    refine ⟨⟨by simp [e], R.alg_theta _⟩, show Θ₁.cover.act _ (φ _) = φ (R.curve.tr _ _) from ?_⟩
    rw [R.tr_theta, e, e, Θ₁.cover.act_theta]

end SpecZ

theorem SmoothCurve.corollary94 [Tripod.Theory] [Converges] [InfinitelyMany] [Finiteness] [Meeting] {L : Lin} [World L] [Sheaves L] [Places L]
    (c : SmoothCurve L) : ModuliFieldGeneratesIntegerField c := by
  intro M L₀ _ _ Θ e h le
  obtain rfl := c.isModuli_iff.1 h
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := exists_specZ Θ
  obtain ⟨L₁, _, φ, keeps, _⟩ := GaussianFoundations.Large.exists_large R.primes R.swaps
  obtain ⟨ρ, ext, comm, sub, -⟩ := c.theorem92 R.smooth _ _ (R.ext.toFieldEmbedding.compPartialFieldEmb e) c.isModuli_moduli R.smooth.isModuli_moduli
    (fun _ _ _ ⟨X, m, x⟩ => x ▸ R.const (le ⟨X, m, rfl⟩)) (Nat.frequently_atTop_iff_infinite.1
      (((Nat.frequently_atTop_iff_infinite.2 (InfinitelyMany.out c)).and_eventually R.hasChar).mono fun _ h => ⟨h.1, h.2 h.1.1⟩))
  obtain ⟨Θ₁, primes, code⟩ : ∃ Θ₁ : Theta L₁, (∀ p, Θ₁.primes.div p = (φ.comp R.ext).div (Θ.primes.div p)) ∧ ∀ t, φ (R.ext (Θ.A t)) = Θ₁.A t :=
    ⟨Θ.map (φ.comp R.ext).weak, fun _ => rfl, fun _ => rfl⟩
  have act {ι : Type} [Finite ι] {X : L.Sub ι} (m : c.moduli X) (ξ) :
      Θ₁.field (φ (ρ X)) ∧ Θ₁.cover.act (line.real ξ) (φ (ρ X)) = φ (ρ (c.flow ξ X)) :=
    comm ξ m ▸ R.act_ext φ code ξ (R.smooth.moduli_le (sub ⟨X, m, rfl⟩))
  have low : (φ.toFieldEmbedding.compPartialFieldEmb ρ).range ≤ Θ₁.field := fun _ _ _ ⟨X, m, x⟩ => x ▸ (act m 0).1
  have all : Θ₁.field ≤ constants L₁ ⊔ (φ.toFieldEmbedding.compPartialFieldEmb ρ).range := by
    refine SpecZ.theta_le (left_lt_sup.2 fun l => ?_) (sup_le Θ₁.constants_le low) fun ξ => sup_le (fun _ _ X n => ?_) ?_
    · obtain ⟨ι, _, X, ξ, m, moves⟩ := c.flowing_moduli.moves
      exact moves ((ρ.eq_iff (c.moduli_flow ξ m) m).1 (φ.eq_iff.1 ((act m ξ).2.symm.trans (Θ₁.cover.act.const _ (l ⟨X, m, rfl⟩)))))
    · exact ⟨Θ₁.constants_le n, SubField.sup_left ((Θ₁.cover.act.const _ n).symm.subst n)⟩
    · rintro _ _ _ ⟨X, m, rfl⟩; exact ⟨(act m ξ).1, SubField.sup_right ⟨_, c.moduli_flow ξ m, (act m ξ).2.symm⟩⟩
  obtain ⟨Ω, _, _, j, σ, rich, same, fin⟩ :=
    SpecZ.exists_finite (Finiteness.out c c.flowing_moduli) (c.rich c.consts_le_moduli c.moduli_le) (Integers.rich le_top) _ low
  refine ⟨L₁, _, ‹_›, φ.comp R.ext, Θ₁, (keeps.comp R.keeps).slopes, primes, fun t => (code t).symm, φ.toFieldEmbedding.compPartialFieldEmb ρ, Θ₁.cover.toAbove,
    all.antisymm (sup_le Θ₁.constants_le low), fun _ _ X => ⟨fun m => congrArg (φ ·) (ext m), fun m ξ => (act m ξ).2.symm⟩,
    Ω, _, ‹_›, σ, j.toPartialFieldEmb _, rich, same,
    (SubField.gc j).l_le (all.trans (sup_le (fun _ _ X n => SubField.sup_right ⟨X, n, rfl⟩) ?_)),
    fin _ (sup_le_sup_left ((SubField.gc j).monotone_l Θ₁.constants_le) _)⟩
  rintro _ _ _ ⟨X, m, rfl⟩
  exact SubField.sup_left ⟨X, c.moduli_le m, same m⟩

theorem SmoothCurve.liesInLarge {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) : LiesInLarge c := fun Θ swaps =>
  let ⟨L₀, _, φ, _, large⟩ := GaussianFoundations.Large.exists_large Θ.primes swaps
  ⟨L₀, _, large, Θ.map φ.weak, φ.toFieldEmbedding.toPartialFieldEmb _, fun _ _ _ ⟨_, m, e⟩ => e ▸ φ.neutral_iff.2 (c.C.neutral m)⟩

end GaussianFoundations.Moduli
