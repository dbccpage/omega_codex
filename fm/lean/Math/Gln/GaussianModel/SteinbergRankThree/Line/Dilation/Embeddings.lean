import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Statement
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Main
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology

variable {L L' : Lin} [World L] [World L'] {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+} (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') {ι : Type} [Finite ι]
  {X : L.Sub ι} {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L}

namespace Line.Stretch

theorem exists_limit {F : SubField L} (σ : ℕ → PartialFieldEmb F L) (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → Tame 𝒯 (fun t => e t) fun t => σ t X) :
    ∃ ψ : PartialFieldEmb F L', ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → Λ.To (fun t => σ t X) (ψ X) := by
  have u ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : F X) := Λ.to_lim (h x)
  exact ⟨⟨⟨⟨fun X => Λ.lim fun t => σ t X, fun x y => Limit.To.lim_eq (by simpa [x, y] using (u x).inf (u y)),
    fun f _ x => Limit.To.lim_eq (by simpa [x] using (u x).map f), fun f _ x => Limit.To.lim_eq (by simpa [x] using (u x).comap f)⟩,
    fun x => tendsto_nhds_unique (u x).tendsto_rk (by simp [x])⟩,
    fun g _ x => Limit.To.lim_eq (by simpa only [PartialFieldEmb.map_perm _ g x] using Λ.to_perm g (u x))⟩, u⟩

theorem exists_const : ∃ φ : SitedFieldEmbedding L L', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (φ X) := by
  obtain ⟨ψ, h⟩ := exists_limit Λ (fun _ => (SitedFieldEmbedding.id L).toPartialFieldEmb ⊤) fun _ _ X _ ε p =>
    let ⟨Y, b, d⟩ := Degrees.dense.exists_dist_lt X p
    ⟨ht Y, .of_forall fun t => ⟨Y, b, (dist_comm ..).trans_le d.le, div_le_self (ht_nonneg b) (Nat.one_le_cast.2 (e t).2)⟩⟩
  exact ⟨⟨⟨.mk' (fun X => ψ X) (fun _ _ => ψ.map_inf trivial trivial) (fun f _ => ψ.map_map f trivial) fun f _ => ψ.map_comap f trivial,
    fun _ => ψ.rk_eq trivial⟩, fun g _ => ψ.map_perm g trivial⟩, fun _ => h trivial⟩

def const : SitedFieldEmbedding L L' := (exists_const Λ).choose

theorem to_const (X : L.Sub ι) : Λ.To (fun _ => X) (const Λ X) := (exists_const Λ).choose_spec X
theorem neutral_const (h : Neutral X) : Neutral (const Λ X) := Λ.strict_le ⟨_, to_const Λ X, fun _ => h⟩
@[simp] theorem const_eq_top : const Λ X = ⊤ ↔ X = ⊤ := by rw [← dist_eq_zero, ← dist_eq_zero (x := X), ← (const Λ).dist_eq X]; simp

end Line.Stretch
open Line.Stretch

theorem exists_stretches [HasCopies L] (N : Cover Θ Z) : ∃ ψ, Stretches N Λ ψ := exists_limit Λ _ fun _ _ _ x _ p => by
  obtain ⟨A, a, d, C, h⟩ := Twist.exists_finiteHeight N x p
  refine ⟨C, .of_forall fun t => ⟨_, (h (Z.real (Real.log (e t)))).1, by simpa [a, x, dist_comm] using d.le, ?_⟩⟩
  have q : (0 : ℝ) < e t := mod_cast (e t).2
  simpa [div_le_iff₀ q, Flow.exp, Real.exp_log q] using (h (Z.real (Real.log (e t)))).2

variable {Λ} {N : Cover Θ Z} {ψ : PartialFieldEmb N.field L'}

theorem Stretches.const (h : Stretches N Λ ψ) (n : Neutral X) : ψ X = const Λ X :=
  (h (N.act.constants_le n)).unique (by simpa only [N.act.const _ n] using to_const Λ X)

theorem Stretches.neutral (h : Stretches N Λ ψ) (n : Neutral X) : Neutral (ψ X) := h.const n ▸ neutral_const Λ n

end SteinbergRankThree
