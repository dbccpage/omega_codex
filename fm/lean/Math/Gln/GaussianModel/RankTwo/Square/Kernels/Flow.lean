import Gln.GaussianModel.RankTwo.Square.Defs

noncomputable section
namespace RankTwoForms.Integers.Theta
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Galois Real
variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι] (Θ : Theta L) {X : L.Sub ι} {s t : Posn}

theorem neutral_mem (n : Neutral X) : Θ.field X := Θ.constants_le n
theorem tr_mem (t) (m : Θ.field X) : Θ.field (Θ.tr t X) := Θ.cover.act.mem _ m
theorem tr_neutral (t) (n : Neutral X) : Θ.tr t X = X := Θ.cover.act.const _ n
@[simp] theorem tr_code (t s) : Θ.tr t (Θ.A s) = Θ.A (s + t) := Θ.cover.act_theta ..
theorem tr_zero (m : Θ.field X) : Θ.tr 0 X = X := Θ.cover.act.one_apply m
theorem tr_tr (t s) (m : Θ.field X) : Θ.tr t (Θ.tr s X) = Θ.tr (s + t) X := Θ.cover.act.apply_apply _ _ m
theorem tr_neg_tr (t) (m : Θ.field X) : Θ.tr (-t) (Θ.tr t X) = X := by rw [Θ.tr_tr _ _ m, add_neg_cancel, Θ.tr_zero m]
theorem tr_tr_neg (t) (m : Θ.field X) : Θ.tr t (Θ.tr (-t) X) = X := by simpa only [neg_neg] using Θ.tr_neg_tr (-t) m
theorem on_tr {S} (t) (m : Θ.field X) (o : On S X) : On S (Θ.tr t X) := Θ.cover.act.on _ m o
theorem continuous_tr (m : Θ.field X) : Continuous fun t => Θ.tr t X := (Θ.cover.act.continuous m).comp posFlow.continuous_of
theorem uniformContinuous_tr (m : Θ.field X) : UniformContinuous fun t => Θ.tr t X := Θ.cover.act.uniformContinuous m

theorem exists_curve : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L') (c : Curve L' posFlow),
    (∀ t, c.A t = φ (Θ.A (posFlow.out t))) ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X) := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := GaussianFoundations.Limit.exists_power L
  obtain ⟨b, f, -, ⟨W⟩⟩ := Θ.code.exists_windows
  have rich : Probe.Rich b Neutral fun t => Λ.emb (Θ.A (posFlow.out t)) := W.rich f ⟨Λ.1, Nat.hyperfilter_le_atTop⟩ fun _ => Λ.to_emb _
  obtain ⟨L₂, _, ψ, -, -, h⟩ := RichFamilyGivesCurve.out rich (Θ.map Λ.emb.weak).faithful.injective fun u _ g z _ n => (Θ.map Λ.emb.weak).code.rk_translate g z n u
  obtain ⟨c, e, const, -⟩ := h
  exact ⟨L₂, _, _, _, ψ.comp Λ.emb, c, congrFun e, fun _ _ _ n => const (Λ.emb.neutral_iff.2 n)⟩

variable [HasCopies L]

private theorem bdl_tr_and_ht_tr (t : Posn) (m : Θ.field X) (b : Bdl X) : Bdl (Θ.tr t X) ∧ ht (Θ.tr t X) = exp t.1 * ht X := by
  obtain ⟨L', _, _, _, φ, c, e, k⟩ := Θ.exists_curve
  have alg : Θ.field ≤ .preimage φ.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ :=
    fieldOf_le.2 ⟨fun _ _ _ n => c.alg_of_const (k _ _ n), fun t => by have := c.alg_code (posFlow.of t); rwa [e] at this⟩
  let T (u) : PartialFieldEmb ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ L' := ⟨c.tr u, fun _ _ _ => c.tr_perm ..⟩
  have : φ (Θ.tr t X) = c.tr (posFlow.of t) (φ X) := by
    refine fieldOf_ext (φ.toFieldEmbedding.compPartialFieldEmb (Θ.tr t)) ((T _).comp (φ.toFieldEmbedding.toPartialFieldEmb Θ.field) alg) le_rfl le_rfl
      (fun n => (congrArg (φ ·) (Θ.tr_neutral _ n)).trans (c.tr_const (k _ _ n)).symm) (fun s => show φ _ = c.tr _ (φ _) from ?_) m
    simpa [e] using (c.tr_code (posFlow.of t) (posFlow.of s)).symm
  obtain ⟨b', h⟩ := c.bundle_translate_and_height (X := φ X) (alg m) (φ.bdl_iff.2 b) (posFlow.of t)
  rw [← this] at b' h
  exact ⟨φ.bdl_iff.1 b', by rwa [φ.ht_eq (φ.bdl_iff.1 b'), φ.ht_eq b] at h⟩

theorem bundle_transport (t) (m : Θ.field X) (b : Bdl X) : Bdl (Θ.tr t X) := (Θ.bdl_tr_and_ht_tr t m b).1
theorem ht_tr (t : Posn) (m : Θ.field X) (b : Bdl X) : ht (Θ.tr t X) = exp t.1 * ht X := (Θ.bdl_tr_and_ht_tr t m b).2
theorem bdl_flow_iff (m : Θ.field X) : Bdl (Θ.tr t X) ↔ Bdl X := ⟨fun b => Θ.tr_neg_tr t m ▸ Θ.bundle_transport _ (Θ.tr_mem t m) b, Θ.bundle_transport t m⟩

end RankTwoForms.Integers.Theta

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) {X : L.Sub ι}

theorem mem_of_alg (a : Q.curve.Alg X) : Θ.field X :=
  Q.curve.alg_le Θ.field.closed (fun _ _ _ c => Θ.neutral_mem (Q.curve.C.neutral c)) (fun g z => Θ.field.perm_mem g (Q.code z ▸ Θ.mem _)) a

theorem tr_eq_curve_tr (t) (a : Q.curve.Alg X) : Θ.tr t X = Q.curve.tr (posFlow.of t) X := by
  refine Q.curve.alg_ext ((Θ.tr t).toPartialRankEmbedding.restrict fun _ _ _ => Q.mem_of_alg) _
    (fun X c => (Θ.tr_neutral t (Q.curve.C.neutral c)).trans (Q.curve.tr_const c).symm) (fun g z => show Θ.tr t _ = _ from ?_) a
  rw [Curve.tr_perm, Curve.tr_code, Q.code, Q.code, (Θ.tr t).map_perm g (Θ.mem _), Θ.tr_code]; rfl

end RankTwoForms.Square
