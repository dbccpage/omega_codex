import Gln.GaussianModel.LanglandsGroup.LowPoint.WeightedPrimes
import Gln.GaussianModel.LanglandsGroup.Lattice.SheafApproximation
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.RegularTwists
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport

namespace LanglandsGroupTheory.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Motives.GaloisCurveConstruction Filter Topology MeasureTheory

variable {L D : Lin} [World L] [Sheaves L] [Places L] [World D] {Z : Flow} {J E : L.Place → ℝ}

structure Stands (φ : Ext L D) (V : D.Div) (J : L.Place → ℝ) : Prop where
  degree_eq₂ : ddeg V = ∫ v, J v
  lenAt_eq {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : Bdl X → lenAt V f (φ X) = lenMod J ((sheaf X).map f)

variable (L) in
theorem exists_linear : ∃ (D : Lin) (_ : World D) (φ : Ext L D) (u : (L.Place → ℝ) → D.Div), φ.Keeps ∧
    ((Neutral : Class L).HasSwaps → (Neutral : Class D).HasSwaps) ∧ ∀ J, Divisible J → Stands φ (u J) J ∧ (∀ t : ℝ, u (t • J) = t • u J) ∧
      ∀ E, Divisible E → u (J + E) = u J + u E ∧ u (J ⊔ E) = u J ⊔ u E := by
  classical
  let u J : named L := if h : J ∈ signed L then ⟨(J ·.2), J, h, .self J⟩ else 0
  have e {J} (h : J ∈ signed L) : u J = ⟨(J ·.2), J, h, .self J⟩ := dite_eq_left h
  have len {J : L.Place → ℝ} (j : Divisible J) {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} (b : Bdl X) := newVol_graph j f b zero_le_one
  simp only [one_smul] at len
  refine ⟨L, regularTwistWorld L, @Ext.mk L L _ _ _ (newDegrees L) (.id L) .rfl (fun _ => rfl) toNamedDiv (fun U V => Subtype.ext (funext fun x => (point x).2 U V))
    degree_toNamedDiv newVol_toNamedDiv fun _ _ => rfl, u, fun ι _ V w a m R' R _ h X b => ?_, id, fun J j => ⟨?_, fun t => ?_, fun E k => ⟨?_, ?_⟩⟩⟩
  · have := h X b; rw [deg, ← newVol_toNamedDiv] at this; exact this
  · rw [e j.mem]
    exact @Stands.mk L L _ _ _ (regularTwistWorld L) _ _ _ (integral_congr_ae ((names_self_value (newDiv j)).unique (.self J))) fun f _ b => len j f b
  · rw [e j.mem, e (Submodule.smul_mem _ t j.mem)]; rfl
  · rw [e j.mem, e k.mem, e (add_mem j.mem k.mem)]; rfl
  · rw [e j.mem, e k.mem, e (sup_mem_signed j.mem k.mem)]; rfl

namespace Stands
variable {φ : Ext L D} {V V' : D.Div} {F : SubField L}

theorem excessLength_eq (h : Stands φ V J) (j : Divisible J) (X Y : L.Sub Unit) : excessLength V (φ X) (φ Y) = excMod J X Y := by
  refine congrFun (Continuous.ext_on (Degrees.dense.prod Degrees.dense) (f := fun p : L.Sub Unit × L.Sub Unit => excessLength V (φ p.1) (φ p.2))
    (by unfold excessLength; fun_prop) (continuous_excMod j.regular.integrable j.regular.nonneg continuous_fst continuous_snd) fun p ⟨x, y⟩ => ?_) (X, Y)
  simp only [excessLength, excMod_eq j.regular.integrable j.regular.nonneg x y, ← Lax.map_prod, h.lenAt_eq _ (Bdl.prod x y), sheaf_prod x y,
    ← Lin.Sub.sup_eq_map, h.degree_eq₂, Emb.rk_eq, mul_comm]

theorem divOver (h : Stands φ V J) (k : Stands φ V' E) (e : J =ᵐ[volume] E) (o : DivOver (F.image φ.toFieldEmbedding) V') : DivOver (F.image φ.toFieldEmbedding) V := by
  intro ε p
  obtain ⟨κ, _, f, B, m, n⟩ := o ε p
  refine ⟨κ, ‹_›, f, B, m, n.bdl, n.le_rk, ?_, by rw [h.degree_eq₂, integral_congr_ae e, ← k.degree_eq₂]; exact n.ht_le⟩
  obtain ⟨X, -, rfl⟩ := m
  have b := φ.bdl_iff.1 n.bdl
  exact (((h.lenAt_eq f b).trans (lenMod_congr e _)).trans (k.lenAt_eq f b).symm).trans_le n.lenAt_le

end Stands

variable (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

variable (D) in
structure Twists where
  ext : Ext L D
  keeps : ext.Keeps
  swaps : (Neutral : Class L).HasSwaps → (Neutral : Class D).HasSwaps
  V : (Z → ℝ) → D.Div
  add {φ ψ} : IsBump φ → IsBump ψ → V (φ + ψ) = V φ + V ψ
  smul {ψ} (t : ℝ) : IsBump ψ → V (t • ψ) = t • V ψ
  sup {φ ψ} : IsBump φ → IsBump ψ → V (φ ⊔ ψ) = V φ ⊔ V ψ
  tendsto {ψ} : IsBump ψ → Tendsto (fun t => ddeg (V (Z.shift (Z.real t)⁻¹ ψ))) atTop (𝓝 (mass ψ))
  fermat {β χ Ψ} {k : ℕ} : IsBump β → IsBump χ → IsBump Ψ → Composes β χ Ψ → mass Ψ < k → excessLength (V χ) (ext (c.kernel k Ψ)) (ext (c.kernel k β)) = 0
  central {ψ} {F : SubField L} : IsBump ψ → (∀ u z, ψ (u * z) = ψ (z * u)) → (∀ p ⦃t : ℝ⦄, 0 ≤ t → SteinbergRankThree.Constants.Regular F (t • c.ord p)) →
    DivOver (F.image ext.toFieldEmbedding) (V ψ)

theorem exists_twists [Crossings.Arith c] (lie : Z.Lie) : ∃ (D : Lin) (_ : World D), Nonempty (Twists D c) := by
  obtain ⟨w⟩ := nonempty_weights c lie
  obtain ⟨D, _, φ, u, keeps, swaps, h⟩ := exists_linear L
  have k {g} (b : IsBump g) := h _ (w.divisible b)
  refine ⟨D, ‹_›, ⟨φ, keeps, swaps, fun g => u fun v => g (w.τ v) * w.W v, fun a b => ?_, fun t a => ?_, fun a b => ?_, fun {ψ} b => ?_,
    fun b x q co m => ?_, fun {ψ F} b central reg => ?_⟩⟩
  · exact (congrArg u (funext fun _ => add_mul ..)).trans ((k a).2.2 _ (w.divisible b)).1
  · exact (congrArg u (funext fun _ => mul_assoc ..)).trans ((k a).2.1 t)
  · exact (congrArg u (funext fun v => max_mul_of_nonneg _ _ (w.nonneg v))).trans ((k a).2.2 _ (w.divisible b)).2
  · refine (w.tendsto b).congr fun t => ?_
    unfold Flow.shift
    simpa using (k (g := fun z => ψ (z * Z.real t)) ⟨fun z => b.nonneg (z * _), b.continuous.comp (continuous_mul_const _),
      b.compact.comp_homeomorph (.mulRight _)⟩).1.degree_eq₂.symm
  · exact ((k x).1.excessLength_eq (w.divisible x) ..).trans (w.fermat b x q co m)
  obtain ⟨s, a, n, e⟩ := w.central b central
  have d p : Divisible (a p • c.ord p) := fun t q => (reg p (mul_nonneg q (n p))).imp fun _ h => mul_smul t _ (c.ord p) ▸ h.2
  refine (k b).1.divOver (h _ (.sum d)).1 e ?_
  clear e
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, show u 0 = 0 by simpa using (h 0 .zero).2.1 0]; exact .zero
  | cons p s _ ih =>
    have pos {J} (j : Divisible J) (n : 0 ≤ J) : 0 ≤ u J := by
      rw [← sup_eq_left, ← show u 0 = 0 by simpa using (h 0 .zero).2.1 0, ← ((h J j).2.2 0 .zero).2, sup_eq_left.2 n]
    have nn p : 0 ≤ a p • c.ord p := smul_nonneg (n p) (Crossings.ord_nonneg c p)
    rw [Finset.sum_cons, ((h _ (d p)).2.2 _ (.sum d)).1]
    exact .add (.of_regular (reg p (n p)) φ (h _ (d p)).1.degree_eq₂ (h _ (d p)).1.lenAt_eq) ih (pos (d p) (nn p))
      (pos (.sum d) (Finset.sum_nonneg fun p _ => nn p))

namespace Twists
variable {c} (T : Twists D c) {φ ψ : Z → ℝ}

theorem inf_eq (a : IsBump φ) (b : IsBump ψ) (h : φ ⊓ ψ = 0) : T.V φ ⊓ T.V ψ = 0 := by
  refine add_right_cancel (b := T.V φ ⊔ T.V ψ) ?_
  rw [inf_add_sup, ← T.add a b, ← inf_add_sup, h, zero_add, zero_add, T.sup a b]

theorem nonneg (b : IsBump ψ) : 0 ≤ T.V ψ := (T.inf_eq ⟨le_rfl, continuous_const, .zero⟩ b (inf_eq_left.2 b.nonneg)).ge.trans inf_le_right

end Twists
end LanglandsGroupTheory.Low
