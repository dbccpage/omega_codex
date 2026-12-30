import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails
import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.MaassForms.Variety.Hull.Map
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Maass Maass.Norms Filter Topology

section
variable {L L' : Lin} [World L] [World L'] {N A Z : L.Sub Unit} {N' A' : L'.Sub Unit} {D u v c ε : ℝ}

private theorem exists_move (p : 0 ≤ u) (q : 0 ≤ v) (n : Neutral N) (l : A ≤ N) (h : skewHt u v A < c) :
    ∃ B, Bdl B ∧ B ≤ N ∧ SlopesGe 0 ⊥ B (-v) ∧ ht B + u * exc B A + v * exc A B ≤ c := by
  have : Nonempty {B : L.Sub Unit // Bdl B} := ⟨⊤, by simp⟩
  obtain ⟨⟨Z, z⟩, h⟩ := exists_lt_of_ciInf_lt h
  have le := peak_le (Z ⊓ N) v
  have e := h0_eq_peak (Z ⊓ N) v
  refine ⟨_, subbundle_peak _ v, le.trans inf_le_right, slopesGe_zero.2 fun X x _ k => by linarith [le_h0_bot x (k.trans le) v], ?_⟩
  have a := excess_triangle₄ A (Z ⊓ N) (peak (Z ⊓ N) v)
  rw [excess_of_ge₂ le, show exc A (Z ⊓ N) = exc A Z by rw [inf_comm, Hulls.excess_inf_right_of_le₂ l]] at a
  linarith [le_h0_bot (Bdl.inf z n.1) le_rfl v, ht_inf_neutral z n, mul_le_mul_of_nonneg_left a q,
    mul_le_mul_of_nonneg_left (excess_mono₃ (le.trans inf_le_left) (le_refl A)) p]

private theorem skew_even (h : IsEven N A D (ε ^ 2 * u) (ε ^ 2)) (n : Neutral N) (d0 : 0 ≤ D) (d : D ≤ u) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) :
    skewHt (D + 2 * ε * u) (2 * ε * u) (N ⊓ A) ≤ (D + 5 * ε ^ 2 * u) * exc N A ∧ (D - 4 * ε ^ 2 * u) * exc N A ≤ skewHt (D + ε * u) (ε * u) (N ⊓ A) := by
  obtain ⟨B, b, l, near, low, mean⟩ := h
  have u0 := d0.trans d
  have s : IsSubbundlePair B N := ⟨b, n.1, l⟩
  have e := h0_sub_h1 B N (-D)
  rw [n.2, show rk N - rk B = exc N A + exc (N ⊓ A) B - exc B (N ⊓ A) by linarith [excess_eq_rank_sub_rank_inf₂ N A, excess_swap₂ B (N ⊓ A)]] at e
  replace near := mul_le_mul_of_nonneg_left near u0
  rw [dist_eq_excess_add_excess] at near
  generalize N ⊓ A = K at *
  have x := exc_nonneg B K
  have y := exc_nonneg K B
  have w := mul_le_mul_of_nonneg_right e1 (mul_nonneg u0 (add_nonneg x y))
  have dx := mul_le_mul_of_nonneg_right d x
  have dy := mul_le_mul_of_nonneg_right d y
  have z : 0 ≤ ε ^ 2 * u * exc N A := mul_nonneg (by positivity) (exc_nonneg ..)
  refine ⟨(skewHt_le (by positivity) (by positivity) b _).trans (by linarith [h1_nonneg s (-D), mul_nonneg u0 x]), le_skewHt fun Z k => ?_⟩
  have k' := Bdl.inf k n.1
  have h₁ := slopesGe_zero.1 low (Z ⊓ N ⊓ B) (Bdl.inf k' b) bot_le inf_le_right
  have h₂ := le_h0' (Bdl.sup k' b) le_sup_right (sup_le inf_le_right l) (-D)
  have h₃ : rk (Z ⊓ N ⊔ B) - rk B ≤ exc Z K + exc K B := (excess_mono₃ inf_le_left le_rfl).trans (excess_triangle₄ ..)
  have h₄ : ε * (rk B - rk (Z ⊓ N ⊓ B)) ≤ exc B K + exc K Z := by
    rw [inf_assoc, inf_of_le_right l, inf_comm, ← excess_eq_rank_sub_rank_inf₂]; exact (mul_le_of_le_one_left (exc_nonneg ..) e1).trans (excess_triangle₄ ..)
  linarith [ht_sup_add_inf k' b, ht_inf_neutral k n, mul_le_mul_of_nonneg_left h₃ d0, mul_le_mul_of_nonneg_left h₄ (mul_nonneg e0 u0), h0_nonneg s (-D),
    mul_nonneg (mul_nonneg e0 u0) (add_nonneg y (exc_nonneg Z K)), mul_nonneg u0 y]

theorem isEven_of_skew (h : IsEven N A D (ε ^ 2 * u) (ε ^ 2)) (n : Neutral N) (n' : Neutral N') (d0 : 0 ≤ D) (d : D < u) (e0 : 0 < ε) (e1 : ε ≤ 1)
    (p : 0 < exc N' A') (r : exc N A = exc N' A') (same : ∀ u > 0, ∀ v > 0, skewHt u v (N ⊓ A) = skewHt u v (N' ⊓ A')) : IsEven N' A' D (66 * ε * u) (10 * ε) := by
  have u0 := d0.trans_lt d
  obtain ⟨hi, lo⟩ := skew_even h n d0 d.le e0.le e1
  rw [r, same _ (by positivity) _ (by positivity)] at hi lo
  obtain ⟨B, b, l, low, cost⟩ := exists_move (c := (D + 6 * ε ^ 2 * u) * exc N' A') (by positivity) (by positivity) n' inf_le_left (hi.trans_lt (by gcongr; norm_num))
  replace lo {X} (x : Bdl X) := lo.trans (skewHt_le (by positivity) (by positivity) x _)
  have q := mul_pos e0 u0
  have near : exc B (N' ⊓ A') + exc (N' ⊓ A') B ≤ 10 * ε * exc N' A' := le_of_mul_le_mul_left (by linarith [lo b]) q
  have rank : rk N' - rk B = exc N' A' + exc (N' ⊓ A') B - exc B (N' ⊓ A') := by linarith [excess_eq_rank_sub_rank_inf₂ N' A', excess_swap₂ B (N' ⊓ A')]
  refine ⟨B, b, l, near, fun X x a c => (low X x a c).trans' (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 (rk_mono c))), ?_⟩
  generalize N' ⊓ A' = K at *
  have x := exc_nonneg B K
  have y := exc_nonneg K B
  have w := mul_le_mul_of_nonneg_right e1 p.le
  have w' := mul_le_mul_of_nonneg_left w q.le
  have : h0 B N' (-D) ≤ 21 * ε * u * exc N' A' := h0_le' b l fun X k a c => by
    linarith [lo k, mul_le_mul_of_nonneg_left (excess_of_ge₂ a ▸ excess_triangle₄ X B K) (add_nonneg d0 q.le), mul_le_mul_of_nonneg_left (excess_mono₃ (le_refl K) a) q.le,
      mul_le_mul_of_nonneg_left (show rk X - rk B ≤ 11 * exc N' A' by linarith [rk_mono c]) q.le, mul_nonneg q.le (add_nonneg x y)]
  have e := h0_sub_h1 B N' (-D)
  rw [n'.2, rank] at e
  linarith [lo b, mul_le_mul_of_nonneg_left near (add_pos q u0).le, mul_le_mul_of_nonneg_right d.le y, mul_nonneg u0.le x]

end

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} {ι : Type} [Finite ι] {X Y : Sys Ω}

private theorem ht_le_iff_pack {k F : SubField Ω} {Φ : Ω.Sub (ι ⊕ Unit)} {Y} (h : Height k F) (p : IsPacking Φ) (c : k Φ) (y : F Y) (i : Indep Y Φ) (t : ℝ) :
    Bdl (h.emb Y) ∧ ht (h.emb Y) ≤ t ↔ ∀ Λ : ℕ, tiltHt Λ (h.emb (pack Φ Y)) ≤ t / Nat.card ι := by
  have := p.nonempty
  have e : Bdl (h.emb (pack Φ Y)) ↔ Bdl (h.emb Y) := by
    rw [Change.emb_pack _ (h.le c) y]
    exact ⟨IsPacking.bundle_of_bundle_pack (Change.isPacking_emb h.emb (h.le c) p) (h.neutral c) (h.indep y (h.le c) i), Class.pack _ (h.neutral c).1⟩
  rw [← Change.ht_le_iff, e, le_div_iff₀' (Nat.cast_pos.2 Nat.card_pos)]
  exact and_congr_right fun b => by rw [Change.ht_pack h p c y i b]

private theorem tilt_of_skew {L L' : Lin} [World L] [World L'] {A : L.Sub Unit} {A' : L'.Sub Unit} {Λ : ℝ} (l : 0 ≤ Λ)
    (h : 0 < Λ → 0 < Λ → skewHt Λ Λ A' = skewHt Λ Λ A) : tiltHt Λ A' = tiltHt Λ A := by
  obtain rfl | p := l.eq_or_lt
  · simp
  · simpa only [skewHt_self] using h p p

namespace Change

@[simps! toPartialFieldEmb] def ofSkew (e : PartialFieldEmb V.field Ω') (const : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, V.const X → V'.const (e X))
    (field : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, V.field X → V'.field (e X))
    (generate : ∀ {F : SubField Ω'}, V'.const ≤ F → (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), V.field X → F (e X)) → V'.field ≤ F)
    (hull : ∀ {ι : Type} [Finite ι] {N A : Ω.Sub ι} {Λ : ℝ}, V.const N → V.field A → 0 ≤ Λ → Maass.rawHull V'.const Λ (e N) (e A) = Maass.rawHull V.const Λ N A)
    (skew : ∀ {X : Ω.Sub Unit} {u v : ℝ} (i), V.field X → 0 < u → 0 < v → skewHt u v ((V'.height i).emb (e X)) = skewHt u v ((V.height i).emb X)) : Change V V' :=
  have h {ι : Type} [Finite ι] {X : Ω.Sub ι} (i) (x : V.field X) (t : ℝ) :
      Bdl ((V'.height i).emb (e X)) ∧ GaussianFoundations.ht ((V'.height i).emb (e X)) ≤ t ↔ Bdl ((V.height i).emb X) ∧ GaussianFoundations.ht ((V.height i).emb X) ≤ t := by
    cases isEmpty_or_nonempty ι
    · simp [show X = ⊥ from le_bot_iff.1 fun _ _ => Lin.Sub.mem_bot.2 (Subsingleton.elim ..)]
    obtain ⟨Φ, p, c, d⟩ := V.exists_indep_packing ι X
    rw [ht_le_iff_pack _ p c x d, ht_le_iff_pack _ (isPacking_emb e (V.le c) p) (const c) (field x) (e.toPPoint.indep x (V.le c) d), ← emb_pack e (V.le c) x]
    exact forall_congr' fun Λ => by rw [tilt_of_skew Λ.cast_nonneg (skew i (Class.pack _ (V.le c) x))]
  ⟨e, const, field, generate, hull, fun i x => ⟨fun b => ((h i x _).1 ⟨b, le_rfl⟩).1, fun b => ((h i x _).2 ⟨b, le_rfl⟩).1⟩,
    fun i x b => have k := (h i x _).2 ⟨b, le_rfl⟩; k.2.antisymm ((h i x _).1 ⟨k.1, le_rfl⟩).2, skew⟩

variable (V) in
@[simps toPartialFieldEmb] def refl : Change V V := ⟨.refl _, id, id, fun _ h => h, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

@[simp] theorem refl_sys (X) : (refl V).sys X = X := X.sys_source

variable (e : Change V V') {Λ D u ε : ℝ}

protected theorem tiltHt {X : Ω.Sub Unit} (i) (x : V.field X) (l : 0 ≤ Λ) : tiltHt Λ ((V'.height i).emb (e X)) = tiltHt Λ ((V.height i).emb X) := tilt_of_skew l (e.skew i x)

theorem over_sys (x : X.Over V.const V.field) : (e.sys X).Over V'.const V'.field := x.map _ V.le (fun _ => e.const) fun _ => e.field

theorem hull_sys (x : X.Over V.const V.field) (l : 0 ≤ Λ) : (e.sys X).hull V'.const Λ = X.hull V.const Λ :=
  (Sys.hull_sys ..).trans (congrArg₂ _ (e.rawHull x.source x.kernel l) (e.exc_apply_apply (V.le x.source) x.kernel))

theorem tilt_sys (i) (x : X.Over V.const V.field) (l : 0 ≤ Λ) : (V'.height i).tilt (e.sys X) Λ = (V.height i).tilt X Λ := by
  have n := V.le x.source
  have a := x.kernel
  refine (Height.tilt_sys _ (e.field n) (e.field a) _).trans (congrArg₂ _ ?_ (e.exc_apply_apply n a))
  rw [← PHom.map_inf _ (e.field n) (e.field a), ← PHom.map_inf _ n a, e.tiltHt i (Class.inf _ n a) l]

theorem even_sys {i} (x : X.Over V.const V.field) (h : (V.height i).Even X D (ε ^ 2 * u) (ε ^ 2)) (d0 : 0 ≤ D) (d : D < u) (e0 : 0 < ε) (e1 : ε ≤ 1) :
    (V'.height i).Even (e.sys X) D (66 * ε * u) (10 * ε) := by
  have n := V.le x.source
  have a := x.kernel
  refine (Height.even_sys _ (e.const x.source) (e.field a)).2 (isEven_of_skew h (Height.neutral _ x.source) (Height.neutral _ (e.const x.source)) d0 d e0 e1
    (x.pos.trans_eq ?_) ?_ fun u p v q => ?_)
  iterate 2 simp [n, a, e.field, Sys.rank]
  simpa [n, a, e.field] using (e.skew i (Class.inf _ n a) p q).symm

end Change
end RankTwoForms
