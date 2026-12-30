import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Zeros.PeriodicPoints.OrbitPiece
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Packing

noncomputable section
namespace QuaternionForms.Global.Export.Triangle
open GaussianFoundations Lin.Sub GaussianFoundations.Rules Filter Topology
open Sheaf (sheaf)
open Places (val)
variable {Λ : Lin} [World Λ] {Z : GaussianFoundations.Flow} (c : Curve Λ Z) {k w : ℕ} {s : Equiv.Perm Site} {A A' B C P : Z → ℝ}

theorem pack_Γ {ι : Type} [Finite ι] {Φ : Λ.Sub (ι ⊕ Unit)} {B : Λ.Sub ι} (h : IsPacking Φ) (m : c.C Φ) (o : On c.σ.sitesᶜ Φ) (a : c.Alg B)
    (b : Bdl B) (o' : On c.σ.sitesᶜ B) : pack (packAlong _ Φ) (c.σ.Γ k (sheaf B)) = (c.σ.Γ k (sheaf (pack Φ B))).reindex (.prodPUnit _) := by
  have Γ {κ : Type} [Finite κ] (f : Mat _ κ) {B : Λ.Sub κ} (a : c.Alg B) (b : Bdl B) (o' : On c.σ.sitesᶜ B) :
      c.σ.Γ k (sheaf (B.comap f ⊓ Φ)) = (c.σ.Γ k (sheaf B)).comap (f.right _) ⊓ Φ.right _ := by
    have d := c.σ.dom_sheaf (c.reg_of_alg a) o'
    rw [Sheaf.sheaf_inf (Class.comap _ b) (c.C.bundle_of_constant m), Sheaf.sheaf_comap _ b, c.σ.Γ_inf_const (Class.comap _ d) m o, c.σ.Γ_comap _ _ d]
  have e : B.comap .fst ⊓ Φ = (pack Φ B).comap .snd ⊓ Φ := Lin.Sub.ext fun x => and_congr_left fun (m : x ∈ Φ) => by
    simpa using (h.packs.mem_pack_iff (X := B) (x := fun i => x (.inl i)) (y := fun i => x (.inr i)) (by convert m; ext (_ | _) <;> rfl)).symm
  have e := congrArg (fun X => c.σ.Γ k (sheaf X)) e
  rw [Γ _ a b o', Γ _ (Class.pack _ (c.alg_of_const m) a) (Class.pack _ (c.C.bundle_of_constant m) b) (Class.pack _ o o')] at e
  refine (h.along _).pack_eq fun x y m => ?_
  rw [mem_packAlong] at m
  simpa [m] using SetLike.ext_iff.1 e fun p => Sum.elim (fun i => x (p.1, i)) (fun _ => y p.1) p.2

variable (k w s)

def inner (P : Z → ℝ) : Λ.Sub (Fin k × Fin w) := (c.K k P).left _

def outer (P : Z → ℝ) : Λ.Sub (Fin k × Fin w) := (perm s (c.K w P)).right _

def diag (P : Z → ℝ) : Λ.Sub (Fin k × Fin w) := c.σ.Γ k (sheaf (perm s (c.K w P)))

structure Packed where
  (F H : Rules.Factor c.square)
  Φ : Λ.Sub (Fin k × Fin w ⊕ Unit)
  packing : IsPacking Φ
  const : c.C Φ
  off : On (c.σ.sites ∪ s '' c.σ.sites)ᶜ Φ
  width_F : F.width = k
  width_H : H.width = w
  disjoint : Disjoint H.sites F.sites
  inner (P : Z → ℝ) : pack Φ (inner c k w P) = F.K P
  outer (P : Z → ℝ) : pack Φ (outer c k w s P) = H.K P
  diag {P : Z → ℝ} : c.square.Fin P → pack Φ (diag c k w s P) = F.Γ (H.K P)

def both : Class Λ := c.Alg ⊓ On (c.σ.sites ∪ s '' c.σ.sites)

variable {c k w s}

theorem both_inner : both c s (inner c k w P) := Class.left _ ⟨c.alg_K k P, On.inl (c.on_K ..)⟩
theorem both_outer : both c s (outer c k w s P) := Class.right _ ⟨c.alg_perm.2 (c.alg_K w P), On.inr (On.image (c.on_K ..) _)⟩
theorem both_diag : both c s (diag c k w s P) := ⟨c.alg_of_const (c.σ.const_Γ ..), c.σ.on_Γ (Sheaf.lies_sheaf (On.image (c.on_K ..) _))⟩

theorem isBundle_kernel₂ (f : c.square.Fin P) (p : 0 < w) : Bdl (c.K w P) := by
  obtain ⟨g, rfl, -⟩ := exists_frame c p Set.countable_empty
  exact g.packing.bundle_of_bundle_pack (c.C.neutral g.const) (g.indep (g.off (c.on_K ..))) (g.factor.bundle_kernel_of_finite f)

theorem nonempty_packed (far : Disjoint c.σ.sites (s '' c.σ.sites)) (p : 0 < k) (q : 0 < w) : Nonempty (Packed c k w s) := by
  obtain ⟨f, rfl, d⟩ := exists_frame c p (c.σ.countable.union (c.σ.countable.image s))
  obtain ⟨g, rfl, D⟩ := exists_frame c q (f.factor.countable.preimage s.injective)
  let H := g.factor.copy s
  have K P : H.K P = pack (perm s g.Φ) (perm s (c.K g.k P)) := Hom.map_pack _
  have D : Disjoint f.sites H.sites := by
    refine Disjoint.mono_right (Set.image_union ..).le (Set.disjoint_union_right.2 ⟨?_, (Set.disjoint_image_left.2 D).symm⟩)
    exact Set.disjoint_union_left.2 ⟨far, d.mono_right Set.subset_union_right⟩
  have on : On H.sites (perm s g.Φ) := On.image (On.inr g.on) _
  have off := On.mono (On.compl on D) f.sub_σ
  have p₂ := g.packing.perm s
  have m₂ := (c.const_perm (g := s)).2 g.const
  obtain ⟨Φ, h, m, e⟩ := Moduli.Germ.exists_product f.packing p₂ (On.indep (On.inr f.on) on D)
  refine ⟨f.factor, H, Φ, h, m c.C.toClass f.const m₂, m _ (On.compl f.on d.symm) ?_, rfl, rfl, D.symm, fun P => ?_, fun P => ?_, fun {P} b => ?_⟩
  · rw [Set.compl_union]
    exact On.inter off (On.compl (On.image g.on _) (Set.disjoint_image_of_injective s.injective g.disjoint.symm))
  · rw [e, inner, p₂.pack_left ⟨_, c.on_K .., off⟩]; rfl
  · rw [e, outer, p₂.pack_right, ← K, f.packing.packs.pack_pow (On.indep (On.inr f.on) (H.on_K P) D), pow_unit]
  · have b := (subbundle_perm_iff s).2 (isBundle_kernel₂ b q)
    rw [e, diag, pack_Γ c p₂ m₂ off (c.alg_perm.2 (c.alg_K _ P)) b (On.compl (On.image (c.on_K ..) _) far), ← K]
    exact (f.Γ_eq ⟨⟨H.reg_K P, On.compl (H.on_K P) D⟩, K P ▸ Class.pack _ (c.C.bundle_of_constant m₂) b⟩ le_rfl rfl).symm

namespace Packed
variable (J : Packed c k w s) {X Y : Λ.Sub (Fin k × Fin w)}

theorem indep (x : both c s X) : Indep X J.Φ := ⟨_, x.2, J.off⟩

theorem sup (x : both c s X) (y : both c s Y) : pack J.Φ (X ⊔ Y) = pack J.Φ X ⊔ pack J.Φ Y := J.packing.packs.pack_sup (J.indep x).base (J.indep y).base

theorem rk_eq (x : both c s X) : rk X = k * w * rk (pack J.Φ X) := by
  obtain ⟨i, j⟩ := J.packing.nonempty
  have := i.pos; have := j.pos
  rw [J.packing.rk_pack (J.indep x)]; simp; field_simp

theorem excess_value₂ (x : both c s X) (y : both c s Y) (v) : exc (val v X) (val v Y) = k * w * exc (val v (pack J.Φ X)) (val v (pack J.Φ Y)) := by
  obtain ⟨i, j⟩ := J.packing.nonempty
  have := i.pos; have := j.pos
  have h := ((c.place v).isPacking J.const J.packing).excess_pack_eq_div_card ((c.place v).indep x.1 (c.alg_of_const J.const) (J.indep x))
    ((c.place v).indep y.1 (c.alg_of_const J.const) (J.indep y))
  rw [← PPoint.map_pack _ J.const J.packing x.1 (J.indep x), ← PPoint.map_pack _ J.const J.packing y.1 (J.indep y)] at h
  simp only [Curve.place_apply] at h
  rw [h]; simp; field_simp

end Packed

variable (far : Disjoint c.σ.sites (s '' c.σ.sites))
include far

theorem diag_le (f : c.square.Fin P) (b : IsProfile B) (q : IsProfile C) (fits : Fits c.square.box P B C) :
    diag c k w s P ≤ inner c k w C ⊔ outer c k w s B := by
  obtain _ | ⟨⟨i, j⟩⟩ := isEmpty_or_nonempty (Fin k × Fin w)
  · exact fun x _ => Subsingleton.elim 0 x ▸ zero_mem _
  obtain ⟨J⟩ := nonempty_packed far i.pos j.pos
  rw [← J.packing.packs.pack_le_iff (J.indep both_diag).base (J.indep (Class.sup _ both_inner both_outer)).base J.packing.base_ne_bot,
    J.sup both_inner both_outer, J.inner, J.outer, J.diag f, sup_comm]
  simpa using Factor.triangle J.disjoint f.1 b q fits .zero .zero

theorem tower {A'' : Z → ℝ} (a : c.square.Fin A) (a' : c.square.Fin A') (a'' : IsProfile A'') (q : IsProfile C) (p : c.square.Fin P)
    (b : c.square.Fin B) (le : A' ≤ A + C) (fits : Fits c.square.box P B (Z.adj C)) (pos : 0 < w) {ε} (h : 0 < ε) : ∀ᶠ k in atTop, ∀ v,
      rk (outer c k w s P ⊓ inner c k w A ⊔ (diag c k w s B ⊔ inner c k w A')) ≤
        rk (val v (diag c k w s B) ⊔ val v (inner c k w A'')) + ((w - rk (c.K w B)) * (mass A'' - mass A') + ε) := by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, ε = δ * (mass A'' + 2) := by
    have := mass_nonneg a''
    exact ⟨ε / (mass A'' + 2), by positivity, by field_simp⟩
  obtain ⟨H, e, -⟩ := c.square.exists_factor_eq Set.countable_empty pos
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0, (t.atTop_div_const two_pos).eventually_gt_atTop (mass A'), t.eventually_ge_atTop (mass A''),
    (((tendsto_h1 (Cross.isSubbundlePair_bot₂ (H.bundle_kernel_of_finite b))).comp (t.atTop_div_const two_pos)).const_mul (w : ℝ)).eventually_le_const (u := δ) (by simpa),
    c.enough_sections (c.reg_of_alg (c.alg_perm.2 (c.alg_K w B))) ((subbundle_perm_iff s).2 (isBundle_kernel₂ b pos)) (On.compl (On.image (c.on_K ..) _) far) d]
    with k n l l' small enough v
  obtain ⟨J⟩ := nonempty_packed far n pos
  have w0 : (0 : ℝ) < w := by simpa
  have same : h1 ⊥ (J.H.K B) = h1 ⊥ (H.K B) := by
    have s₁ := Cross.isSubbundlePair_bot₂ (H.bundle_kernel_of_finite b); have s₂ := Cross.isSubbundlePair_bot₂ (J.H.bundle_kernel_of_finite b)
    ext u
    rw [h1_eq_integral s₁, h1_eq_integral s₂, slopes_eq s₂ (integrable_slopes s₁) fun u => mul_left_cancel₀ w0.ne' ?_]
    have h₁ := H.h0_K b.1 u; have h₂ := J.H.h0_K b.1 u
    rw [e] at h₁; rw [J.width_H] at h₂; rw [← h0_eq_integral s₁, h₁, h₂]
  have h₁ := Cross.tower J.disjoint a a' q p b le fits (J.width_F ▸ l)
  have h₂ := Cross.tower_corank J.disjoint a'.profile b (by linarith [J.width_F, mass_nonneg a'.profile])
  have h₃ := enough v _ (val v (c.K k A'')) (On.compl (On.image (c.on_K ..) _) far) (Places.on_val v (c.on_K ..))
  have r : rk (c.K w B) = w * rk (J.H.K B) := by rw [c.rk_K b.profile, ← J.width_H, J.H.rk_K b.profile]; rfl
  have r' : rk (c.K k A'') = k - mass A'' := (c.rk_K a'' k).trans (max_eq_left (sub_nonneg.2 l'))
  have m₁ : both c s (outer c k w s P ⊓ inner c k w A) := Class.inf _ both_outer both_inner
  have m₂ : both c s (diag c k w s B ⊔ inner c k w A') := Class.sup _ both_diag both_inner
  rw [J.rk_eq (Class.sup _ m₁ m₂), J.sup m₁ m₂, J.sup both_diag both_inner, J.packing.packs.pack_inf, J.inner, J.inner, J.outer, J.diag b]
  simp only [exc, same, J.width_F, Fibres.corank, rk_left, Spec.rk_eq, Emb.rk_eq, Nat.card_fin, r, r', diag, inner, Lax.map_left, Function.comp] at *
  linear_combination (w : ℝ) * (h₁ + h₂) + h₃ + small

end QuaternionForms.Global.Export.Triangle
