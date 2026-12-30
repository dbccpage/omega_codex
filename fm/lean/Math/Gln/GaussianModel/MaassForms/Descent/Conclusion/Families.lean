import Gln.GaussianModel.MaassForms.Descent.Conclusion.FieldChange
import Gln.GaussianModel.MaassForms.Descent.Conclusion.BasePoint
import Gln.GaussianModel.MaassForms.Descent.Conclusion.ScaleOne
import Gln.GaussianModel.MaassForms.Descent.Separation.Main
import Gln.GaussianModel.MaassForms.Descent.TameElements.Family

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology HaarGroup

variable {k k₀ Ω : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup}
  {P P' I : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] {C : Curve k G P} {C' : Curve Ω G P'} {j : SitedFieldEmbedding k₀ k}

namespace Coordinates

structure Elements (B : Coordinates C j I) (e : C.Ext C') (v : C'.Var) (A : I → ℤ → Ω.Sub Unit) : Prop where
  const_eq : v.const = e.emb.range
  frames : ∀ T ∈ C.frames, e.frame T ∈ v.frames
  rational (y) : v.Rational (e.pt y)
  bdl (i n) : v.Subbundle₃ (A i n)
  ht_le (i n) : v.ht (A i n) ≤ B.bound i * B.φ.q ^ n
  tendsto (i n) : Tendsto (fun y => dist (v.val (e.pt y) (A i n)) (e.emb (j (B.φ.pow n (B.value i y))))) (far G P) (𝓝 0)
  equicontinuous (i) : Equicontinuous v fun n => A i n

theorem exists_elements (B : Coordinates C j I) {e : C.Ext C'} {v : C'.Var} (c : v.const = e.emb.range) (f : ∀ T ∈ C.frames, e.frame T ∈ v.frames)
    (r : ∀ y, v.Rational (e.pt y)) : ∃ A, B.Elements e v A := by
  obtain ⟨x⟩ := Points.nonempty (G := G) (P := P)
  choose ρ m z s using B.algebraic
  choose A b h t using fun i n => (s i n).exists_bundle_tendsto (x := x) e v c.ge f (Set.subset_univ _)
  exact ⟨A, c, f, r, b, h, fun i n => by simpa [farIn] using t i n, fun i => HasSections.equicontinuous (x := x) (m := m i 0)
    (fun n => z i n (by simp) ▸ s i n) e v c.ge f (Set.subset_univ _) (fun n => b i n) fun n => t i n⟩

namespace Elements
variable {B : Coordinates C j I} {e : C.Ext C'} {v : C'.Var} {A} (h : B.Elements e v A) {x x' : P}
include h

theorem field (i n) : v.field (A i n) := v.mem_field_of_bdl (h.bdl i n)

theorem reads (x : P) (i n) : Reads v (e.emb.comp j) (e.pt x) (A i n) fun g => B.φ.pow n (B.value i (g • x)) :=
  ⟨h.field i n, by simpa [farAt_map _ e.injective, Function.comp_def] using (h.tendsto i n).comp (tendsto_farAt (G := G) x)⟩

theorem areCoordinates (g : B.Good x) : AreCoordinates v (e.emb.comp j) B.φ (e.pt x) A fun i g => B.value i (g • x) := by
  refine ⟨h.rational x, fun X => h.const_eq.symm ▸ e.emb.range_self _, fun i => ⟨h.reads x i, h.bdl i, ⟨_, h.ht_le i⟩, h.equicontinuous i⟩,
    (g.special e v h.const_eq h.frames h.rational).separates (h.rational x) (fun y n o => ?_) (by simpa using fun i => h.field i 0)⟩
  obtain ⟨y, rfl⟩ : y ∈ Set.range e.pt := o.elim (fun ⟨g, z⟩ => ⟨g • x, by simpa⟩) And.left
  obtain ⟨i, d⟩ := g.distinguishes y (by rintro rfl; exact n rfl)
    (by simpa only [MulAction.mem_orbit_iff, ← map_smul, e.injective.eq_iff] using o.imp_right And.right)
  refine ⟨_, ⟨i, rfl⟩, fun t => d ?_⟩
  have a := (h.reads y i 0).tendsto; have b := (h.reads x i 0).tendsto
  simp only [farAt_map _ e.injective, B.φ.pow_zero] at a b t
  have := ((a.mono_left inf_le_left).add (t.mono_left inf_le_right)).add (b.mono_left inf_le_right)
  rw [add_zero, add_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun g => by rw [← (e.emb.comp j).dist_eq, dist_comm (v.val _ _)]; exact dist_triangle4 ..) this

theorem symmetry {σ a l} (g : B.Good x) (s : B.Symmetry σ a x x' l) : ∃ (π : I ≃ I) (u : I → G), (∀ i, B.bound (π i) = l * B.bound i) ∧
    AreCoordinates v (e.emb.comp (j.comp σ)) B.φ (e.pt x') (fun i n => v.tr (u i) (A (π i) n)) fun i g => B.value i (a g • x) := by
  obtain ⟨π, p⟩ := s.permutes
  choose b u law using p
  refine ⟨π, u, b, h.rational x', fun X => h.const_eq.symm ▸ e.emb.range_self _, fun i => ⟨fun n => ⟨v.field_tr _ (h.field _ _), ?_⟩,
    fun n => v.subbundle_translate _ (h.bdl _ _), ⟨_, fun n => (v.ht_tr _ (h.field _ _)).trans_le (h.ht_le _ n)⟩,
    Equicontinuous.tr (h.equicontinuous _) (fun _ => h.bdl _ _) _⟩, ?_⟩
  · refine ((h.tendsto (π i) n).comp ((tendsto_smul_far (u i)).comp (tendsto_farAt (G := G) x'))).congr' ((law i).mono fun g z => ?_)
      |>.mono_left (farAt_map _ e.injective x').le
    simp only [Function.comp, z, v.val_tr _ _ (h.field _ _), map_smul, SitedFieldEmbedding.comp_apply, s.comm]
  · obtain ⟨c, rfl⟩ := MulAction.mem_orbit_iff.1 s.orbit
    rw [map_smul]
    refine (h.areCoordinates g).separates.translate (h.rational x) c ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨h.field _ _, u (π.symm i), π.symm i, by simp⟩

end Elements
end Coordinates

theorem forFamilies_of_theorem [Theorem] : ForFamilies where
  frames {k k₀} _ _ _ _ _ _ G P I _ _ C j B x w f g p := by
    obtain ⟨Ω, _, _, _, P', _, _, C', e, v, f', c, m, r⟩ := exists_full_var C
    obtain ⟨A, h⟩ := B.exists_elements c m r
    obtain ⟨U, u, rfl, o⟩ := (Theorem.out (h.areCoordinates g)).frames f' p
    obtain ⟨T, t, w, -, -, z⟩ := exists_frame_below f e u.1 fun ψ => (e.emb.comp j).range_le.2 (fun _ _ _ => e.emb.range_self _) (o ψ)
    exact ⟨T, t, w, fun ψ => by simpa [← z] using o ψ⟩
  orbits {k k₀} _ _ _ _ _ _ G P I _ _ C j B x y T f g g' t o ψ := by
    obtain ⟨Ω, _, _, _, P', _, _, C', e, v, f', c, m, r⟩ := exists_full_var C
    obtain ⟨A, h⟩ := B.exists_elements c m r
    have a := h.areCoordinates g
    have val (y : P) (g : G) : v.val (g • e.pt y) ((e.frame T).K (ψ.about v.pt)) = e.emb (T.K (ψ.about (g • y))) := by
      rw [v.val_K _ (m T t), ← map_smul, e.K_about t]
    have : rationalField v (e.emb.comp j).range (e.pt y) ((e.frame T).K (ψ.about v.pt)) := by
      refine (Theorem.out a).generate (SitedFieldEmbedding.range_le _ |>.2 fun _ _ X => ⟨v.const_le (a.const X), fun ε p => .of_forall fun g =>
        ⟨_, SitedFieldEmbedding.range_self _ X, by rw [v.val_const _ (a.const X), dist_self]; exact p.le⟩⟩)
        (fun i n => rationalField_tr (h.reads y i n).rationalField) (v.field_K (m T t) ψ) fun ε p => .of_forall fun g => ?_
      obtain ⟨X, z⟩ := j.range_apply.1 (o (ψ.about g))
      exact ⟨X, by simp [val, z, Divisor.about_about, p.le]⟩
    have := (Theorem.out (h.areCoordinates g')).values f' this.1 (fun ε p => ((this.2 ε p).mono fun g => by simp).frequently) 1
    rw [val] at this; simpa using this
  symmetry {k k₀} _ _ _ _ _ _ G P I _ _ C j B σ a x x' l f g s := by
    obtain ⟨Ω, _, _, _, P', _, _, C', e, v, f', c, m, r⟩ := exists_full_var C
    obtain ⟨A, h⟩ := B.exists_elements c m r
    obtain ⟨π, u, b, h'⟩ := h.symmetry g s
    obtain ⟨t, p, sc, fr⟩ := (Theorem.out (h.areCoordinates g)).symmetry a f'
      (by simpa only [farAt_map _ e.injective] using farAt_eq_comap a s.fix_iff) h'
    refine ⟨t, p, ?_, fun T m w U z => ?_⟩
    · obtain ⟨_, ⟨i, rfl⟩, n⟩ := (h.areCoordinates g).separates.exists_not_const (r x)
      have pos : 0 < v.ht (A i 0) := (v.ht_nonneg (h.bdl i 0)).lt_of_ne' fun z => n (v.const_iff.2 ⟨h.bdl i 0, z⟩)
      have le (i : I) : v.ht (A i 0) ≤ B.bound i := by simpa using h.ht_le i 0
      simp only [v.ht_tr _ (h.field _ _)] at sc
      have ps := (Level.ofEquiv a t p).scale_pos
      have pl : 0 < l := pos_of_mul_pos_left (b i ▸ (sc i 0 ▸ mul_pos ps pos).trans_le (le _)) (pos.le.trans (le i))
      have next (n : ℤ) : (π ^ (n + 1)) i = π ((π ^ n) i) := by rw [add_comm, zpow_one_add]; rfl
      refine eq_of_zpow_le (C := B.bound i) ps pl pos fun n => ?_
      have h₁ := eq_zpow_mul (f := fun n => v.ht (A ((π ^ n) i) 0)) ps (fun n => by simp only [next, sc]) n
      have h₂ := eq_zpow_mul (f := fun n => B.bound ((π ^ n) i)) pl (fun n => by simp only [next, b]) n
      simp only [zpow_zero, Equiv.Perm.one_apply] at h₁ h₂
      linarith [le ((π ^ n) i)]
    · obtain ⟨V, m', w', u', s', z'⟩ := fr _ (e.mem m) (by rwa [e.width_eq m]) U fun ψ => by rw [e.K_about m, z]; rfl
      obtain ⟨T', t', a₁, a₂, a₃, y⟩ := exists_frame_below (x := x') f e m' fun ψ => by
        have : (Level.ofEquiv a t p).profile ((Level.ofEquiv a.symm t⁻¹ (inv_pos.2 p)).profile ψ) = ψ := by ext; simp [p.ne']
        rw [← this, z']; exact e.emb.range_self _
      exact ⟨T', t', by rw [a₁, w', e.width_eq m], by rw [a₂, u', e.unit_eq m], by rw [a₃, s', e.sites_eq m],
        fun ψ => e.emb.eq_iff.1 ((y _ _).trans (z' ψ))⟩

end Maass.Descent
