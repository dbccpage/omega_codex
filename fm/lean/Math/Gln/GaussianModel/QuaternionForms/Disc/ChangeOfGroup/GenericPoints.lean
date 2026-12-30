import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Quotient
import Gln.GaussianModel.QuaternionForms.Disc.Curve.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Products Variety
open scoped ENNReal NNReal

variable {F F' D D' B B' R R' ι : Type} [VField F] [VField F'] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {π : ScaledHom D' D}

namespace Change

theorem zeros_eq {Z Z' : Variety B R ι} {y : Pt B} [y.IsAnchored] (a : Z.alg = Z'.alg) (b : Z.act = Z'.act) (d : Z.depth = Z'.depth)
    (p : ∀ i n ξ, Z.Param i n ξ → Z'.Param i n ξ) {n : ι → ℝ≥0} {ψ} (h : ∀ i, Z.Proper y i (n i) (ψ i)) : Z.zeros y ψ = Z'.zeros y ψ := by
  have s : Z.spaces {y} = Z'.spaces {y} := by simp only [spaces, a, d]
  have c u : Z.IsCommon y u = Z'.IsCommon y u := by
    ext μ; constructor <;> exact fun ⟨r, k, l⟩ => ⟨r, by simpa only [a] using k, by simpa only [length, b] using l⟩
  have A i := (exists_approx (h i)).some
  let A' i : Z'.Approx {y} i (n i) (ψ i) :=
    ⟨(A i).a, (A i).c, (A i).mass, fun k => let ⟨ξ, w, c, l, m⟩ := (A i).monic k; ⟨ξ, w, c, p _ _ _ l, a ▸ m⟩, (A i).tendsto, s ▸ (A i).rises⟩
  refine Zeros.ext_isPot inferInstance inferInstance fun u l => ?_
  rw [← Approx.iSup_eq A h (l.mono (subset_univ _)), ← Approx.iSup_eq (n := n) A' (by simpa only [Proper, Variety.space, s, d] using h) (l.mono (subset_univ _))]
  have e u : Z.common y u = Z'.common y u := by unfold common; rw [c]
  simp only [Approx.measure, e, A']

variable {ψ : F →ᵥ F'} (h : S'.IsQuot S ψ.int π) (r : ConstResidue F) (T : SeriesSpace F')

theorem act_space (a) : T.act (ψ.int a) = (forth h.toAbove).series ((space h r T).act a) := by ext1; simp [space]

theorem isParam_map {n a} (p : IsParam (space h r T).act (Point.id F).depthAt n a) : IsParam T.act (Point.id F').depthAt n (ψ.int a) := by
  obtain ⟨g, k⟩ := exists_apart_copy a (T.act, (space h r T).act)
  obtain ⟨⟨m, d⟩, ⟨m', d'⟩, c⟩ := Resultant.param_variable (Resultant.param_smul p g) (apart_prod.1 k).2
  refine ⟨⟨g, ?_⟩, fun x => (p.len (x.comap ψ.int)).trans ?_⟩
  · rw [← map_smul, act_space h r]
    exact ⟨ψ.int.apart (apart_prod.1 k).1, ⟨m, by simpa using map_dvd (forth h.toAbove).series d⟩,
      ⟨m', by simpa using map_dvd (forth h.toAbove).series d'⟩, (rk_series _ d).trans c⟩
  · rw [Point.depthAt_comap]; simp [Point.depthAt, Point.depth, NHom.depth_comp]

theorem map_gauss (r' : ConstResidue F') [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F' →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F' →ᵣ R'}
    (V : Vars c d Unit) (V' : Vars c' d' Unit) (β : B →ᵣ B') (χ : R →ᵣ R') (y : Pt B') [k : (y.comap β).IsAnchored]
    (a : ∀ b, χ (V.alg b) = V'.alg (β b)) (v : ∀ a, χ (V.var () a) = V'.var () (ψ.int a)) {s} (p : 0 < s) :
    (T.gauss V' y s).map (Pt.comap χ) = (space h r T).gauss V (y.comap β) s := by
  have : y.IsAnchored := ⟨(k.out.preimage β).mono (by simp)⟩
  have i := (space h r T).isPower V
  have i' := T.isPower V'
  have e : β.comp c = c'.comp (forth h.toAbove) := NHom.ext fun b => by
    have := v (𝒪.ofConst F b)
    rw [map_const h.toAbove, Point.const, Point.const, ← V.alg_const, a, ← V'.alg_const] at this
    exact LeftInverse.injective (V'.lift_alg (.id _) (fun _ => r'.origin c') fun _ => rfl) this
  have t : Carries (germ (space h r T).act) (germ T.act) (forth h.toAbove) ψ.int (.refl _) :=
    ⟨1, by rw [one_smul]; exact germ_congr () fun a _ => by simp [act_space h r]⟩
  have C : Carries (germ ((space h r T).variety V).act) (germ (T.variety V').act) β χ (.refl _) :=
    (spans_of_eq i.generate).carries (germ_alg _) (germ_base (by simpa)) Subsingleton.pairwise Subsingleton.pairwise fun _ =>
      (power_carries i ()).compare (by rw [e, show χ.comp _ = (V'.var ()).hom.comp ψ.int from NHom.ext v]; exact t.trans (power_carries i' ()))
  let Z := mkVariety (T.variety V').serves (T.variety V').act (germ_alg _) (leg _ β χ) C.fits Subsingleton.pairwise
  let f : ((space h r T).variety V).Hom Z := mkHom C (by simpa [Z, mkVariety]) 
    (fun _ _ _ => param_leg (Z := (space h r T).variety V) (φ := β) (f := χ)) (by simp)
  have l x : (V.var ()).depthAt (Pt.comap χ x) = (V'.var ()).depthAt x := by
    rw [Point.depthAt_comap]
    have := ψ.int.depth_comp (x.hom.comp (V'.var ()).hom) (by simp)
    rw [ψ.depth_int, mul_one] at this
    refine .trans (congrArg NHom.depth ?_) this
    exact NHom.ext fun a => congrArg x.hom (v a)
  have u : Z.depth = (T.variety V').depth := funext₂ fun _ x => (congrFun ((space h r T).variety_depth V ()) (x.comap χ)).trans (by simp only [l, T.variety_depth])
  unfold SeriesSpace.gauss Variety.gauss
  rw [← zeros_eq (Z := Z) (Z' := T.variety V') (n := 1) rfl rfl u (fun _ n ξ m => ?_) fun _ => by rw [Proper, u]; exact isProper_min (Real.toNNReal_pos.2 p)]
  · exact f.map_zeros_of_surjective (y := y.comap β) surjective_id rfl (fun _ => isProper_min (Real.toNNReal_pos.2 p)) fun _ x _ => by
      simp only [SeriesSpace.variety_depth, ← l]; rfl
  obtain ⟨_, m₁, rfl⟩ := (param_leg (Z := (space h r T).variety V) (φ := β) (f := χ)).1 m
  obtain ⟨b, m₂, rfl⟩ := i.param.1 m₁
  exact i'.param.2 ⟨_, isParam_map h r T m₂, (v b).symm⟩

end Change

open Change in
theorem Disc.exists_disc [VComplete F] [VComplete F'] (Δ' : Disc S') {ψ : F →ᵥ F'} (h : S'.IsQuot S ψ.int π)
    (k : ∀ a, ψ a ∈ consts F' → a ∈ consts F) : ∃ Δ : Disc S,
    ∀ {B B' R R' : Type} [NRing B] [NRing B'] [NRing R] [NRing R'] [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F' →ᵣ B'} {d : Const F →ᵣ R}
      {d' : Const F' →ᵣ R'} (V : Vars c d Unit) (V' : Vars c' d' Unit) (β : B →ᵣ B') (χ : R →ᵣ R') (y : Pt B') [(y.comap β).IsAnchored],
        (∀ b, χ (V.alg b) = V'.alg (β b)) → (∀ a, χ (V.var () a) = V'.var () (ψ.int a)) →
          ∀ s > 0, (Δ'.gauss V' y s).map (Pt.comap χ) = Δ.gauss V (y.comap β) s := by
  have r : ConstResidue F := fun a => by
    obtain ⟨b, e⟩ := h.fixed (a := 𝒪.ofConst F' (Δ'.residue.red (ψ.int a))) (by simp)
    replace e : ψ b = _ := congrArg 𝒪.val e
    exact ⟨b, k _ (by simp [e]), by rw [← ψ.rks_map, map_sub, e]; exact Δ'.residue.red_eq_iff (a := ψ.int a).1 rfl⟩
  exact ⟨quot h r Δ', fun V V' β χ y _ a v _ p => map_gauss h r _ Δ'.residue V V' β χ y a v p⟩

end QuaternionForms
