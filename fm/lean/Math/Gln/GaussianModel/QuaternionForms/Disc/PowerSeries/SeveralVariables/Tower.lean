import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.Ideals

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Series DiscSeries SeriesSpace.IsKernel
open PowerSeries (X C coeff)
open scoped PowerSeries

variable {F E R κ : Type} [VField F] [VField E] [NRing R] [Fintype κ] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {T : SeriesSpace F} [VComplete F] [VComplete E]
  {K K' : RIdeal (𝒪 F)⟦X⟧}

namespace DiscSeries

variable {i j : Fin 2} {p : κ → Const F} {b : κ → (Const F)⟦X⟧}

theorem exists_inVar₂ (d : i ≠ j) {z : MvPowerSeries (Fin 2) R} (h : z ∈ without i) : ∃ f, inVar j f = z := exists_inVar fun l _ => show i = l by omega ▸ h

@[simp] theorem slice_inVar (f : R⟦X⟧) : slice j 0 (inVar j f) = f := by ext; simp [coeff_slice]

theorem inVar_dvd {f g : R⟦X⟧} : inVar j f ∣ inVar j g ↔ f ∣ g := ⟨fun ⟨q, e⟩ => ⟨slice j 0 q, by simpa using congrArg (slice j 0) e⟩, map_dvd _⟩

theorem basis_var [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [CompleteSpace R] [T2Space R] [Bounded R] (t : Continuous c)
    (h : T.IsKernel K) (d : i ≠ j) (l : Lies (range (T.frames 0)) (p, b)) (B : IsBasisMod C K (fun m => 𝒪.ofConst F (p m)) fun m => (𝒪.ofConst F).series (b m)) :
    IsBasisMod (inVar j) (T.ideal K i (.var j : Arg 2 c)) (fun m => C (c (T.perm i • p m))) fun m => inVar i (c.series (T.perm i • b m)) := by
  obtain ⟨f, rfl, k⟩ := h.exists_img
  have s := isSubst_var T t d
  replace l := prod_apart.1 (T.apart_others_of_lies l)
  have o : (.var j : Arg 2 c) ≠ .var i := by simpa using d.symm
  have u (m) : T.subst i (.var j : Arg 2 c) (C (𝒪.ofConst F (p m))) = inVar j (C (c (T.perm i • p m))) := by simpa using T.subst_const o (C_apart₁ (l.1.apply m))
  simp only [← T.subst_const o (l.2.apply _), ideal_eq rfl k]
  refine ⟨fun m => rename_injective (.punit j) ?_, fun m => by rw [← u, ← map_mul, B.mul], fun z => ?_, fun r z m => rename_injective (.punit j) ?_⟩
  · change inVar j _ = inVar j _
    rw [map_mul, ← u, ← map_mul, ← map_mul, B.idem]
  · choose r e using fun m => exists_inVar₂ d (s.rem_mem B m z)
    exact ⟨r, by simpa only [e] using s.sub_rem B z⟩
  · change inVar j _ = inVar j _
    rw [map_mul, ← u, ← s.rem_sum B (r := fun m => inVar j (r m)) fun _ => inVar_mem_without d, (s.mem_iff B).1 z, map_zero]

end DiscSeries

namespace SeriesSpace.IsKernel

theorem basis_ideal (h : T.IsKernel K) {i j : Fin 2} (d : i ≠ j) {p : κ → Const F} {b : κ → (Const F)⟦X⟧} (l : Lies (range (T.frames 0)) (p, b))
    (B : IsBasisMod C K (fun m => 𝒪.ofConst F (p m)) fun m => (𝒪.ofConst F).series (b m)) :
    IsBasisMod (Series.inVar j) (T.ideal K i (.var j : Arg 2 e)) (fun m => C (e (T.perm i • p m))) fun m => e.series (Series.inVar i (T.perm i • b m)) := by
  simpa only [NHom.series_inVar] using basis_var e.lipschitz_field.continuous h d l B

theorem basis_ideal_const (h : T.IsKernel K) {i j : Fin 2} (d : i ≠ j) {p : κ → Const F} {b : κ → (Const F)⟦X⟧} (l : Lies (range (T.frames 0)) (p, b))
    (B : IsBasisMod C K (fun m => 𝒪.ofConst F (p m)) fun m => (𝒪.ofConst F).series (b m)) :
    IsBasisMod (Series.inVar j) (T.ideal K i (.var j : Arg 2 (.id _))) (fun m => C (T.perm i • p m)) fun m => Series.inVar i (T.perm i • b m) :=
  basis_var (c := .id _) continuous_id h d l B

theorem tower (h : T.IsKernel K) (k : T.IsKernel K') {i j : Fin 2} (d : i ≠ j) {y : Arg 2 e} {x : Point e} (o : y.IsSubstitutable₂ i) (o' : x.depth ≠ 0)
    {κ' : Type} [Fintype κ'] {p : κ → Const F} {b : κ → (Const F)⟦X⟧} {p' : κ' → Const F} {b' : κ' → (Const F)⟦X⟧}
    (l : Lies (range (T.frames 0)) (p, b, p', b')) (B : IsBasisMod C K (fun m => 𝒪.ofConst F (p m)) fun m => (𝒪.ofConst F).series (b m))
    (B' : IsBasisMod C K' (fun m => 𝒪.ofConst F (p' m)) fun m => (𝒪.ofConst F).series (b' m)) :
    IsBasisMod MvPowerSeries.C (T.ideal K i y ⊔ T.ideal K' j (.pt x)) (fun m : κ × κ' => e (T.perm i • p m.1 * T.perm j • p' m.2))
      fun m => e.series (Series.inVar i (T.perm i • b m.1) * Series.inVar j (T.perm j • b' m.2)) := by
  obtain ⟨f, rfl, lf⟩ := h.exists_img
  obtain ⟨g, rfl, lg⟩ := k.exists_img
  simp only [lies_prod] at l
  have s := isSubst T o
  have D := ((B'.division_at x.hom o').smul (by simp) (T.perm j))
  have sup {z} := s.mem_sup_iff B (z := z) (DiscSeries.stable k lg d (isSubst T (y := .pt x) o') (arg_ne_var o) (by simp) (by simp))
    (by simp only [lies_prod, lies_pi]; exact ⟨lf, fun m => NHom.lies _ (l.1.apply m), fun m => NHom.lies _ (l.2.1.apply m)⟩)
  have mem {r} : inVar j r ∈ img (T.subst j (.pt x) g) ↔ r ∈ T.perm j • img (x.hom.series g) := by
    rw [subst_pt, RIdeal.copy_img, mem_img, mem_img, inVar_dvd, map_smul]
  have u (m) := T.subst_const (arg_ne_var o) (T.apart_others_of_lies (l.2.1.apply m))
  have w (m) : T.subst i y (C (𝒪.ofConst F (p m))) = .C (e (T.perm i • p m)) := by
    simpa using T.subst_const (arg_ne_var o) (C_apart₁ (T.apart_others_of_lies (l.1.apply m)))
  have ap {γ : Type} [MulAction 𝔖 γ] {z : γ} (q : Lies (range (T.frames 0)) z) (m) : T.perm i • p m ⫫ T.perm j • z :=
    (T.lies_perm q j).of_frame (T.perm_apart (T.apart_others_of_lies (l.1.apply m)) (Fin.val_injective.ne d))
  have cb (m m') : Commute (C (e (T.perm i • p m))) (e.series (T.perm j • b' m')) := (C_apart₁ (e.apart (e.series.apart (ap (l.2.2.2.apply m') m).symm).symm)).comm
  have cp (m m') : Commute (e (T.perm i • p m)) (e (T.perm j • p' m')) := (ap (l.2.2.1.apply m') m).comm.map e
  replace D : IsBasisMod C (T.perm j • img (x.hom.series g)) (fun m => e (T.perm j • p' m)) fun m => e.series (T.perm j • b' m) := by simpa [Pi.smul_def] using D
  have sum (r : κ × κ' → 𝒪 E) (m) : s.rem B m (∑ m, T.subst i y ((𝒪.ofConst F).series (b m.1)) * inVar j (e.series (T.perm j • b' m.2)) * .C (r m)) =
      T.subst i y (C (𝒪.ofConst F (p m))) * inVar j (∑ m', e.series (T.perm j • b' m') * C (r (m, m'))) := by
    rw [← s.rem_sum B (r := fun m => inVar j (∑ m', e.series (T.perm j • b' m') * C (r (m, m')))) fun _ => inVar_mem_without d]; congr 1
    simp only [Fintype.sum_prod_type, map_sum, map_mul, inVar_C, Finset.mul_sum, mul_assoc]
  simp only [map_mul, NHom.series_inVar, ← u, ideal_eq rfl lf, ideal_eq rfl lg]
  refine ⟨fun m => ?_, fun m => ?_, fun z => ?_, fun r z m => ?_⟩
  · rw [(cp ..).symm.mul_mul_mul_comm, D.idem]; congr 1
    exact MvPowerSeries.C_injective (σ := Fin 2) (by rw [map_mul, ← w, ← map_mul, ← map_mul, B.idem])
  · rw [map_mul, ← inVar_C j, ← inVar_C j, ((cb ..).map _).symm.mul_mul_mul_comm, ← map_mul, D.mul, inVar_C, ← w, ← map_mul, B.mul]
  · choose r q using fun m => exists_inVar₂ d (s.rem_mem B m z)
    refine ⟨fun m => D.rem (r m.1) m.2, sup.2 fun m => ?_⟩
    rw [map_sub, sum, ← s.idem_rem, ← mul_sub, ← q, ← map_sub]
    exact (DiscSeries.stable k lg d (isSubst T (y := .pt x) o') (arg_ne_var o) (by simp) (by simp)).stab (NHom.lies _ (l.1.apply m)) _ (mem.2 (D.sub_rem _))
  · have := sup.1 z m.1
    rw [sum, w, ← inVar_C j, ← map_mul, mem] at this
    simp only [Finset.mul_sum, (cb ..).left_comm, ← map_mul C] at this
    rw [(cp ..).eq, mul_assoc]; exact D.free _ this m.2

theorem rk_tower (h : T.IsKernel K) (k : T.IsKernel K') {i j : Fin 2} (d : i ≠ j) {y : Arg 2 e} {x : Point e} (o : y.IsSubstitutable₂ i) (o' : x.depth ≠ 0) :
    SRk ⊤ (T.ideal K i y ⊔ T.ideal K' j (.pt x)) = SRk ⊤ K * SRk ⊤ K' := by
  obtain ⟨_, _, p, b, l, -, B⟩ := h.exists_section
  obtain ⟨_, _, p', b', l', -, B'⟩ := k.exists_section
  simp only [lies_prod] at l l'
  refine (rk_basis (h.tower k d o o' (by simp only [lies_prod]; tauto) B B')).trans (.trans ?_ (congrArg₂ _ (rk_basis B) (rk_basis B')).symm)
  rw [← ENNReal.ofReal_mul (by positivity), Finset.sum_mul_sum, Fintype.sum_prod_type]; congr! with m _ m'
  exact (rank_const e _).trans
    ((T.lies_perm (l'.2.1.apply m') j).of_frame (T.perm_apart (T.apart_others_of_lies (l.2.1.apply m)) (Fin.val_injective.ne d))).rank_mul |>.trans (by simp)

end SeriesSpace.IsKernel
end QuaternionForms
