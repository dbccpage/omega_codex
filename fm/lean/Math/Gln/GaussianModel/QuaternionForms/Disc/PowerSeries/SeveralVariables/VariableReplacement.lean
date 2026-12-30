import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.Ideals

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Series DiscSeries SeriesSpace.IsKernel
open scoped PowerSeries

variable {F E : Type} [VField F] [VField E] [VComplete F] [VComplete E] {e : Const F →ᵣ 𝒪 E} {m n : ℕ} {T : SeriesSpace F} {K K' : RIdeal (𝒪 F)⟦X⟧}

namespace DiscSeries

variable {R R' : Type} [NRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [CompleteSpace R] [T2Space R] [Bounded R]
  [NRing R'] [UniformSpace R'] [IsUniformAddGroup R'] [IsTopologicalRing R'] [CompleteSpace R'] [T2Space R'] [Bounded R']
  {c : Const F →ᵣ R} {c' : Const F →ᵣ R'} {Ψ : MvPowerSeries (Fin m) R →+* MvPowerSeries (Fin n) R'} {i j : Fin m} {i' j' l : Fin n} {y w : Arg m c} {y' w' : Arg n c'}

variable (T Ψ i y i' y') in
structure Carries : Prop where
  source : IsSubst i (T.subst i y)
  target : IsSubst i' (T.subst i' y')
  injective : Injective Ψ
  mem : ∀ z ∈ without i, Ψ z ∈ without i'
  map (g) : Lies (range (T.frames 0)) g → Ψ (T.subst i y g) = T.subst i' y' g

theorem Carries.mem_iff (s : Carries T Ψ i i' y y') (h : T.IsKernel K) {z} : Ψ z ∈ T.ideal K i' y' ↔ z ∈ T.ideal K i y := by
  obtain ⟨f, _, _, _, p, rfl, B⟩ := exists_data h
  simp only [ideal_eq rfl (lies_prod.1 p).1, s.source.mem_iff B, s.target.mem_iff B, s.source.map_rem B s.target Ψ s.mem s.map p, map_eq_zero_iff _ s.injective]

theorem Carries.mem_sup_iff (s : Carries T Ψ i i' y y') (t : Carries T Ψ j j' w w') (h : T.IsKernel K) (k : T.IsKernel K')
    (o : i ≠ j ∧ y ≠ .var i ∧ w ≠ .var j ∧ w ≠ .var i) (o' : i' ≠ j' ∧ y' ≠ .var i' ∧ w' ≠ .var j' ∧ w' ≠ .var i') {z} :
    Ψ z ∈ T.ideal K i' y' ⊔ T.ideal K' j' w' ↔ z ∈ T.ideal K i y ⊔ T.ideal K' j w := by
  obtain ⟨f, _, _, _, p, rfl, B⟩ := exists_data h
  obtain ⟨g, rfl, l⟩ := k.exists_img
  have := fun z => t.mem_iff k (z := z)
  simp only [ideal_eq rfl (lies_prod.1 p).1, ideal_eq rfl l] at this ⊢
  rw [s.source.mem_sup_iff B (DiscSeries.stable k l o.1 t.source o.2.1 o.2.2.1 o.2.2.2) p,
    s.target.mem_sup_iff B (DiscSeries.stable k l o'.1 t.target o'.2.1 o'.2.2.1 o'.2.2.2) p]
  simp only [s.source.map_rem B s.target Ψ s.mem s.map p, this]

omit [VComplete F] [VComplete E] in
theorem carries_series (d : i ≠ j) : Carries T e.series.toRingHom i i (.var j : Arg m (.id _)) (.var j : Arg m e) :=
  ⟨isSubst_const T d, isSubst T (y := .var j) d.symm, injective_series e, fun z h m k => by simp [h m k], fun _ _ => T.series_subst e e.comp_id _⟩

omit [VComplete F] [VComplete E] in
theorem carries_spread (d : Fin m ↪ Fin n) (r : ∀ j, l ≠ d j) {y : Arg m (𝒪.ofConst F)} (p : y.Plain) (o : y ≠ .var i) :
    Carries T (T.spread d (.var l : Arg n e)) i (d i) y (.spread d (.var l : Arg n e) y) := by
  have k (j) : (.var l : Arg n e) ≠ .var (d j) := by simpa using r j
  refine ⟨isSubst T (by cases y <;> simp_all [Point.depth]), isSubst T (by cases y <;> simp_all), fun a b h => ?_, fun z h => ?_,
    fun _ l => T.spread_subst d k p (T.apart_others_of_lies l)⟩
  · simp only [spread_apply, Act.subst_apply] at h
    exact smul_left_cancel _ (subst_injective (fun a j => arg_without T (k j) a) (injective_arg T) h)
  · rw [spread_apply, Act.subst_apply]
    exact subst_without (arg_without T (k i)) fun j e m k => by simp [h m (d.injective e ▸ k)]

end DiscSeries

namespace SeriesSpace.IsKernel

variable {i j l l' : Fin n}

theorem series_mem_iff (h : T.IsKernel K) (d : i ≠ j) {z} : e.series z ∈ T.ideal K i (.var j : Arg n e) ↔ z ∈ T.ideal K i (.var j : Arg n (.id _)) :=
  (carries_series d).mem_iff h

theorem series_mem_sup_iff (h : T.IsKernel K) (k : T.IsKernel K') (d : i ≠ j) (o : l ≠ i) (o' : l' ≠ j) (t : l' ≠ i) {z} :
    e.series z ∈ T.ideal K i (.var l : Arg n e) ⊔ T.ideal K' j (.var l' : Arg n e) ↔
      z ∈ T.ideal K i (.var l : Arg n (.id _)) ⊔ T.ideal K' j (.var l' : Arg n (.id _)) :=
  (carries_series o.symm).mem_sup_iff (carries_series o'.symm) h k (by simp [*]) (by simp [*])

theorem spread_mem_iff (h : T.IsKernel K) (d : Fin m ↪ Fin n) (r : ∀ j, l ≠ d j) {i : Fin m} {y : Arg m (𝒪.ofConst F)} (p : y.Plain) (o : y ≠ .var i) {z} :
    T.spread d (.var l : Arg n e) z ∈ T.ideal K (d i) (.spread d (.var l : Arg n e) y) ↔ z ∈ T.ideal K i y := (carries_spread d r p o).mem_iff h

theorem spread_mem_sup_iff (h : T.IsKernel K) (k : T.IsKernel K') (d : Fin m ↪ Fin n) (r : ∀ j, l ≠ d j) {i j : Fin m} (ne : i ≠ j)
    {y w : Arg m (𝒪.ofConst F)} (p : y.Plain) (q : w.Plain) (o : y ≠ .var i) (o' : w ≠ .var j) (t : w ≠ .var i) {z} :
    T.spread d (.var l : Arg n e) z ∈ T.ideal K (d i) (.spread d (.var l : Arg n e) y) ⊔ T.ideal K' (d j) (.spread d (.var l : Arg n e) w) ↔
      z ∈ T.ideal K i y ⊔ T.ideal K' j w := by
  have {y : Arg m (𝒪.ofConst F)} {i} (o : y ≠ .var i) : Arg.spread d (.var l : Arg n e) y ≠ .var (d i) := by cases y <;> simp_all
  exact (carries_spread d r p o).mem_sup_iff (carries_spread d r q o') h k ⟨ne, o, o', t⟩ ⟨d.injective.ne ne, this o, this o', this t⟩

end SeriesSpace.IsKernel
end QuaternionForms
