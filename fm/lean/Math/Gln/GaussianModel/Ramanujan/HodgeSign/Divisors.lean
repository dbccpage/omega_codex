import Gln.GaussianModel.Ramanujan.HodgeSign.PrimitiveEigenvector

namespace RamanujanBound.Sign

open Function Variety Covering Test

variable {k : Type} [Field k] [IsGround k] {X : Variety k} [X.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] (C : X.Covering Γ)
  (ρ : Representation ℂ Γ M) {a : ℕ} {h : X.G} {x x' : X.Point}

theorem exists_cycle {V : X.Mod} {S : Set X.Point} (o : V.IsCoherentSupportedIn S) (dim : ∀ x ∈ S, x.dim ≤ a) : ∃ s : Multiset X.Point, (∀ y ∈ s, y ∈ S) ∧
    (∀ w ∈ X.supp V, ∃ y ∈ s, y ≤ w) ∧ ∀ c, S ⊆ C.dom ρ c → C.of ρ c V - (s.map fun y => C.gen ρ y (c y)).sum ∈ C.below ρ a := by
  refine o.induction (fun N n => ⟨0, by simp, fun w m => ((Mod.IsCoherentSupportedIn.of_null (S := ∅) n).supp m).elim, fun c _ => ?_⟩)
    (fun x m g => ⟨{x}, by simpa using o.supp m, fun w m => ⟨x, by simp, x.over.on.supp m⟩, fun c l => ?_⟩) ?_
  · simp [(isRule_of.additive c).null n]
  · rw [← twist_of (x.over.on_dom (l (o.supp m))), of_sheaf (l (o.supp m))]
    simpa using below_mono (dim x (o.supp m)) (twist_gen_sub g x (c x))
  · rintro U N W o e ⟨s, a, b, c⟩ ⟨s', a', b', c'⟩
    refine ⟨s + s', by grind, fun w m => ?_, fun f l => ?_⟩
    · obtain m | m := (Mod.IsCoherentSupportedIn.middle ((o.left e).self.mono Set.subset_union_left) ((o.right e).self.mono Set.subset_union_right) e).supp m
      exacts [(b w m).imp (by simp +contextual), (b' w m).imp (by simp +contextual)]
    · rw [(isRule_of.additive f).ext (o.mono l) e, Multiset.map_add, Multiset.sum_add, add_sub_add_comm]
      exact add_mem (c f l) (c' f l)

variable {C ρ} in
theorem chern_pow_below {t : C.Test ρ} {j : ℕ} (m : t ∈ C.below ρ (j + a)) : (chern h ^ a : Module.End ℂ _) t ∈ C.below ρ j := by
  induction a generalizing t with
  | zero => exact m
  | succ a ih => exact ih (chern_mem_below h m)

variable {C ρ} in
theorem chern_pow_congr {t t' : C.Test ρ} (m : t - t' ∈ C.below ρ a) : (chern h ^ a : Module.End ℂ _) t = (chern h ^ a : Module.End ℂ _) t' := by
  simpa [sub_eq_zero] using chern_pow_below (h := h) (j := 0) (t := t - t') (a := a) (by simpa)

theorem exists_degree (ample : X.Ample h) (hx : x ∈ C.Z) (le : x.dim ≤ a) :
    ∃ n : ℕ, (x.dim = a → n ≠ 0) ∧ ∀ m, (chern h ^ a : Module.End ℂ _) (C.gen ρ x m) = n • C.point ρ x m := by
  obtain rfl | l := le.eq_or_lt
  · obtain ⟨n, e⟩ := Int.eq_succ_of_zero_lt (x.number_pos (l := .replicate x.dim h) (by simp) (by simp [ample]))
    exact ⟨n + 1, by simp, fun m => by
      rw [← natCast_zsmul, Nat.cast_succ, ← e, ← prod_chern_gen hx (by simp)]; simp⟩
  · exact ⟨0, by omega, fun m => by simpa using chern_pow_congr (h := h) (t' := 0) (by simpa using gen_mem_below (C := C) (ρ := ρ) l m)⟩

theorem exists_points (ample : X.Ample h) (all : ∀ x, x ∈ C.Z) (dim : ∀ x : X.Point, x.dim ≤ a) : ∃ s : Multiset X.Point,
    (∀ w : X.Point, w.dim = a → w ∈ s) ∧ ∀ c, (∀ x, x ∈ C.dom ρ c) →
      (chern h ^ a : Module.End ℂ _) (C.of ρ c (X.O.quot ⊥)) = (s.map fun y => C.point ρ y (c y)).sum := by
  obtain ⟨s, -, cover, e⟩ := exists_cycle C ρ (V := X.O.quot ⊥) (S := .univ) (.of_finite (by simp)) fun x _ => dim x
  choose n ne hn using fun x => exists_degree C ρ ample (all x) (dim x)
  refine ⟨s.bind fun y => .replicate (n y) y, fun w d => ?_, fun c l => ?_⟩
  · obtain ⟨y, m, l⟩ := cover w (Module.mem_support_iff'.2 ⟨Submodule.Quotient.mk 1, fun r n e => n (by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at e; simp [show r = 0 by simpa using e])⟩)
    obtain rfl := Point.eq_of_dim_le l (d ▸ dim y)
    exact Multiset.mem_bind.2 ⟨y, m, Multiset.mem_replicate.2 ⟨ne y d, rfl⟩⟩
  · simp [chern_pow_congr (e c fun x _ => l x), map_multiset_sum, hn, Multiset.map_bind]

theorem exists_components (ample : X.Ample h) (I : Ideal X.A) [X.Homog I] (inside : X.zeros I ⊆ C.Z) (dim : ∀ x ∈ X.zeros I, x.dim ≤ a) :
    ∃ s : Multiset X.Point, (∀ y ∈ s, y ∈ X.zeros I) ∧ (∀ w ∈ X.zeros I, w.dim = a → w ∈ s) ∧ ∀ x ∈ C.Z, x.ideal ≤ I → ∀ c, X.zeros I ⊆ C.dom ρ c →
      (C.comap (X.cutMap x.ideal)).degreeOn ρ (generic _) ((chern ((X.cutMap x.ideal).deg h) ^ a : Module.End ℂ _)
        (Covering.of _ ρ (c ∘ (X.cutMap x.ideal).pt) ((X.cut x.ideal).O.quot (I.map (X.cutMap x.ideal).ring)))) =
          (s.map fun y => ρ (C.move x y) (c y)).sum := by
  obtain ⟨T, _, D, j, o, ker⟩ := exists_cut C I
  have range := ker ▸ Map.Onto.range_pt j.toMap
  have mem y := range.le ⟨y, rfl⟩
  have all y := j.mem_Z.2 (inside (mem y))
  obtain ⟨s, cover, e⟩ := exists_points D ρ (a := a) (ample.comap j.toMap o.deg_bijective.2) all fun y => by simpa using dim _ (mem y)
  refine ⟨s.map j.pt, Multiset.forall_mem_map_iff.2 fun y _ => mem y, fun w m d => ?_, fun x hx le c dom => ?_⟩
  · obtain ⟨w, rfl⟩ := range.ge m
    exact Multiset.mem_map_of_mem _ (cover w (by simpa using d))
  obtain ⟨i, -, hi, o'⟩ := exists_factor (C.hom (X.cutMap x.ideal)) j (Ideal.mk_ker.trans_le (le.trans ker.ge))
  have := o' o
  have comp : (X.cutMap x.ideal).comp i.toMap = j.toMap := congrArg Hom.toMap hi
  have pt y : (X.cutMap x.ideal).pt (i.pt y) = j.pt y := by rw [← Map.pt_comp, comp]
  have dom y : y ∈ D.dom ρ ((c ∘ (X.cutMap x.ideal).pt) ∘ i.pt) := by simpa [comp_def, pt] using j.pt_mem_dom_iff.1 (dom (mem y))
  rw [← i.push_quot (J := ⊥) ?_ fun y _ => dom y, ← map_pow_apply _ (i.push_chern _), 
    show i.deg ((X.cutMap x.ideal).deg h) = j.deg h from congr($(comp).deg h), e _ dom,
    map_multiset_sum, map_multiset_sum]
  · simp only [Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
    simp only [comp_apply]
    rw [push_point _ (all y), ← point_of_le (mem_cut hx _) (generic_le _), degreeOn_point (mem_cut hx _) generic_le, comap_move, pt, pt_generic_cut]
  · rw [← ker, ← comp]
    exact Ideal.map_comap_of_surjective _ (Map.Onto.surjective (f := X.cutMap x.ideal)) (RingHom.ker i.ring)

structure IsPrimeDivisor (a : ℕ) (x : X.Point) : Prop where
  mem : x ∈ C.Z
  dim : x.dim = a + 1
  smooth : (X.cut x.ideal).SmoothAlong ⊥
  cartier : ∃ f, (C.hom (X.cutMap x.ideal)).IsDivisor f ∧ ∀ y, x ≤ y ↔ f.val ∈ y.ideal

variable {C ρ} {p : ℕ} [CharP k p] [Fact p.Prime] [C.Smooth] [X.Integral] (total : X.dim = a + 2)
include total

theorem IsPrimeDivisor.against_eq (d : IsPrimeDivisor C a x') (dim : x.dim = a + 1) {m : M} {t : C.Test ρ} (e : t - C.gen ρ x m ∈ C.below ρ (a + 1)) :
    C.against ρ x' ((chern h ^ a : Module.End ℂ _) (C.cyc ρ x m)) = (C.comap (X.cutMap x'.ideal)).degreeOn ρ (generic _)
      ((chern ((X.cutMap x'.ideal).deg h) ^ a : Module.End ℂ _) ((C.hom (X.cutMap x'.ideal)).pull t)) := by
  have : (C.comap (X.cutMap x'.ideal)).Smooth := smooth_of_all d.smooth
  rw [against, LinearMap.comp_apply, map_pow_apply _ fun t => Hom.pull_chern _ t h]
  refine congrArg _ (chern_pow_congr ?_).symm
  rw [← map_sub]
  exact Hom.pull_mem_below (i := a + 1) _ (sub_add_sub_cancel t (C.gen ρ x m) (C.cyc ρ x m) ▸ add_mem e (dim ▸ gen_sub_cyc x m))
    (by simp [d.dim]; omega)

theorem IsPrimeDivisor.self (d : IsPrimeDivisor C a x) : ∃ n : ℤ, ∀ m, C.against ρ x ((chern h ^ a : Module.End ℂ _) (C.cyc ρ x m)) = n • m := by
  obtain ⟨f, div, -⟩ := d.cartier
  refine ⟨(generic _).number (.replicate a ((X.cutMap x.ideal).deg h) ++ [(X.cutMap x.ideal).deg f.deg]), fun m => ?_⟩
  rw [d.against_eq total d.dim (t := (C.hom (X.cutMap x.ideal)).gysin f.deg (Covering.gen _ ρ (generic _) m)), div.pull_gysin]
  · conv_rhs => rw [← degreeOn_point (ρ := ρ) (mem_cut d.mem _) generic_le m, ← map_zsmul, ← prod_chern_gen (mem_cut d.mem _) (by simp [d.dim])]
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, List.map_singleton, List.prod_singleton]; rfl
  · rw [Hom.gysin_apply, Hom.push_gen, pt_generic_cut]
    exact todd_sub_mem _ (gen_mem_below (by simp [d.dim]) m)

theorem IsPrimeDivisor.pull_gen (d : IsPrimeDivisor C a x') (hx : x ∈ C.Z) (n : ¬ x' ≤ x) (m : M) : (C.hom (X.cutMap x'.ideal)).pull (C.gen ρ x m) =
    Covering.of _ ρ (C.spread ρ x m ∘ (X.cutMap x'.ideal).pt) ((X.cut x'.ideal).O.quot ((x.ideal ⊔ x'.ideal).map (X.cutMap x'.ideal).ring)) := by
  obtain ⟨f, div, iff⟩ := d.cartier
  have o := x.over.on_dom (mem_dom_spread (ρ := ρ) hx m)
  have e : (x.ideal ⊔ x'.ideal).map (X.cutMap x'.ideal).ring = x.ideal.map (X.cutMap x'.ideal).ring := by
    rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker (I := x'.ideal) (X.cutMap x'.ideal).ring).2 Ideal.mk_ker.ge, sup_bot_eq]
  obtain ⟨u, b⟩ := Blow.exists_bijective (X.cutMap x'.ideal) x.ideal
  rw [gen_eq_of hx, div.pull_of_regular o (.of_injective ((injective_iff_map_eq_zero _).2 ?_)), quot_congr e]
  · exact (isAdditive_of _ ρ _).of_bijective (((C.hom (X.cutMap x'.ideal)).finOn_tor o).each 0) u b
  · rintro ⟨t⟩ z
    exact (Submodule.Quotient.mk_eq_zero _).2 ((x.isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 z)).resolve_left (mt (iff x).2 n))

variable (C) in
def Meets (x x' : X.Point) (γ : Γ) : Prop := ∃ y, x ≤ y ∧ x' ≤ y ∧ γ * C.move x y = C.move x' y

variable (C ρ) in
theorem exists_weights (ample : X.Ample h) : ∃ w : X.Point → X.Point → Γ →₀ ℤ, (∀ x x' γ, w x x' γ = w x' x γ⁻¹) ∧
    ∀ x x', IsPrimeDivisor C a x → IsPrimeDivisor C a x' → (∀ γ, w x x' γ ≠ 0 → Meets C x x' γ) ∧ (x ≠ x' → ∀ γ, Meets C x x' γ → w x x' γ ≠ 0) ∧
      ∀ m, C.against ρ x' ((chern h ^ a : Module.End ℂ _) (C.cyc ρ x m)) = Finsupp.linearCombination ℤ (ρ · m) (w x x') := by
  classical
  choose! n hn using fun x (d : IsPrimeDivisor C a x) => d.self (ρ := ρ) (h := h) total
  choose! s sub cover sum using fun I (_ : X.Homog I) => exists_components C ρ (a := a) ample I
  let v (x x' : X.Point) (s : Multiset X.Point) : Γ →₀ ℤ := (s.map fun y => .single (C.move x' y * (C.move x y)⁻¹) 1).sum
  have hv x x' s γ : v x x' s γ = s.countP fun y => γ * C.move x y = C.move x' y := by
    induction s using Multiset.induction with
    | empty => simp [v]
    | cons y s ih => simp [v, Multiset.countP_cons, ← ih, Finsupp.single_apply, mul_inv_eq_iff_eq_mul, @eq_comm _ (C.move x' y), add_comm]
  refine ⟨fun x x' => if x = x' then .single 1 (n x) else v x x' (s (x.ideal ⊔ x'.ideal)), fun x x' γ => ?_, fun x x' d d' => ?_⟩
  · obtain rfl | ne := eq_or_ne x x'
    · simp [Finsupp.single_apply, eq_comm]
    · simp only [ne, ne.symm, ite_false, hv, sup_comm x'.ideal, inv_mul_eq_iff_eq_mul, @eq_comm _ (C.move x' _)]
  obtain rfl | ne := eq_or_ne x x'
  · refine ⟨fun γ h => ⟨x, le_rfl, le_rfl, ?_⟩, by simp, by simp [hn x d]⟩
    simp [(Finsupp.single_apply_ne_zero.1 (by simpa using h : Finsupp.single 1 (n x) γ ≠ 0)).1]
  have out : ¬ x' ≤ x := fun l => ne (Point.eq_of_dim_le l (by rw [d.dim, d'.dim])).symm
  have zeros {y} : y ∈ X.zeros (x.ideal ⊔ x'.ideal) ↔ x ≤ y ∧ x' ≤ y := sup_le_iff (α := Ideal X.A)
  have inside : X.zeros (x.ideal ⊔ x'.ideal) ⊆ C.Z := fun y m => mem_zeros_of_le d.mem (zeros.1 m).1
  have dim y (m : y ∈ X.zeros (x.ideal ⊔ x'.ideal)) : y.dim ≤ a :=
    Nat.le_of_lt_add_one (d.dim ▸ Point.dim_lt ((zeros.1 m).1.lt_of_ne (by rintro rfl; exact out (zeros.1 m).2)))
  simp only [ne, ite_false, hv, Nat.cast_ne_zero, ← pos_iff_ne_zero, Multiset.countP_pos]
  refine ⟨fun γ ⟨y, m, e⟩ => have m := zeros.1 (sub _ inferInstance inside dim y m); ⟨y, m.1, m.2, e⟩, fun _ γ ⟨w, l, l', e⟩ => ?_, fun m => ?_⟩
  · obtain ⟨f, -, iff⟩ := d'.cartier
    obtain ⟨y, a, b, c, le⟩ := Point.krull (fun _ : Unit => f) l fun _ => (iff w).1 l'
    have a' := (iff y).2 (c ())
    refine ⟨y, cover _ inferInstance inside dim y (zeros.2 ⟨a, a'⟩) ((dim y (zeros.2 ⟨a, a'⟩)).antisymm (by simpa [d.dim] using le)), ?_⟩
    rwa [← C.move_mul d.mem a b, ← C.move_mul d'.mem a' b, ← mul_assoc, mul_left_inj] at e
  · rw [d'.against_eq total d.dim (t := C.gen ρ x m) (by simp), d'.pull_gen total d.mem out,
      sum _ inferInstance inside dim x' d'.mem le_sup_right _ fun y h => isUpperSet_dom (zeros.1 h).1 (mem_dom_spread d.mem m)]
    simp [v, map_multiset_sum, spread]

end RamanujanBound.Sign
