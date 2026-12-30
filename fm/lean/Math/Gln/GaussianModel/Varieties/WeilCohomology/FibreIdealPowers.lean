import Gln.GaussianModel.Varieties.WeilCohomology.IsomorphismInvariance
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor
import Gln.GaussianModel.Varieties.CycleClasses.GradedDimension

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology RamanujanBound MvPolynomial CategoryTheory Function TensorProduct
open GaussianVarieties.Statement (vanishing)
open Jets (sat mem_sat)

variable {V U : Variety Qbar} {I J : Ideal V.A} {X Y P : Factor} {W : Obj}

theorem le_sat : I ≤ sat I := fun _ m => mem_sat.2 fun _ _ => ⟨0, by simpa⟩

theorem mem_sat_of {σ : Type} (x : V.System σ) {a} (h : ∀ j, ∃ n : ℕ, x.val j ^ n * a ∈ I) : a ∈ sat I := mem_sat.2 fun _ m =>
  x.irr_le.trans (Ideal.radical_le_radical_iff (J := Submodule.comap (LinearMap.mulRight _ a) I) |>.2 (Ideal.span_le.2 (Set.range_subset_iff.2 h))) m

theorem sat_pow (h : I ≤ sat J) (k : ℕ) : sat (I ^ k) ≤ sat (J ^ k) := by
  have (I : Ideal V.A) (a) : a ∈ sat I ↔ ∀ (Q : Ideal V.A) (_ : Q.IsPrime), ¬ V.irr ≤ Q → algebraMap _ _ a ∈ I.map (algebraMap _ (Localization.AtPrime Q)) :=
    Jets.mem_sat_prime.trans (forall₂_congr fun Q _ => not_imp_not.symm.trans (by simp [IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl, and_comm]))
  exact fun a m => (this ..).2 fun Q p n => (Ideal.map_pow ..).ge <|
    Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun b m => Ideal.mem_comap.2 ((this ..).1 (h m) Q p n)) k ((Ideal.map_pow ..).le ((this ..).1 m Q p n))

theorem Same.injective {S} [Embedded V S] {f : U.Map V} [f.Linear] (s : Same f) (i : Injective f.deg) : Injective f.ring := (injective_iff_map_eq_zero _).2 fun a z => by
  let u := f.pushLift (M := V.O) (N := U.O) f.ring.toSemilinearMap fun _ _ => f.map_mem
  have k (a) : f.fromPush _ (u a) = f.ring a := f.fromPush_pushLift ..
  refine V.O.le_of_homog (S := u.hom.ker) (T := ⊥) (fun g b m z => eq_of_coords (X := V) m (zero_mem _) fun v => ?_) (f.fromPush_injective _ i ((k a).trans (z.trans (map_zero _).symm)))
  obtain ⟨φ, h⟩ := s.points v
  exact (h b).symm.trans ((congrArg φ ((k b).symm.trans ((congrArg _ z).trans (map_zero _)))).trans ((map_zero φ).trans (map_zero _).symm))

theorem Same.mem_sat [V.Projective] {f : U.Map V} [f.Linear] (s : Same f) (i : Injective f.ring) [V.Homog I] {g a} (m : a ∈ V.deg g) : f.ring a ∈ sat (I.map f.ring) ↔ a ∈ sat I := by
  have key {g a} (m : a ∈ V.deg g) (h : f.ring a ∈ I.map f.ring) : a ∈ I := by
    obtain ⟨n, x, e⟩ := V.exists_forms (I := I) (IsNoetherian.noetherian _)
    rw [← e, Ideal.map_span, ← Set.range_comp] at h
    obtain ⟨c, h⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
    choose b _ k using fun j => s.forms (g - (x j).deg) (U.O.proj_mem _ (c j))
    refine Set.mem_of_eq_of_mem (i ?_) (I.sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_right (b j) (e.le (Ideal.subset_span ⟨j, rfl⟩)))
    refine (U.O.proj_of_mem (f.map_mem m)).symm.trans (h ▸ (map_sum ..).trans (.trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum ..).symm))
    rw [f.ring.map_mul, mul_comm (c j)]
    exact (U.O.proj_smul (f.map_mem (x j).mem) ..).trans (congrArg (f.ring (x j).val * ·) (f.deg.map_sub .. ▸ (k j).symm))
  refine ⟨fun h => Jets.mem_sat.2 (Variety.le_of_forms (J := Ideal.radical (Submodule.comap (LinearMap.mulRight _ a) I)) fun x o => ?_), Jets.map_mem_sat f⟩
  obtain ⟨n, o⟩ := s.irr (Ideal.mem_map_of_mem _ o)
  obtain ⟨r, h⟩ := Jets.mem_sat.1 h _ o
  exact ⟨n * r, key (SetLike.mul_mem_graded (V.pow_mem x.mem _) m) (by simpa [pow_mul] using h)⟩

theorem ker_aeval (e : Embedded V X.blocks) : RingHom.ker (aeval (R := Qbar) (σ := X.Var) (e.system ()).val) = .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs) := by
  have {B : Type} [CommRing B] [Algebra Qbar B] (q : MvPolynomial X.Var Qbar →ₐ[Qbar] B) (h : ∀ f ∈ X.eqs, q (f.map (Int.castRingHom Qbar)) = 0) {f}
      (z : aeval (e.system ()).val f = 0) : q f = 0 := by
    let φ := e.desc (aeval fun v => q (.X v.2)) <| Blocks.ideal_le_ker fun _ f m => by
      simp only [aeval_X]; rw [← aeval_map_algebraMap Qbar, ← comp_aeval_apply, aeval_X_left_apply]; exact h f m
    rw [← show φ.comp (aeval (e.system ()).val) = q from algHom_ext (by simp [φ, Embedded.system]), AlgHom.comp_apply, z, map_zero]
  exact le_antisymm (fun f z => Ideal.Quotient.eq_zero_iff_mem.1 (this (Ideal.Quotient.mkₐ Qbar _)
    (fun f m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_image_of_mem (MvPolynomial.map (Int.castRingHom Qbar)) m))) z))
    (Ideal.span_le.2 (Set.image_subset_iff.2 fun f m => (aeval_map_algebraMap ..).trans (e.aeval_system () f m)))

theorem homog_pow (Γ : Set W.Pt) (k : ℕ) : W.var.Homog (ideal Γ) ∧ W.var.Homog (ideal Γ ^ k) := ⟨inferInstance, inferInstance⟩

theorem map_vanishing (s : Set (X.points Qbar)) (c : ℝ) (n : ℕ) :
    ((vanishing s c).ideal fun _ => n).map (obj X).e.reduce = sat (ideal (image (𝟙 (obj X)) ⁻¹' s) ^ ⌈c * n⌉₊) := by
  let r := aeval (R := Qbar) (form (𝟙 (obj X)))
  have := (homog_pow (image (𝟙 (obj X)) ⁻¹' s) 1).1
  have key {f n} (h : IsHomogeneous f n) : r f ∈ ideal (image (𝟙 (obj X)) ⁻¹' s) ↔ ∀ x ∈ s, eval x.1.rep f = 0 := by
    refine (mem_ideal (aeval_mem (form_mem (𝟙 (obj X))) h)).trans (.trans (forall_congr' fun v => imp_congr_right fun _ => ?_)
      ((image_surjective (P := X)).forall (p := fun x => x ∈ s → eval x.1.rep f = 0)).symm)
    obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (on_image (𝟙 _) v) ((on_image (𝟙 _) v).rep (exists_value _ v))
    rw [show v.eval (r f) = aeval (value (𝟙 _) v) f from comp_aeval_apply _ v.eval f, ← aeval_eq_eval]
    exact ⟨fun z => by rw [funext q, aeval_smul h, z, mul_zero], fun z => by rw [funext p, aeval_smul h, z, mul_zero]⟩
  have I : (Ideal.span {f ∈ {f | (∃ n, IsHomogeneous f n) ∧ ∀ x ∈ s, eval x.1.rep f = 0} | ∃ n, IsHomogeneous f n}).map r = ideal (image (𝟙 (obj X)) ⁻¹' s) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun f ⟨z, _, h⟩ => (key h).2 z.2)) (Variety.le_of_forms fun s m => ?_)
    obtain ⟨f, h, -, e⟩ := exists_poly (n := s.deg ()) (c := s.val) (by convert s.mem using 2; exact funext fun _ => mul_one (s.deg ()))
    exact e ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨⟨_, h⟩, (key h).1 (e.symm ▸ m)⟩, _, h⟩)
  have onto : Surjective r := (obj X).e.surjective.forall.2 fun f => ⟨_, aeval_rename_snd (obj X).e f⟩
  have ker : RingHom.ker r = _ := ker_aeval (obj X).e
  have J (f) : r f ∈ ideal (image (𝟙 (obj X)) ⁻¹' s) ^ ⌈c * n⌉₊ ↔ f ∈ (vanishing s c ()).product n ⊔ .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs) := by
    rw [← I, ← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' r onto, ker]; exact .of_eq (congrArg (f ∈ · ⊔ _) (mul_one _).symm)
  have K (m : X.blocks.Mark) : (m.ideal fun _ => n).map (obj X).e.reduce = ((m ()).ideal n).map r := by
    rw [Blocks.Mark.ideal, iSup_unique, Ideal.map_mapₐ]; congr 1; ext; simp [r]; rfl
  refine (K _).trans (.trans (congrArg _ (Ideal.ext fun f => ?_)) (Ideal.map_comap_of_surjective r onto _))
  exact ⟨fun h => mem_sat_of ((obj X).e.system ()) fun j => (h j).imp fun k m => by simpa [r] using! (J _).2 m,
    fun h j => (mem_sat.1 h _ (coord_mem_irr X j)).imp fun k m => (J _).1 (by simpa [r] using m)⟩

structure IsPair (p : W ⟶ obj X) (q : W ⟶ obj Y) : Prop where
  ring : ∃ ψ : (obj Y).var.A ⊗[Qbar] (obj X).var.A ≃ₐ[Qbar] W.var.A, ∀ b a, ψ (b ⊗ₜ a) = q.map.ring b * p.map.ring a
  irr {a b} : a ∈ (obj X).var.irr → b ∈ (obj Y).var.irr → q.map.ring b * p.map.ring a ∈ W.var.irr
  forms (g h) : W.var.deg (q.map.deg h + p.map.deg g) ≤ ((obj Y).var.deg h).map q.map.alg.toLinearMap * ((obj X).var.deg g).map p.map.alg.toLinearMap
  points (v w) : ∃ u : W.Pt, u.map p.map = v ∧ u.map q.map = w

namespace IsPair
variable {p : W ⟶ obj X} {q : W ⟶ obj Y} (h : IsPair p q)
include h

theorem symm : IsPair q p := ⟨have ⟨ψ, k⟩ := h.ring; ⟨(Algebra.TensorProduct.comm ..).trans ψ, fun _ _ => (k ..).trans (mul_comm ..)⟩,
  fun a b => Set.mem_of_eq_of_mem (mul_comm ..) (h.irr b a), fun a b => by rw [add_comm, mul_comm]; exact h.forms b a, fun v w => (h.points w v).imp fun _ => And.symm⟩

theorem exists_slice : ∃ s : Module.Dual Qbar (obj Y).var.A → W.var.A →ₗ[Qbar] (obj X).var.A, (∀ l b a, s l (q.map.ring b * p.map.ring a) = l b • a) ∧
    (∀ l b a c, s l (q.map.ring b * p.map.ring a * c) = a * s (l ∘ₗ .mulLeft Qbar b) c) ∧ ∀ (I : Ideal _) c, c ∈ I.map p.map.ring ↔ ∀ l, s l c ∈ I := by
  obtain ⟨ψ, k⟩ := h.ring
  refine ⟨fun l => Marked.slice l ∘ₗ ψ.symm.toLinearMap, by simp [← k], fun l b a => ψ.surjective.forall.2 fun c => ?_, fun I => ψ.surjective.forall.2 fun c => ?_⟩
  · rw [← k, ← map_mul]; exact c.inductionOn (by simp) (by simp +contextual only [mul_add, map_add, implies_true])
  rw [show p.map.ring = ψ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom by ext1; simp [k], ← Ideal.map_map]
  exact (Ideal.apply_mem_of_equiv_iff (f := ψ.toRingEquiv)).trans <| (SetLike.ext_iff.1 (Ideal.map_includeRight_eq I) c).trans <|
    (Marked.mem_baseChange (A := I.restrictScalars Qbar)).trans (by simp)

theorem sat_map (I : Ideal (obj X).var.A) : sat (I.map p.map.ring) = (sat I).map p.map.ring := by
  obtain ⟨s, -, mul, mem⟩ := h.exists_slice
  refine le_antisymm (fun c m => (mem ..).2 fun l => mem_sat.2 fun a i => (mem_sat.1 m _ (h.irr i (coord_mem_irr Y 0))).imp fun n m => ?_)
    (Ideal.map_le_iff_le_comap.2 fun _ => Jets.map_mem_sat _)
  obtain ⟨l, rfl⟩ := LinearMap.dualMap_surjective_of_injective (f := .mulLeft Qbar (form (𝟙 (obj Y)) 0 ^ n))
    (fun _ _ => (mul_cancel_left_mem_nonZeroDivisors (pow_mem (coord_regular (obj Y).e () 0) n)).1) l
  rw [mul_pow, ← map_pow, ← map_pow] at m
  exact mul .. ▸ (mem ..).1 m l

theorem mem_map {Γ g k a} (m : a ∈ W.var.deg (q.map.deg k + p.map.deg g)) (z : ∀ u : W.Pt, u.map p.map ∈ Γ → u.eval a = 0) : a ∈ (ideal Γ).map p.map.ring := by
  obtain ⟨s, pure, -, mem⟩ := h.exists_slice
  refine (mem ..).2 fun l => ?_
  obtain ⟨d, e⟩ : s l a ∈ (obj X).var.deg g ∧ ∀ v : (obj X).Pt, ∃ b ∈ (obj Y).var.deg k, v.eval (s l a) = l b ∧ ∀ u : W.Pt, u.map p.map = v → u.eval (q.map.ring b) = u.eval a := by
    refine Submodule.mul_induction_on (h.forms g k m) ?_ fun _ _ a b => ⟨by simpa using add_mem a.1 b.1, fun v => ?_⟩
    · rintro _ ⟨b, m, rfl⟩ _ ⟨a, n, rfl⟩
      erw [pure]
      exact ⟨Submodule.smul_mem _ _ n, fun v => ⟨v.eval a • b, Submodule.smul_mem _ _ m, by simp [mul_comm], fun u e =>
        e ▸ (map_smul (u.map q.map).eval _ b).trans ((mul_comm ..).trans (map_mul u.eval ..).symm)⟩⟩
    obtain ⟨⟨x, m, p, q⟩, y, n, r, t⟩ := And.intro (a.2 v) (b.2 v)
    exact ⟨_, add_mem m n, by simp only [map_add, p, r], fun u e => by simp only [map_add, q u e, t u e]⟩
  refine (mem_ideal d).2 fun v o => ?_
  obtain ⟨b, m, e, k⟩ := e v
  rw [e, eq_of_coords m (zero_mem _) fun w => ?_, map_zero]
  obtain ⟨u, rfl, rfl⟩ := h.points v w
  exact ((k u rfl).trans (z u o)).trans (map_zero _).symm

theorem mem_vanishing {f : W ⟶ obj P} (same : Same f.map) (inj : Injective f.map.ring) (deg : degree f = degree q + degree p) {π} (im : ∀ u, π (image f u) = image p u)
    (s c n) {g a} (m : a ∈ (obj P).var.deg g) : f.map.ring a ∈ (((vanishing s c).ideal fun _ => n).map (obj X).e.reduce).map p.map.ring ↔
      a ∈ ((vanishing (π ⁻¹' s) c).ideal fun _ => n).map (obj P).e.reduce := by
  have unit {X : Factor} (g : (obj X).var.G) : g = g () • degree (𝟙 _) := funext fun _ => (mul_one (g ())).symm
  have sum (n : ℤ) : f.map.deg (n • degree (𝟙 _)) = q.map.deg (n • degree (𝟙 _)) + p.map.deg (n • degree (𝟙 _)) := by
    rw [map_zsmul, map_zsmul, map_zsmul, ← smul_add]; exact congrArg _ deg
  have := (homog_pow (image (𝟙 (obj P)) ⁻¹' (π ⁻¹' s)) ⌈c * (n : ℕ)⌉₊).2
  rw [map_vanishing, map_vanishing, ← h.sat_map, ← same.mem_sat inj m, Ideal.map_pow, Ideal.map_pow]
  refine SetLike.ext_iff.1 (le_antisymm (sat_pow ?_ _) (sat_pow (le_trans ?_ le_sat) _)) _ <;>
    refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun b ⟨⟨g, m⟩, z⟩ => ?_) <;> rw [unit g] at m
  swap; · exact h.mem_map (sum _ ▸ f.map.map_mem m) fun u o => z (u.map f.map) (by simpa [im] using o)
  obtain ⟨n, m⟩ : ∃ n : ℕ, b ∈ (obj X).var.deg (n • degree (𝟙 _)) := have ⟨_, h, _, e⟩ := exists_poly m; ⟨_, e ▸ aeval_mem (form_mem _) h⟩
  refine mem_sat_of (((obj Y).e.system ()).along q.map) fun j => ⟨n, ?_⟩
  obtain ⟨c, d, e : f.map.ring c = _⟩ := same.forms ((n : ℤ) • degree (𝟙 _)) (x := form q j ^ n * p.map.ring b)
    (W.var.mul_mem (W.var.pow_mem (form_mem q j) n) (p.map.map_mem m) (by rw [sum]; simp only [natCast_zsmul, map_nsmul]; rfl))
  refine Set.mem_of_eq_of_mem e.symm (Ideal.mem_map_of_mem _ ((mem_ideal d).2 fun v o => ?_))
  obtain ⟨u, rfl⟩ : ∃ u : W.Pt, u.map f.map = v :=
    have ⟨φ, k⟩ := same.points v
    ⟨⟨φ, fun l => v.relevant fun a m => (k a).symm.trans ((RingHom.ker_isPrime φ).radical_le_iff.2 l (same.irr (Ideal.mem_map_of_mem _ m)))⟩, Variety.Coords.ext (AlgHom.ext k)⟩
  exact (congrArg u.eval e).trans ((map_mul ..).trans (mul_eq_zero_of_right _ (z (u.map p.map) (by simpa [im] using o))))

end IsPair
end GaussianVarieties.Weil
