import Gln.GaussianModel.Varieties.Fibre.FormalJets.Main
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.ReductionModPrime
import Gln.GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Jets Filter Module Contract Finset TensorProduct
open CategoryTheory hiding Mod

variable {A k : Type} [CommRing A] {X : Variety A} {S : Blocks} {P : Factor} {m : ℕ}

variable (A S) in
def General : Prop := ∀ (k : Type) [CommRing k] [Algebra A k] (Y : Variety k) (e : Embedded Y S) (i j), (e.system i).val j ∈ nonZeroDivisors Y.A

theorem exists_smul_mem {B : Type} [CommRing B] [IsNoetherianRing B] (N : Ideal B) : ∃ D : ℤ, D ≠ 0 ∧ ∀ f, ∀ n ≠ (0 : ℤ), n • f ∈ N → D • f ∈ N := by
  obtain ⟨_, ⟨D, z, rfl⟩, max⟩ := wellFounded_gt.has_min ((fun D : ℤ => Submodule.comap (D • LinearMap.id) N) '' {0}ᶜ) ⟨_, 1, one_ne_zero, rfl⟩
  refine ⟨D, z, fun f n z' m => (eq_of_le_of_not_lt (fun f m => ?_) (max _ ⟨n * D, mul_ne_zero z' z, rfl⟩)).ge (show (n * D) • f ∈ N from ?_)⟩
  · exact Set.mem_of_eq_of_mem (s := N) (mul_smul n D f) (zsmul_mem (K := N) m n)
  · rw [mul_comm, mul_smul]; exact zsmul_mem m D

theorem lTensor_eq_zero {B : Type} [AddCommGroup B] [AddCommGroup k] {x : B →ₗ[ℤ] B} (inj : Injective x) {D : ℤ} (d : D ≠ 0)
    (h : ∀ f, ∀ n ≠ (0 : ℤ), n • f ∈ x.range → D • f ∈ x.range) {t} (z : x.lTensor k t = 0) : D • t = 0 := by
  let N := x.range.comap (D • LinearMap.id)
  have : IsTorsionFree ℤ (B ⧸ N) := .of_smul_eq_zero fun n => N.mkQ_surjective.forall.2 fun f z => or_iff_not_imp_left.2 fun ne =>
    (Submodule.Quotient.mk_eq_zero N).2 (h f _ (mul_ne_zero d ne) (Set.mem_of_eq_of_mem (mul_smul ..) ((Submodule.Quotient.mk_eq_zero N).1 z)))
  let y : B →ₗ[ℤ] N := x.codRestrict N fun b => x.range.smul_mem D ⟨b, rfl⟩
  let r : N →ₗ[ℤ] B := (LinearEquiv.ofInjective x inj).symm ∘ₗ (D • LinearMap.id).restrict (p := N) (q := x.range) fun _ => id
  have : y.lTensor k t = 0 := LinearMap.lTensor_injective_of_exact_of_flat N.mkQ N.mkQ_surjective N.subtype N.injective_subtype (LinearMap.exact_subtype_mkQ N) k
    (by rw [← LinearMap.lTensor_comp_apply, map_zero]; exact z)
  replace := congrArg (r.lTensor k) this
  rwa [← LinearMap.lTensor_comp_apply, show r ∘ₗ y = D • .id from LinearMap.ext fun b => (LinearEquiv.ofInjective x inj).symm_apply_eq.2 (Subtype.ext (x.map_smul D b).symm),
    LinearMap.lTensor_smul, LinearMap.lTensor_id, map_zero] at this

theorem exists_model [CommRing k] {Y : Variety k} (e : Embedded Y S) {B : Type} [CommRing B] {π : S.Poly ℤ →+* B} (s : Surjective π) (z : ∀ f ∈ S.ideal ℤ, π f = 0)
    (l : RingHom.ker π ≤ RingHom.ker (integral e)) : ∃ φ : k ⊗[ℤ] B ≃ₐ[k] Y.A, ∀ v t, φ ((LinearMap.mulLeft ℤ (π (.X v))).lTensor k t) = e.reduce (.X v) * φ t := by
  obtain ⟨φ, h⟩ := exists_toModel e π z
  obtain ⟨ψ, val⟩ : ∃ ψ : k ⊗[ℤ] B →ₐ[k] Y.A, ∀ c f, ψ (c ⊗ₜ π f) = c • integral e f :=
    ⟨AlgHom.liftEquiv ℤ k B Y.A (π.liftOfSurjective s ⟨_, l⟩).toIntAlgHom, fun c f => congrArg (c • ·) (π.liftOfRightInverse_comp_apply _ (rightInverse_surjInv s) ⟨_, l⟩ f)⟩
  have gen (v) : e.reduce (.X v) = integral e (.X v) := by simp [integral]
  refine ⟨.ofAlgHom ψ φ ((AlgHom.cancel_right e.surjective).1 <| MvPolynomial.algHom_ext fun v => by simp [gen, h, val]) (Algebra.TensorProduct.ext' fun c => s.forall.2 fun f => by simp [val, h, smul_tmul']), fun v t => ?_⟩
  exact t.inductionOn (fun c => s.forall.2 fun f => by simp [gen, val, ← π.map_mul, (integral e).map_mul, -map_mul]) fun _ _ a b => by simp only [map_add, a, b, mul_add]

theorem exists_general (S : Blocks) : ∃ D : ℕ, 0 < D ∧ ∀ (A : Type) [CommRing A], IsUnit (D : A) → General A S := by
  suffices ∀ v : S.Var, ∃ D : ℤ, D ≠ 0 ∧ ∀ (k : Type) [CommRing k] (Y : Variety k) (e : Embedded Y S), IsUnit (D : k) → e.reduce (.X v) ∈ nonZeroDivisors Y.A by
    choose D n h using this
    exact ⟨(∏ v, D v).natAbs, by simp [prod_ne_zero_iff, n], fun A _ u k _ _ Y e i j => h ⟨i, j⟩ k Y e <| isUnit_of_dvd_unit
      (Int.cast_dvd_cast _ _ (Int.dvd_natAbs.2 (dvd_prod_of_mem D (mem_univ (⟨i, j⟩ : S.Var))))) (by rw [Int.cast_natCast, ← map_natCast (algebraMap A k)]; exact u.map _)⟩
  intro v
  obtain ⟨B, _, π, _, _, s, ker⟩ : ∃ (B : Type) (_ : CommRing B) (π : S.Poly ℤ →+* B), IsNoetherianRing B ∧ IsTorsionFree ℤ B ∧ Surjective π ∧ RingHom.ker π = vanishing S :=
    ⟨_, _, Ideal.Quotient.mk (vanishing S), inferInstance, inferInstance, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨⟨C, c, hC⟩, D, d, hD⟩ := exists_smul_mem (S.ideal ℤ), exists_smul_mem (.span {π (.X v)})
  have model {k : Type} [CommRing k] {Y : Variety k} (e : Embedded Y S) (u : IsUnit (C : k)) := exists_model e s (fun f m => ker.ge (mem_vanishing.2 ⟨1, by simpa⟩)) fun f m => by
    obtain ⟨n, z, m⟩ := mem_vanishing.1 (ker.le m)
    exact u.smul_eq_zero.1 (by rw [Int.cast_smul_eq_zsmul, ← map_zsmul]; exact integral_eq_zero e (hC f n z m))
  refine ⟨C * D, mul_ne_zero c d, fun k _ Y e u => mem_nonZeroDivisors_iff_left.2 fun f z => ?_⟩
  rw [Int.cast_mul, IsUnit.mul_iff] at u
  have inj : Injective (LinearMap.mulLeft ℤ (π (.X v))) := (injective_iff_map_eq_zero _).2 fun b z => by
    obtain ⟨φ, h⟩ := model (S.embedded Qbar) (by simpa)
    refine Algebra.TensorProduct.includeRight_injective (R := ℤ) (A := Qbar) (B := B) Int.cast_injective (φ.injective ?_)
    simpa using (Weil.coord_regular (S.embedded Qbar) v.1 v.2).1 _ ((h v (1 ⊗ₜ b)).symm.trans (by rw [LinearMap.lTensor_tmul, z, tmul_zero, map_zero]))
  obtain ⟨φ, h⟩ := model e u.1
  obtain ⟨t, rfl⟩ := φ.surjective f
  have := lTensor_eq_zero inj d (by simpa only [Ideal.mem_span_singleton', mul_comm _ (π _), LinearMap.mem_range, LinearMap.mulLeft_apply] using hD)
    ((map_eq_zero_iff φ φ.injective).1 ((h v t).trans z))
  exact u.2.smul_eq_zero.1 (by rw [Int.cast_smul_eq_zsmul, ← map_zsmul, this, map_zero])

section
variable [e : Embedded X S] [Field k] [Algebra A k] {Y : Variety k} (e' : Embedded Y S) {p : A}

variable (k p) in
structure IsResidue : Prop where
  ne : p ≠ 0
  onto : Surjective (algebraMap A k)
  zero (a) : algebraMap A k a = 0 ↔ p ∣ a

variable (X) in
theorem IsResidue.reduces [base : Base X] (h : IsResidue k p) : Reduces (e.change e') p :=
  have := base.flat; have := base.domain
  ⟨e.change_surjective e' h.onto, e.change_eq_zero e' h.onto h.zero, e.degree.surjective.forall₂.2 (by simp), fun _ => (smul_eq_zero_iff_right h.ne).1⟩

theorem IsResidue.torsion [Base X] (h : IsResidue k p) {E : X.Mod} (c : Clean (e.change e') p E) {m : E} (z : p • m = 0) : m ∈ X.torsion E := by
  have H := h.reduces X e'
  refine mem_torsion_iff_forms.2 fun x => Mod.injOn_iff (f := p • 𝟙 E).1 (Variety.injOn_iff.2 fun x _ m z => ?_) x (Set.mem_univ x) m z
  by_cases n : algebraMap A _ p ∈ x.ideal
  swap; exact ⟨_, n, (algebraMap_smul ..).trans z⟩
  have le := H.ker.trans_le ((Ideal.span_singleton_le_iff_mem _).2 n)
  have eq := SetLike.ext_iff.1 ((Ideal.comap_map_of_surjective' _ H.surj x.ideal).trans (sup_eq_left.2 le))
  have prime := Ideal.map_isPrime_of_surjective H.surj le
  exact (clean_iff.1 c { ideal := x.ideal.map (e.change e').ring, relevant l := x.relevant (e.irr_le_iff.2 ((e'.irr_le_iff.1 l).imp fun i h j => (eq _).1 (by simpa using h j))) }
    m z).imp fun a => And.imp_left (H.mem_pt.trans (eq a)).not.1

end

variable [e : Embedded X (P.power m)] [base : Base X]

theorem localCompleteIntersection_graph [Field k] [Algebra A k] {Y : Variety k} (e' : Embedded Y (P.power m)) {q σ} {Φ : Map Y Y} [Φ.Linear]
    (h : ∀ i j, Φ.ring ((e'.system (σ i)).val j) = (e'.system i).val j ^ q) : (Y.prod Y).IsLocalCompleteIntersection ((Map.id Y).pair Φ).imageIdeal ∧
    ∀ y : (Y.prod Y).Point, ((e.graph q σ).map (e.two.change e'.two).ring).map (algebraMap _ y.Ring) = ((Map.id Y).pair Φ).imageIdeal.map (algebraMap _ y.Ring) :=
  have ⟨_, p⟩ := e'.smooth_of_jacobian fun i => (base.jacobian i).tower k
  ⟨(Map.isLocalCompleteIntersectionOf_imageIdeal _ (p.prod p) p).isLocalCompleteIntersection₂, e.map_graph q σ e' ▸ map_of_near (e'.graph_le h) fun x _ => e'.exists_mul_mem_graph h x⟩

theorem mem_graph_of_smul {σ t g f} {r : A} (good : ((X.prod X).O.quot (e.graph 1 σ ^ t)).Good g) (n : r ≠ 0) (hf : f ∈ (X.prod X).deg g) (h : r • f ∈ e.graph 1 σ ^ t) :
    f ∈ e.graph 1 σ ^ t := by
  have := base.domain; have := base.principal; have := base.flat
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (n rfl).elim
  | unit r u => exact (Submodule.smul_mem_iff_of_isUnit (Submodule.restrictScalars A _) u).1 h
  | mul r p z prime ih =>
    have := PrincipalIdealRing.isMaximal_of_irreducible prime
    obtain ⟨k, _, _, H⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra A k), IsResidue k p :=
      letI := Ideal.Quotient.field (A ∙ p); ⟨A ⧸ A ∙ p, this, Ideal.Quotient.algebra A, prime.ne_zero, Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_dvd p⟩
    let e' := (P.power m).embedded k
    have ⟨lci, near⟩ := localCompleteIntersection_graph (X := X) (q := 1) (σ := σ) e' (Φ := e'.permute σ⁻¹) fun i j => by rw [e'.permute_system, pow_one]; exact congrArg (fun i => (e'.system i).val j) (σ.symm_apply_apply i)
    have sys (i j) : (e.permute σ⁻¹).ring ((e.system (σ i)).val j) = (e.system i).val j ^ 1 := by
      rw [e.permute_system, pow_one]; exact congrArg (fun i => (e.system i).val j) (σ.symm_apply_apply i)
    have c := (H.reduces (X.prod X) e'.two).clean_pow lci near (fun y f m => e.exists_mul_mem_graph sys _ <| (X.prod X).O.mem_of_proj_mem fun g =>
      (mem_core ((X.prod X).O.proj_mem g f)).2 <| (smul_eq_zero_iff_right prime.ne_zero).1 <| (ring_smul ..).symm.trans <|
        core_le (I := RingHom.ker _) (((X.prod X).O.proj g).map_smul p f ▸ (X.prod X).O.proj_mem_of_mem (e.graph_le sys m) g)) t
    exact ih z <| Ideal.Quotient.eq_zero_iff_mem.1 <| good.eq_zero ⟨_, Submodule.smul_mem _ r hf, rfl⟩ <|
      H.torsion e'.two c (Ideal.Quotient.eq_zero_iff_mem (a := p • r • f).2 (mul_smul p r f ▸ h))

variable (X) in
def Wide (a : ℕ) : Prop := ∀ σ, ∀ n > 0, ∀ t ≤ n, ∀ v : _ → ℕ, (∀ k, a * n ≤ v k) →
  e.two.GoodFrom (X.prod X).O (e.two.unit v) ∧ e.two.GoodFrom ((X.prod X).O.sub (e.graph 1 σ ^ t)) (e.two.unit v)

variable (X) in
theorem exists_wide : ∃ a, Wide X a := by
  have := base.noetherian
  refine (eventually_all.2 fun σ => ?_).exists (f := atTop)
  obtain ⟨⟨c, o⟩, g, h⟩ := e.two.exists_goodFrom (X.prod X).O, e.exists_good_graph 1 σ
  filter_upwards [eventually_le c, eventually_size (S := (P.power m).prod _) g] with a l l' n p t le v big
  exact ⟨o.mono fun k => (l (fun _ => n) (fun _ => p) k).trans (big k),
    (h t).mono fun k => le_trans (by cases k <;> simpa) ((l' ⟨fun _ => n, fun _ => n, fun _ => p, le_rfl⟩ k).trans (big k))⟩

theorem Wide.nice {a n t : ℕ} (h : Wide X a) (σ) (p : 0 < n) (l : t ≤ n) {v} (big : ∀ k, a * n ≤ v k) :
    Seq ((X.prod X).O.sub (e.graph 1 σ ^ t) |>.twist (e.two.unit v)) ((X.prod X).O.twist (e.two.unit v)) ((X.prod X).O.quot (e.graph 1 σ ^ t) |>.twist (e.two.unit v)) := by
  have := base.noetherian
  obtain ⟨o, s⟩ := h σ n p t l v big
  have ex := LinearMap.exact_subtype_mkQ (e.graph 1 σ ^ t)
  have q : e.two.GoodFrom ((X.prod X).O.quot (e.graph 1 σ ^ t)) (e.two.unit v) := fun w =>
    Mod.good₃ (f := Mod.incl ..) (g := Mod.toQuot ..) Subtype.val_injective ex (Submodule.mkQ_surjective _) (s w) (o w)
  have tw {E} (r : e.two.GoodFrom E (e.two.unit v)) : e.two.GoodFrom (E.twist (e.two.unit v)) 0 := Embedded.goodFrom_twist.2 (by simpa only [zero_add])
  refine ⟨⟨inferInstance, tw s, fun c m n z => Subtype.ext ((nice_line o).flat c m n congr(($z).1))⟩, nice_line o, ⟨inferInstance, tw q, ?_⟩,
    Mod.twistMap (Mod.incl ..) _, Mod.twistMap (Mod.toQuot ..) _, tw s, tw o, tw q, ex.apply_apply_eq_zero, .of_exact Subtype.val_injective ex (Submodule.mkQ_surjective _)⟩
  rintro g _ r c ⟨f, m, rfl⟩ n z
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_graph_of_smul (q.at (by simpa only [add_sub_cancel_right])) n m (Ideal.Quotient.eq_zero_iff_mem.1 z))

variable [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar]

theorem Wide.models {a b : ℕ} (h : Wide X a) (gen : General A ((P.power m).prod (P.power m))) (σ) {c : ℝ} (l : c ≤ 1) (t : Fin m → ℝ) {u v : _ → ℕ} (p : 0 < ⨅ k, u k)
    (big : ∀ k, a * ⨅ k, u k ≤ v k) (eq : v + Sum.elim (fun k => ⌈t k * (⨅ k, u k : ℕ)⌉₊) 0 = b • u) :
    (Ord.ideal fun u => Ord.graphIdeal X σ c t (⨅ k, u k)).Models b u (((X.prod X).O.sub (e.graph 1 σ ^ ⌈c * (⨅ k, u k : ℕ)⌉₊)).twist (e.two.unit v)) := by
  set n := ⨅ k, u k
  have s := h.nice (t := ⌈c * n⌉₊) σ p (Nat.ceil_le.2 (mul_le_of_le_one_left n.cast_nonneg l)) big
  set J := e.graph 1 σ ^ ⌈c * n⌉₊
  let x := ∏ k, (e.two.system (.inl k)).val 0 ^ ⌈t k * n⌉₊
  have hx : x ∈ (X.prod X).deg (b • e.two.unit u - e.two.unit v) := by
    convert! SetLike.prod_pow_mem_graded (X.prod X).deg _ _ (fun k => ⌈t k * n⌉₊) fun k (_ : k ∈ univ) => (e.two.system (.inl k)).mem 0 using 2
    rw [← e.two.unit_times, ← eq, e.two.unit_plus, add_sub_cancel_left]
    simp only [Embedded.system, Embedded.unit, ← map_nsmul, ← map_sum]
    exact congrArg _ (funext (by rintro (i | i) <;> simp [Pi.single_apply]))
  have reg (k : Type) [CommRing k] [Algebra A k] (Y : Variety k) (e' : Embedded Y ((P.power m).prod (P.power m))) :=
    prod_mem fun j (_ : j ∈ univ) => pow_mem (gen k Y e' (.inl j) 0) ⌈t j * n⌉₊
  let μ : (X.prod X).O.twist (e.two.unit v) ⟶ (X.prod X).O.twist (b • e.two.unit u) := ⟨.lsmul _ _ x, fun m => (X.prod X).mul_mem hx m⟩
  have inj : Injective μ.hom := (injective_iff_map_eq_zero _).2 (reg A _ e.two).1
  refine ⟨Mod.piLift fun _ => Mod.twistMap (Mod.incl ..) _ ≫ μ, s.left, fun _ _ z => Subtype.ext (inj congr($z ())),
    fun _ f _ => Ideal.mem_span_singleton_mul.trans ⟨fun ⟨g, m, z⟩ => ⟨⟨g, m⟩, funext fun _ => z⟩, fun ⟨g, z⟩ => ⟨g.1, g.2, congr($z ())⟩⟩, fun d f r hf ne mem => ?_⟩
  obtain ⟨g, mem, (z : x * g = r • f ())⟩ := Ideal.mem_span_singleton_mul.1 mem
  let e' := ((P.power m).prod (P.power m)).embedded (A ⧸ Ideal.span {r})
  have zero {f} := e.two.change_eq_zero e' (f := f) Ideal.Quotient.mk_surjective (Ideal.Quotient.eq_zero_iff_dvd r)
  obtain ⟨g, rfl⟩ := zero.1 ((reg _ _ e').1 ((e.two.change e').ring g) (by simpa only [x, map_mul, map_prod, map_pow, Embedded.change_system] using zero.2 ⟨_, z.symm⟩))
  replace z : μ g = f () := have := (inferInstance : Base (X.prod X)).flat; smul_right_injective (X.prod X).A ne ((mul_smul_comm ..).symm.trans z)
  obtain ⟨g', hg, z'⟩ := Mod.exists_preimage μ (g := d • e.two.unit u) ((X.prod X).O.mem_of_eq (hf ()) (add_smul ..)) ⟨g, z⟩
  obtain rfl := inj (z'.trans z.symm)
  exact Ideal.mem_span_singleton_mul.2 ⟨g', Ideal.Quotient.eq_zero_iff_mem.1 (s.right.flat (e.two.smul_mem_cone d u) ⟨_, hg, rfl⟩ ne (Ideal.Quotient.eq_zero_iff_mem.2 mem)), z⟩

theorem Ord.jets_graph {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {P : Factor} {m : ℕ} {X : Variety A} [Embedded X (P.power m)] [Base X] (𝒩 s D σ t r) :
    Ord.jets 𝒩 s D (Ord.graph X σ t r) = ∑ w ∈ D.support, ∑ c ∈ r.support, D w • r c • (w.map (Ord.jet 𝒩 s)).prod (Ord.graph X σ t (.single c 1)) := by
  simp only [Ord.graph, Finsupp.linearCombination_single, one_smul]
  simp only [Ord.jets, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, map_sum, map_smul, smul_comm (r _)]

theorem _root_.GaussianVarieties.Contract.Place.tendsto_N {A : Type} [CommRing A] [Algebra A Qbar] (v : Place A) : Tendsto v.N v.filter atTop :=
  tendsto_atTop.2 fun n => (v.dvd _ n.succ_pos).mono fun i h => Nat.le_of_succ_le (Nat.le_of_dvd (v.pos i) h)

end GaussianVarieties.Fibre
