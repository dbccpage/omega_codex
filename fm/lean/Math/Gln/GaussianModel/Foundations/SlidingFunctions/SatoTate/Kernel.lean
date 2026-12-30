import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Orthogonality
import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Representations
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.Mostow

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix Filter Topology NumberField ComplexConjugate
open Systems hiding kernel classes

theorem polynomials.exists_eval {n f} (m : f ∈ polynomials (Mat n)) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ, ∀ x, p.eval (fun i => x i.1 i.2) = f x :=
  polynomials.monomials m (fun _ a b => ⟨∏ i, .X (a i, b i), by simp [tensor_apply]⟩) (fun _ _ ⟨p, e⟩ ⟨q, f⟩ => ⟨p + q, by simp [e, f]⟩)
    fun c _ ⟨p, e⟩ => ⟨c • p, by simp [e]⟩

theorem exists_form {Γ : Type} [Group Γ] {n} {ρ : Γ →* Mat n} (s : IsSemisimple ρ) (a : Algebraic (envelope (MonoidHom.mrange ρ))) :
    ∃ H, IsForm (envelope (MonoidHom.mrange ρ)) (mats H) := by
  obtain ⟨x, h⟩ := Chevalley.mostow ρ s
  simp only [← inner_apply] at h
  let G := (envelope (MonoidHom.mrange ρ)).comap (inner x).symm
  have p : IsPoly (inner x).symm := .linear (inner x).symm.toLinearMap
  have b : Algebraic G := ⟨fun g m => zariski.map m _ (fun _ => id) p, fun {g} m => by
    rw [← a.det m, ← det_units_conj x ((inner x).symm g), ← inner_apply, AlgEquiv.apply_symm_apply]⟩
  refine (Submonoid.map_comap_eq_of_surjective (inner x).symm.surjective (envelope (MonoidHom.mrange ρ)) ▸ (b.isForm fun g m f q z => ?_).map (inner x).symm).exists_mats
  obtain ⟨P, e⟩ := polynomials.exists_eval (p.pull q)
  specialize h P
  simp only [e, AlgEquiv.symm_apply_apply] at h
  suffices (fun y => conj (f ((inner x).symm (star (inner x y))))) ∈ polynomials _ by
    simpa using m _ this (forall_mem_range.2 fun γ => (map_eq_zero _).2 (h (fun γ => z _ ⟨γ, rfl⟩) γ))
  exact polynomials.induction (motive := fun f _ => (fun y => conj (f ((inner x).symm (star (inner x y))))) ∈ polynomials _)
    (fun L => dual_mem ⟨⟨fun y => conj (L ((inner x).symm (star (inner x y)))), by simp⟩, by simp⟩) (fun c => Subalgebra.algebraMap_mem _ (conj c))
    (fun _ _ _ _ a b => by simp only [Pi.add_apply, map_add]; exact add_mem a b) (fun _ _ _ _ a b => by simp only [Pi.mul_apply, map_mul]; exact mul_mem a b) q

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) {𝔭 : PrimeIndex k}
  {σ : k.fixingSubgroup} {t : ℂ}

def chi : k.fixingSubgroup →* ℂ where
  toFun σ := cyclo ι σ
  map_one' := (zpow_one _).symm.trans (cycloPow ι 1).map_one
  map_mul' σ τ := by simpa only [cycloPow_apply, zpow_one, Subgroup.coe_mul] using (cycloPow ι 1).map_mul σ τ

def cover : Subgroup (k.fixingSubgroup × ℂˣ) := ((chi ι).coprod (Units.coeHom ℂ ^ 2)).ker

def normal : cover (k := k) ι →* Mat S.r where
  toFun x := x.1.2.1 ^ w • S.hom ι x.1.1
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow, smul_smul, mul_comm]

def core : Submonoid (Mat S.r) := envelope (MonoidHom.mrange (normal S ι w))

variable {S ι w}

theorem point_mul (σ τ) : point S ι (σ * τ) = point S ι σ * point S ι τ := ((S.hom ι).prod (chi ι)).map_mul σ τ

theorem group_eq : group S ι = Units.val '' ((envelope (MonoidHom.mrange ((S.hom ι).prod (chi ι)))).units : Set (Mat S.r × ℂ)ˣ) := by
  ext x; constructor
  · rintro ⟨m, x, rfl⟩; exact ⟨x, ⟨m, envelope.inv_mem m⟩, rfl⟩
  · rintro ⟨x, m, rfl⟩; exact ⟨m.1, x.isUnit⟩

theorem group_mul {x y} (a : x ∈ group S ι) (b : y ∈ group S ι) : x * y ∈ group S ι :=
  ⟨(envelope (MonoidHom.mrange ((S.hom ι).prod (chi ι)))).mul_mem a.1 b.1, a.2.mul b.2⟩

theorem point_mem (σ) : point S ι σ ∈ group S ι := ⟨subset_zariski ⟨σ, rfl⟩, (Group.isUnit σ).map ((S.hom ι).prod (chi ι))⟩

theorem normal_mem (e : cyclo ι σ * t ^ 2 = 1) : t ^ w • S.hom ι σ ∈ MonoidHom.mrange (normal S ι w) :=
  ⟨⟨(σ, .mk0 t (by rintro rfl; simp at e)), e⟩, rfl⟩

theorem forall_normal {P : Mat S.r → Prop} (h : ∀ (σ : k.fixingSubgroup) (t : ℂ), t ≠ 0 → cyclo ι σ * t ^ 2 = 1 → P (t ^ w • S.hom ι σ)) :
    ∀ x ∈ MonoidHom.mrange (normal S ι w), P x := forall_mem_range.2 fun x => h _ _ x.1.2.ne_zero x.2

theorem exists_root {c : ℂ} (n : c ≠ 0) : ∃ t ≠ 0, c * t ^ 2 = 1 :=
  (IsAlgClosed.exists_pow_nat_eq c⁻¹ two_pos).imp fun t e => ⟨by rintro rfl; simp [n.symm] at e, by simp [e, n]⟩

theorem semisimple_normal [Calculus] : IsSemisimple (normal S ι w) := fun V s => ((Calculus.links S).semisimple_map ι V fun σ x m => by
  obtain ⟨t, n, e⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
  obtain ⟨γ, e⟩ := normal_mem (S := S) (w := w) e
  exact (V.smul_mem_iff (zpow_ne_zero w n)).1 (smul_mulVec (t ^ w) (S.hom ι σ) x ▸ e ▸ s γ x m)).imp fun W h =>
    ⟨fun γ x m => (smul_mulVec (γ.1.2.1 ^ w) (S.hom ι γ.1.1) x).symm.subst (motive := (· ∈ W)) (W.smul_mem _ (h.1 _ x m)), h.2⟩

theorem isClosed_point [Calculus] {f g : Mat S.r × ℂ → ℂ} (a : IsPoly f) (b : IsPoly g) : IsClosed {σ | f (point S ι σ) = g (point S ι σ)} := by
  let A : Subalgebra ℂ (Mat S.r × ℂ → ℂ) := ((adic ι).map (AlgHom.pi fun σ : k.fixingSubgroup => Pi.evalAlgHom ℂ _ σ.1)).comap
    (AlgHom.pi fun σ => Pi.evalAlgHom ℂ _ (point S ι σ))
  suffices polynomials _ ≤ A by
    obtain ⟨⟨u, a, e⟩, v, b, f⟩ := And.intro (this a.mem) (this b.mem)
    convert (isClosed_eq_of_adic a b).preimage (continuous_subtype_val (p := (· ∈ k.fixingSubgroup))) using 1
    ext σ; exact congr($e σ = $f σ).to_iff.symm
  refine Algebra.adjoin_le (range_subset_iff.2 fun L => ?_)
  rw [show ⇑L = (fun x => L (x.1, 0)) + L (0, 1) • Prod.snd by ext x; dsimp; rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]; simp]
  refine add_mem (polynomials.monomials (P := fun f => (fun x : Mat S.r × ℂ => f x.1) ∈ A) (dual_mem (L ∘ₗ .inl ..)) (fun d a b => ?_) (fun _ _ => add_mem)
    fun c _ m => A.smul_mem m c) (A.smul_mem ⟨_, (Calculus.operations ι).cyclo.mem_adic, rfl⟩ _)
  exact ⟨_, mem_adic (continuous_char (ρ := fun σ => .of fun _ _ : Unit => ∏ i, S.ρ σ (a i) (b i)) k.fixingSubgroup_isOpen
    (continuous_matrix fun _ _ => continuous_finsetProd _ fun _ _ => (map_continuous S.ρ).matrix_elem ..)), by ext; simp [trace, point, tensor_apply]⟩

theorem exists_goodAt [Calculus] (S : System k ℓ) : ∃ 𝔭, S.GoodAt 𝔭 :=
  have ⟨σ, ⟨_, _, g, f⟩, m⟩ := (Calculus.densities.chebotarev (usual_of_eventually (Calculus.links S).eventually_good)).exists_mem_open
    k.fixingSubgroup_isOpen ⟨1, one_mem _⟩
  (exists_frobAt (σ := ⟨σ, m⟩) g f).imp fun _ h => h.2.1

namespace OneWeight
variable [Calculus] (W : OneWeight S ι w)
include W

theorem norm_eq (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) {z} (m : z ∈ spectrum ℂ (S.hom ι σ)) : ‖z‖ = size w 𝔭 := by
  rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots (charpoly_monic _).ne_zero, ← eigen_char, S.char_hom, (S.isChar ι).eigen_eq_bind σ.2] at m
  obtain ⟨u, p, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨U, rfl⟩ := (Calculus.links S).mem_pieces.1 p
  exact congr_arg _ (W U 𝔭 σ g f z (eigen_char U.ρ σ ▸ m))

theorem scalars (n : t ≠ 0) : (t ^ w • 1, t ^ 2) ∈ group S ι := by
  obtain ⟨𝔭, g⟩ := exists_goodAt S
  have l := one_lt_sqrt 𝔭
  obtain ⟨z, e⟩ : ∃ z : ℂ, ∀ w, size w 𝔭 ^ z = t ^ w := ⟨t.log / (√(normOf 𝔭)).log, fun w => by
    rw [Complex.cpow_def_of_ne_zero size_ne_zero, size_eq, ← Complex.ofReal_zpow, ← Complex.ofReal_log (by positivity), Real.log_zpow, Complex.ofReal_mul,
      mul_assoc, mul_div_cancel₀ _ (mod_cast (Real.log_pos l).ne'), Complex.ofReal_intCast, Complex.exp_int_mul, Complex.exp_log n]⟩
  have : IsChevalleyReplica (fun a => (‖a‖ : ℂ) ^ z) (point S ι (frobAt 𝔭)) (t ^ w • 1, t ^ 2 • 1) :=
    .prod (.scalar fun a m => by rw [W.norm_eq g (frob 𝔭) m, e]) (.scalar fun a m => by
      obtain rfl : a = cyclo ι (frobAt 𝔭) := by simpa [spectrum.mem_iff, sub_eq_zero] using m
      rw [cyclo_eq g (frob 𝔭), ← zpow_natCast, ← size_eq, norm_size, e, zpow_natCast])
  rw [smul_eq_mul, mul_one] at this
  exact ⟨envelope.of_powers (M := MonoidHom.mrange ((S.hom ι).prod (chi ι))) (point_mem _).1
    (this.mem_zariski (by simp) (by simp [Complex.mul_cpow_ofReal_nonneg])), by simp [Prod.isUnit_iff, isUnit_iff_isUnit_det, n, zpow_ne_zero]⟩

theorem mem_core {x} : x ∈ core S ι w ↔ (x, 1) ∈ zariski (range (point S ι)) := by
  refine ⟨fun m => zariski.map m (·, (1 : ℂ)) (forall_normal fun σ t n e => ?_), fun m f p z => ?_⟩
  · simpa [point, e] using! (group_mul (point_mem σ) (W.scalars n)).1
  obtain ⟨N, a, b, p, q, e⟩ : ∃ (N : ℕ) (a b : Mat S.r × ℂ → ℂ), IsPoly a ∧ IsPoly b ∧
      ∀ x (c t : ℂ), c * t ^ 2 = 1 → a (x, c) + t * b (x, c) = c ^ N * f (t ^ w • x) := by
    refine polynomials.monomials p (fun d i j => ?_) (fun _ _ ⟨N, a, b, _, _, e⟩ ⟨M, a', b', _, _, f⟩ => ?_) fun s _ ⟨N, a, b, _, _, e⟩ => ?_
    · obtain ⟨N, M, r, l, e⟩ : ∃ N M r : ℕ, r < 2 ∧ w * d = (2 * N + r : ℕ) - (2 * M : ℕ) := ⟨(w * d / 2).toNat, (-(w * d / 2)).toNat, (w * d % 2).toNat, by omega⟩
      have p (s : ℂ) : IsPoly fun x : Mat S.r × ℂ => s * x.2 ^ M * tensor d x.1 i j := .mul (by fun_prop) ((isPoly_tensor.comp IsPoly.id.fst).entry i j)
      refine ⟨N, _, _, p (1 - r), p r, fun x c t h => ?_⟩
      have n : t ≠ 0 := by rintro rfl; simp at h
      simp only [tensor_smul, ← zpow_natCast (t ^ w), ← _root_.zpow_mul, e, zpow_sub₀ n, eq_inv_of_mul_eq_one_left h]
      simp only [zpow_natCast, pow_add, pow_mul]
      interval_cases r <;> simp <;> field_simp
    · exact ⟨N + M, fun x => x.2 ^ M * a x + x.2 ^ N * a' x, fun x => x.2 ^ M * b x + x.2 ^ N * b' x, by fun_prop, by fun_prop,
        fun x c t h => by dsimp; linear_combination c ^ M * e x c t h + c ^ N * f x c t h⟩
    · exact ⟨N, (s * a ·), (s * b ·), by fun_prop, by fun_prop, fun x c t h => by dsimp; linear_combination s * e x c t h⟩
  refine .trans (by simpa using (e x 1 1 (by simp)).symm) (m _ (p.add q).mem (forall_mem_range.2 fun σ => ?_))
  obtain ⟨t, n, h⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
  have k (t) (h : cyclo ι σ * t ^ 2 = 1) : a (point S ι σ) + t * b (point S ι σ) = 0 := (e _ _ t h).trans (mul_eq_zero_of_right _ (z _ (normal_mem h)))
  apply mul_left_cancel₀ n
  linear_combination (t + 1) / 2 * k t h + (t - 1) / 2 * k (-t) (by simpa)

theorem mem_kernel {g} : g ∈ kernel S ι ↔ g.1 ∈ core S ι w := by simp [kernel, group, Prod.isUnit_iff, W.mem_core]

theorem isGroup_iff {H} : IsGroup S ι H ↔ IsMaximal (core S ι w) H := by simp only [IsGroup, IsMaximal, subset_def, W.mem_kernel, SetLike.mem_coe]

theorem det_sq (I : IntegerTraces) (σ) : (S.hom ι σ).det ^ 2 = (cyclo ι σ ^ w) ^ S.r := by
  obtain ⟨a, b, e⟩ : ∃ a b : ℕ, w = a - b := ⟨w.toNat, (-w).toNat, by omega⟩
  have c : IsClosed {σ | (S.hom ι σ).det ^ 2 = (cyclo ι σ ^ w) ^ S.r} := by
    simp only [e, zpow_sub₀ cyclo_ne_zero, zpow_natCast, div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ cyclo_ne_zero))]
    exact isClosed_point (S := S) (f := fun x => x.1.det ^ 2 * (x.2 ^ b) ^ S.r) (g := fun x => (x.2 ^ a) ^ S.r) (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ c ((Calculus.densities.chebotarev (usual_of_eventually (Calculus.links S).eventually_good)).preimage
    k.fixingSubgroup_isOpen.isOpenMap_subtype_val σ)
  rintro (σ : k.fixingSubgroup) ⟨p, -, g, f⟩
  obtain ⟨𝔭, -, g, f⟩ := exists_frobAt g f
  obtain ⟨Q, q, -⟩ := I k ℓ S 𝔭 g
  obtain ⟨d, i⟩ : ∃ d : ℤ, (S.hom ι σ).det = d := ⟨(-1) ^ S.r * Q.coeff 0, (ι.map_det _).symm.trans (by simp [det_eq_sign_charpoly_coeff, q σ f])⟩
  have : ‖(S.hom ι σ).det‖ = size w 𝔭 ^ S.r := by
    rw [det_eq_prod_roots_charpoly]
    refine (map_multiset_prod (Complex.ofRealHom.toMonoidHom.comp (normHom (α := ℂ)).toMonoidHom) _).trans ?_
    rw [Multiset.map_congr rfl (g := fun _ => size w 𝔭) fun z m => by
      exact W.norm_eq g f (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))]
    simp [IsAlgClosed.card_roots_eq_natDegree]
  calc (S.hom ι σ).det ^ 2 = ‖(S.hom ι σ).det‖ ^ 2 := by rw [← Complex.ofReal_pow]; simp [i]
    _ = _ := by rw [this, cyclo_eq g f, size_eq]; simp only [← zpow_natCast, ← _root_.zpow_mul]; ring_nf

theorem algebraic (I : IntegerTraces) : Algebraic (core S ι w) where
  closed _ m := zariski.trans m subset_rfl
  det m := zariski.eq m (·.det ^ 2) (fun _ => 1) <| forall_normal fun σ t _ e => calc
    _ = ((cyclo ι σ * t ^ 2) ^ w) ^ S.r := by rw [det_smul, mul_pow, W.det_sq I]; simp only [sq, mul_zpow, Fintype.card_fin]; ring
    _ = 1 := by simp [e]

theorem isForm (I : IntegerTraces) {H} (h : IsGroup S ι H) : IsForm (core S ι w) (mats H) :=
  have ⟨_, f⟩ := exists_form semisimple_normal (W.algebraic I)
  f.of_maximal (W.algebraic I) (W.isGroup_iff.1 h)

end GaussianFoundations.SlidingFunctions.SatoTate.OneWeight
