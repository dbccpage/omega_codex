import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.StrictHenselisation
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Immersions

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open MvPowerSeries Module Torus
open scoped ComplexOrder

variable {P : QPlace} {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H : Matrix ι ι ℂ} {Λ L : Submodule ℤ V} {F : V → MvPowerSeries ι Qbar}

variable (P A Λ) in
def Fixed : Prop := ∀ σ, P.Inertia σ → ∃ t : Germ ι ι Qbar, ∀ H, A.Ample Λ H → ∀ F ∈ A.Θ Λ H, ∃ G ∈ A.Θ Λ H, ∀ a, Λ.mkQ a ∈ tame Λ P.p → (F a).map σ = t.pull (G a)

theorem Fixed.unram (h : Fixed P A Λ) : Unram P A Λ := fun σ i H am F m =>
  ((h σ i).choose_spec H am F m).imp fun _ => .imp_right fun e a t => by simpa using congr(constantCoeff $(e a t)).symm

theorem pow_mem_Θ (m : F ∈ A.Θ Λ H) {n : ℕ} (p : 0 < n) : F ^ n ∈ A.Θ Λ (n • H) := by
  induction n, p using Nat.le_induction with
  | base => simpa
  | succ n _ ih => rw [pow_succ, succ_nsmul]; exact mul_mem_Θ ih m

theorem scalar_cls (m : ℕ) : (Hom.scalar A m).cls H = m ^ 2 • H := by classical simp [Hom.cls, Matrix.map_smul', smul_smul, -nsmul_eq_mul]; module

theorem scalar_map (m : ℕ) (a) : (Hom.scalar A m).map a = m • a := Nat.cast_smul_eq_nsmul ℚ m a

theorem Fixed.transfer (h : Fixed P A Λ) (φ ψ : A.Hom A) (inv : ∀ a, φ.map (ψ.map a) = a) (mem : ∀ a, a ∈ L ↔ φ.map a ∈ Λ) : Fixed P A L := fun σ i => by
  classical
  have one : ψ.mat * φ.mat = 1 := mul_eq_one_comm.1 (congrArg Hom.mat (Hom.ext (φ := φ.comp ψ) (ψ := .id A) (LinearMap.ext inv)))
  have back (a) : ψ.map (φ.map a) = a := A.emb_injective (by simp [Hom.emb_map, ← Matrix.map_mul, one])
  have into : ∀ a ∈ Λ, ψ.map a ∈ L := by simp [mem, inv]
  obtain ⟨t, h⟩ := h σ i
  refine ⟨((Germ.ofMatrix ψ.mat).comp t).comp ((Germ.ofMatrix φ.mat).map σ), fun H am F m => ?_⟩
  obtain ⟨G, k, e⟩ := h (ψ.cls H) ⟨am.1.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit ((IsUnit.of_mul_eq_one _ one).map toC.mapMatrix)),
    fun a i b j => ψ.form_cls H a b ▸ am.2 _ (into a i) _ (into b j)⟩ _ (ψ.pull_mem_Θ into m)
  refine ⟨φ.pull G, ?_, fun a t => ?_⟩
  · convert φ.pull_mem_Θ (fun a => (mem a).1) k
    simp only [Hom.cls, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc, ← Matrix.map_mul, one]
  have cancel {P Q : Matrix ι ι Qbar} (e : P * Q = 1) (u) : (Germ.ofMatrix Q).pull ((Germ.ofMatrix P).pull u) = u := by simp [← Germ.comp_pull, Germ.ofMatrix_comp, e]
  rw [Germ.comp_pull, Germ.comp_pull, Hom.pull_apply, cancel (mul_eq_one_comm.1 one), ← e _ (tame_map _ (fun a => (mem a).1) t), ← Germ.map_pull, Hom.pull_apply, cancel one, back]

variable [Λ.IsLattice ℚ] [L.IsLattice ℚ]

omit [Λ.IsLattice ℚ] in
theorem exists_coprime_le {p} (h : LeAt p L Λ) : ∃ m : ℕ, m.Coprime p ∧ ∀ a ∈ L, m • a ∈ Λ := by
  obtain ⟨s, rfl⟩ := ‹L.IsLattice ℚ›.fg
  choose! n c m using fun a i => tame_iff.1 (h a (Submodule.subset_span i))
  refine ⟨∏ a ∈ s, n a, .prod_left c, Submodule.span_le (p := Λ.comap ((∏ a ∈ s, n a) • LinearMap.id)).2 fun a i => ?_⟩
  obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem n i
  exact (by rw [e, mul_nsmul]; exact nsmul_mem (m a i) k : (∏ a ∈ s, n a) • a ∈ Λ)

theorem Fixed.congr (h : Fixed P A Λ) (l : LeAt P.p Λ L) (l' : LeAt P.p L Λ) : Fixed P A L := fun σ i => by
  obtain ⟨m, c, le⟩ := exists_coprime_le l
  obtain ⟨n, d, le'⟩ := exists_coprime_le l'
  have z : (m : ℚ) ≠ 0 := by simpa using P.ne_zero_of_coprime c
  have := isLattice_divide ‹Λ.IsLattice ℚ› (inv_ne_zero z)
  have small : divide Λ (m : ℚ)⁻¹ ≤ L := fun a h => by simpa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ z] using le _ (mem_divide.1 h)
  have tm {a} (t : L.mkQ a ∈ tame L P.p) : (divide Λ (m : ℚ)⁻¹).mkQ a ∈ tame _ P.p := by
    obtain ⟨k, e, j⟩ := tame_iff.1 t
    exact tame_iff.2 ⟨_, c.mul_left (d.mul_left e), by rw [mem_divide, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ z, mul_smul]; exact le' _ j⟩
  refine (h.transfer (L := divide Λ (m : ℚ)⁻¹) (.scalar A (m : ℚ)⁻¹) (.scalar A m) (inv_smul_smul₀ z) (fun _ => .rfl) σ i).imp fun t h H am F x => ?_
  obtain ⟨G, y, e⟩ := h H (am.mono small) F (Θ_mono small x)
  have val {a} (t : L.mkQ a ∈ tame L P.p) : constantCoeff (G a) = σ (constantCoeff (F a)) := by simpa using congr(constantCoeff $(e a (tm t))).symm
  refine ⟨G, mem_Θ_of_translate am.rational y fun b j => eq_of_tame P (translate_mem_Θ am.rational y fun a k => am.2.int j (small k)) y fun a t => ?_, fun a t => e a (tm t)⟩
  replace t : L.mkQ a ∈ tame L P.p := tame_map .id small t
  obtain ⟨k, c, mem⟩ := tame_iff.1 t
  obtain ⟨r, even⟩ := am.even _ j _ mem
  have fix := (P.mem_ring.1 (P.mem_ring_of_pow (x := phase (A.form H b a)) c (toC.injective (by
    rw [map_pow, toC_phase_eq_cis_of_rat (am.rational.2 ..), cis_pow, map_one, cis_eq_one]; exact ⟨r, by simpa using even⟩)))).2 σ i
  rw [val t, ← translate_eq am.rational x j]
  simp [val (a := a + b) (by simpa [(Submodule.Quotient.mk_eq_zero L).2 j] using t), fix]

variable [A.Algebraic]

theorem exists_detects (am : A.Ample Λ H) : ∃ S : Finset V, ∀ P : QPlace, ∀ F ∈ A.Θ Λ H, (∀ a ∈ S, P.v (constantCoeff (F a)) < 1) → ∀ a, P.v (constantCoeff (F a)) < 1 := by
  obtain ⟨L, fg, h⟩ := (Pos.of am).exists_attains Λ
  refine ⟨(finite_image (Λ := Λ) fg (u := fun a => (Λ.mkQ a).out) fun l m a => by simp [(Submodule.Quotient.mk_eq_zero Λ).2 m]).toFinset, fun P F m small x => ?_⟩
  obtain ⟨q, p, n⟩ := exists_prime_ne P
  have G := good P A p n
  obtain ⟨f, m, j⟩ := exists_hasJet m
  simp only [← P.complexValuation_toC_lt_one_iff, ← j.val_eq, Set.Finite.mem_toFinset] at small ⊢
  obtain rfl | z := eq_or_ne f 0
  · simp
  obtain ⟨c, one⟩ := G.exists_norm_one (.of am m) z
  obtain ⟨a, i, l⟩ := h q _ G _ (Submodule.smul_mem _ c m) one
  rw [G.nrm_smul (.of am m)] at one
  rw [← one, map_smul, Pi.smul_apply, smul_eq_mul, map_mul] at l
  refine ((G.le_nrm (.of am m) x).trans (le_of_mul_le_mul_left l (zero_lt_iff.2 (left_ne_zero_of_mul_eq_one one)))).trans_lt (.trans_le' (small _ ⟨a, i, rfl⟩) (ge_of_eq ?_))
  simpa using (Signs.of m).periodic (.of am) P.cx _ ((Submodule.Quotient.eq Λ).1 (Λ.mkQ a).out_eq) a

variable (A Λ) in
theorem exists_fixed : ∃ K : Finset Qbar, ∀ P : QPlace, (∀ σ, P.Inertia σ → ∀ x ∈ K, σ x = x) → Fixed P A Λ := by
  classical
  obtain ⟨K, self⟩ := A.exists_conjugate_self Λ
  obtain ⟨H₀, a₀⟩ := A.exists_ample Λ
  obtain ⟨S, detect⟩ := exists_detects a₀
  have := finite_Θ a₀.1 a₀.even
  let B := finBasis Qbar (A.Θ Λ H₀)
  choose s hs using fun i => overNumberField a₀ (B i).2 0
  refine ⟨K ∪ Finset.univ.biUnion fun i => s i ∪ S.image fun a => constantCoeff ((B i).1 a), fun P fix σ inert => ⟨.id, ?_⟩⟩
  replace fix := fix σ inert
  have fix' (i) {x} (m) := fix x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩))
  obtain ⟨c, cls⟩ := self σ fun x m => fix x (by simp [m])
  have unit (H a b) : P.v (c.const H a b) = 1 := let ⟨k, p, e⟩ := c.const_pow H a b; (pow_eq_one_iff_of_nonneg zero_le p.ne').1 (by rw [← map_pow, e, map_one])
  have c0 (H) : c.const H 0 0 ≠ 0 := fun z => by simpa [z] using unit H 0 0
  let ζ (H a b) := (c.const H 0 0)⁻¹ * c.const H a b
  have conj {H F} (am : A.Ample Λ H) (m : F ∈ A.Θ Λ H) : ∃ G ∈ A.Θ Λ H, G 0 = (F 0).map σ ∧ ∀ a b, c.addr (Λ.mkQ a) = Λ.mkQ b → G b = ζ H a b • (F a).map σ := by
    obtain ⟨G, i, e⟩ := c.exists_section am F m
    rw [cls H am.rational] at i
    exact ⟨_, Submodule.smul_mem _ (c.const H 0 0)⁻¹ i, by simp [e 0 0 (by simp), c0], fun a b h => by simp [e a b h, ζ, mul_smul]⟩
  have key {H F G} (am : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (i : G ∈ A.Θ Λ H) (e : G 0 = (F 0).map σ) {a b} (h : c.addr (Λ.mkQ a) = Λ.mkQ b) :
      constantCoeff (G b) = ζ H a b * σ (constantCoeff (F a)) := by
    obtain ⟨G', j, z, k⟩ := conj am m
    rw [sub_eq_zero.1 (eq_zero_of_jet (sub_mem i j) (a := 0) (by simp [e, z])), k a b h]; simp
  have same {a} (t : Λ.mkQ a ∈ tame Λ P.p) : c.addr (Λ.mkQ a) = Λ.mkQ a := by
    obtain ⟨b, h⟩ := Λ.mkQ_surjective (c.addr (Λ.mkQ a))
    refine h ▸ (Submodule.Quotient.eq Λ).2 (not_not.1 fun ne => ?_)
    obtain ⟨q, p, n⟩ := exists_prime_ne P
    have G := good P A p n
    obtain ⟨k, cop, z⟩ := t
    obtain ⟨f, m, zero, one⟩ := G.separates a₀ (P.complexValuation_natCast_eq_one_iff.2 cop) (Λ.ker_mkQ.le (by
      rw [LinearMap.mem_ker, map_nsmul, map_sub, h, nsmul_sub, ← map_nsmul c.addr, z]; simp)) ne
    obtain ⟨r, E, e, x, j, -, repr, int⟩ := exists_bases P a₀ p n
    refine one.not_lt ?_
    rw [← sub_zero (val A H₀ f b), ← mul_zero (toC (ζ H₀ a b)), ← zero, val_eq_sum repr m.1 a, val_eq_sum repr m.1 b, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [mul_left_comm, ← mul_sub, map_mul, (j i).val_eq, (j i).val_eq, ← map_mul toC, ← map_sub]
    refine (mul_le_of_le_one_left' (mem_bdd.1 m.2 _)).trans_lt (P.complexValuation_toC_lt_one_iff.2 ?_)
    have le (a) : P.v (constantCoeff ((E i).1 a)) ≤ 1 := by
      obtain ⟨y, m, k⟩ := (G.isGreatest (.of a₀ (e i).2) (.of (e i).2)).1
      rw [← P.mem_complexValuationSubring_iff, ← (j i).val_eq]
      exact P.cx.mem_of_valuation_le_one _ ((G.le_nrm (.of a₀ (e i).2) a).trans (k.ge.trans (P.cx.valuation_le_one ⟨_, int i y m⟩)))
    obtain ⟨γ, sum⟩ : ∃ γ : _ → Qbar, (E i).1 = ∑ l, γ l • (B l).1 := ⟨B.repr (E i), by exact_mod_cast (B.sum_repr (E i)).symm⟩
    have mem := Submodule.sum_smul_mem (t := .univ) _ (σ ∘ γ) fun l _ => (B l).2
    have near := detect P _ (sub_mem mem (E i).2) (fun y m => by
      convert inert.near _ (le y) using 2
      simp [sum, fun l => fix' l (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))]) b
    rw [Pi.sub_apply, map_sub, key a₀ (E i).2 mem (by
      ext d; simp [sum, fun l => σ.eqOn_field_closure (g := .id _) (fun x m => fix' l (Finset.mem_union_left _ m)) (hs l d)]) h.symm] at near
    convert P.v.map_sub_lt (x := ζ H₀ a b * (σ (constantCoeff ((E i).1 a)) - constantCoeff ((E i).1 a))) (by simpa [ζ, unit] using inert.near _ (le a)) near using 2
    ring
  intro H am F m
  suffices ∀ a, Λ.mkQ a ∈ tame Λ P.p → ζ H a a = 1 from (conj am m).imp fun G h => ⟨h.1, fun a t => by simp [h.2.2 a a (same t), this a t]⟩
  clear_value ζ
  have scale {a} (t : Λ.mkQ a ∈ tame Λ P.p) {n : ℕ} (p : 0 < n) : ζ H (n • a) (n • a) = ζ H a a ^ n ^ 2 := by
    obtain ⟨F, m, ne⟩ := exists_Θ_unit am.1 am.even {a, n • a}
    obtain ⟨G, i, e, -⟩ := conj am m
    have pull {F} (m : F ∈ A.Θ Λ H) := scalar_cls (A := A) (H := H) n ▸ (Hom.scalar A n).pull_mem_Θ (Λ := Λ) (fun a h => scalar_map (A := A) n a ▸ nsmul_mem h n) m
    have x := key (am.nsmul (pow_pos p 2)) (pull m) (pull i) (by simp [Hom.pull_apply, e, Germ.map_pull, Matrix.map_smul']) (same t)
    have y := key (am.nsmul (pow_pos p 2)) (pow_mem_Θ m (pow_pos p 2)) (pow_mem_Θ i (pow_pos p 2)) (by simp [e]) (same t)
    simp only [Hom.pull_apply, Germ.constantCoeff_pull, scalar_map, key am m i e (same (a := n • a) (nsmul_mem t n))] at x
    simp only [Pi.pow_apply, map_pow, key am m i e (same t), mul_pow] at y
    exact (mul_right_cancel₀ (by simp [ne]) x).trans (mul_right_cancel₀ (by simp [ne]) y).symm
  have div {a} (t : Λ.mkQ a ∈ tame Λ P.p) {n : ℕ} (c : n.Coprime P.p) : ∃ b, Λ.mkQ b ∈ tame Λ P.p ∧ n • b = a := by
    have e : n • (n : ℚ)⁻¹ • a = a := by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by simpa using P.ne_zero_of_coprime c)]
    obtain ⟨k, d, i⟩ := tame_iff.1 t
    exact ⟨_, tame_iff.2 ⟨_, d.mul_left c, by rwa [mul_smul, e]⟩, e⟩
  have per {a} (t : Λ.mkQ a ∈ tame Λ P.p) {l} (i : l ∈ Λ) (z : A.form H l a = 0) : ζ H (a + l) (a + l) = ζ H a a := by
    obtain ⟨F, m, ne⟩ := exists_Θ_unit am.1 am.even {a}
    obtain ⟨G, j, e, -⟩ := conj am m
    have eq {F} (m : F ∈ A.Θ Λ H) : F (a + l) = F a := by
      simpa [z, show phase 0 = 1 from toC.injective (by simp [toC_phase_eq_cis_of_rat ⟨0, Rat.cast_zero.symm⟩])] using congrFun (translate_eq am.rational m i) a
    have := key am m j e (same (a := a + l) (by simpa [(Submodule.Quotient.mk_eq_zero Λ).2 i] using t))
    rw [eq m, eq j, key am m j e (same t)] at this
    exact (mul_right_cancel₀ (by simp [ne]) this).symm
  have lat {l} (i : l ∈ Λ) : ζ H l l = 1 := by
    obtain ⟨F, m, ne⟩ := exists_Θ_unit am.1 am.even {0}
    obtain ⟨G, j, e, -⟩ := conj am m
    rw [← zero_add l, per (by simp) i (by simp)]
    simpa [e, ne] using key am m j e (same (a := 0) (by simp))
  have two {a} (t : Λ.mkQ a ∈ tame Λ P.p) : ζ H a a ^ 2 = 1 := by
    obtain ⟨k, c, i⟩ := tame_iff.1 t
    obtain ⟨b, s, rfl⟩ := div t c
    replace t := s
    have p := Nat.pos_of_ne_zero (P.ne_zero_of_coprime c)
    rw [smul_smul, ← sq] at i
    have x := (scale t (pow_pos p 2)).symm.trans (lat i)
    have y := per t i (by simp [form_self am.1.1])
    rw [← succ_nsmul', scale t (by omega), add_sq, pow_add, pow_add, x] at y
    rw [scale t p]
    exact mul_right_cancel₀ (IsUnit.of_pow_eq_one x (by positivity)).ne_zero (by linear_combination y)
  intro a t
  obtain ⟨k, c, i⟩ := tame_iff.1 t
  obtain even | odd := k.even_or_odd
  · obtain ⟨b, s, rfl⟩ := div t (c.of_dvd_left even.two_dvd)
    rw [scale s two_pos, sq 2, pow_mul, two s, one_pow]
  obtain ⟨j, e⟩ := odd.pow (n := 2)
  simpa [scale t odd.pos, e, pow_succ _ (2 * j), pow_mul, two t] using lat i

end SteinbergForms.Abelian.Reduction
