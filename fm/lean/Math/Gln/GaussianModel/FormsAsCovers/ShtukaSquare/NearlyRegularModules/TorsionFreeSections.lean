import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs

namespace FormsAsCovers.Blur.Letters
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing
open scoped ENNReal

section
variable {R Z V : Type} [Ring R] [CommRing Z] [AddCommGroup V] [Module R V] [Module Z V] [SMulCommClass Z R V] {x y : Z} {u : V} {ε : ℝ≥0∞}

theorem length_map_add_length_inf_ker [BigLength R] {V' : Type} [AddCommGroup V'] [Module R V'] (f : V →ₗ[R] V') (A : Submodule R V) :
    moduleLength R (A.map f) + moduleLength R ↥(A ⊓ f.ker) = moduleLength R A := by
  rw [moduleLength_eq_ker_add_range (f.domRestrict A), LinearMap.range_domRestrict, add_comm, LinearMap.ker_domRestrict,
    moduleLength_congr (Submodule.equivSubtypeMap A _), Submodule.map_comap_subtype]

theorem mlen_sup_add_mlen_inf [BigLength R] (A B : Submodule R V) : moduleLength R ↥(A ⊔ B) + moduleLength R ↥(A ⊓ B) = moduleLength R A + moduleLength R B := by
  rw [← length_map_add_length_inf_ker B.mkQ (A ⊔ B), ← length_map_add_length_inf_ker B.mkQ A, Submodule.ker_mkQ, Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq,
    inf_eq_right.2 le_sup_right, add_right_comm]

variable (R V) in
def nilPart (x : Z) : Submodule R V where
  carrier := {u | ∃ n : ℕ, x ^ n • u = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨n + m, by rw [smul_add, pow_add, mul_smul, a, mul_comm, mul_smul, b]; simp⟩
  smul_mem' c _ := fun ⟨n, a⟩ => ⟨n, by rw [smul_comm, a, smul_zero]⟩

theorem mem_nilPart : u ∈ nilPart R V x ↔ x ∈ (Ideal.torsionOf Z V u).radical := .rfl

theorem nilPart_mono (h : x ∣ y) : nilPart R V x ≤ nilPart R V y := fun _ m => mem_nilPart.2 (Ideal.mem_of_dvd _ h (mem_nilPart.1 m))

variable [Algebra ℚ R]

theorem nilPart_inf_le (n : ℕ) : nilPart R V (∏ k ∈ .range n, (x + k * y)) ⊓ nilPart R V (x + n * y) ≤ nilPart R V x ⊓ nilPart R V y := by
  rintro u ⟨a, b⟩
  replace a := Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilPart.1 a)
  have e := Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilPart.1 b)
  obtain ⟨c, c0, k, z⟩ : ∃ c : ℤ, c ≠ 0 ∧ c * y ^ n ∈ (Ideal.torsionOf Z V u).radical := by
    refine ⟨∏ k ∈ .range n, ((k : ℤ) - n), Finset.prod_ne_zero_iff.2 (by simp; omega), Ideal.Quotient.eq_zero_iff_mem.1 (.trans ?_ a)⟩
    rw [Int.cast_prod, Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib, map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp at e ⊢; linear_combination -e
  have m : u ∈ nilPart R V y := ⟨n * k, by
    rw [Ideal.mem_torsionOf_iff, mul_pow, mul_smul, ← Int.cast_pow, Int.cast_smul_eq_zsmul, ← Int.cast_smul_eq_zsmul R, ← map_intCast (algebraMap ℚ R)] at z
    rw [pow_mul]; exact (IsUnit.map _ (by simp [c0])).smul_eq_zero.1 z⟩
  exact ⟨mem_nilPart.2 ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ (mem_nilPart.1 m))).1 (mem_nilPart.1 b)), m⟩

variable [BigLength R]

theorem exists_pencil {W : Submodule R V} (fin : moduleLength R W ≠ ∞) (x y : Z) (pos : ε ≠ 0) :
    ∃ n : ℕ, moduleLength R ↥(W ⊓ nilPart R V (x + n * y)) ≤ moduleLength R ↥(W ⊓ nilPart R V x ⊓ nilPart R V y) + ε := by
  by_contra! h
  have key (n : ℕ) : n * ε ≤ moduleLength R ↥(W ⊓ nilPart R V (∏ k ∈ .range n, (x + k * y))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (moduleLength_mono (A := W ⊓ nilPart R V x ⊓ nilPart R V y) (inf_le_left.trans inf_le_left)))
        (le_of_eq_of_le (by push_cast; ring) ((add_le_add ih (h n).le).trans ?_))
      rw [← mlen_sup_add_mlen_inf, Finset.prod_range_succ]
      exact add_le_add (moduleLength_mono (sup_le (inf_le_inf_left _ (nilPart_mono (dvd_mul_right ..))) (inf_le_inf_left _ (nilPart_mono (dvd_mul_left ..)))))
        (moduleLength_mono fun u m => have k := nilPart_inf_le n ⟨m.1.2, m.2.2⟩; ⟨⟨m.1.1, k.1⟩, k.2⟩)
  obtain ⟨n, l⟩ := ENNReal.exists_nat_mul_gt pos fin
  exact l.not_ge ((key n).trans (moduleLength_mono inf_le_left))

theorem exists_general (A : AddSubmonoid Z) (s : Finset Z) (sub : ∀ x ∈ s, x ∈ A) {W : Submodule R V} (fin : moduleLength R W ≠ ∞)
    (h : ∀ u ∈ W, (∀ x ∈ s, u ∈ nilPart R V x) → u = 0) (pos : ε ≠ 0) : ∃ z ∈ A, moduleLength R ↥(W ⊓ nilPart R V z) ≤ ε := by
  classical
  induction s using Finset.induction generalizing W ε with
  | empty => exact ⟨0, zero_mem _, (moduleLength_mono (B := ⊥) (inf_le_left.trans fun u m => h u m (by simp))).trans (by simp)⟩
  | insert x s _ ih =>
    simp only [Finset.forall_mem_insert] at sub h
    have half := (ENNReal.half_pos pos).ne'
    obtain ⟨y, m, l⟩ := ih sub.2 (W := W ⊓ nilPart R V x) (ne_top_of_le_ne_top fin (moduleLength_mono inf_le_left)) (fun u m k => h u m.1 ⟨m.2, k⟩) half
    obtain ⟨n, k⟩ := exists_pencil fin x y half
    exact ⟨x + n * y, add_mem sub.1 (nsmul_eq_mul n y ▸ nsmul_mem m n), by grw [k, l, ENNReal.add_halves]⟩

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) {R : Type} [Ring R] {M : GradedModule₂ 𝒜 R} {a b g : G}

def IsFree (g : G) : Prop := 𝔸.NoZero {z | z ∈ 𝒜 g ∧ ∀ y, Commute z y}

def NoTorsion (M : GradedModule₂ 𝒜 R) : Prop := ∀ a (u : M.obj a), (∀ i, ∃ n : ℕ, ∀ b, M.act a b (𝔸.x i ^ n) u = 0) → u = 0

variable {𝔸} [Algebra ℚ R] [BigLength R]

theorem NoTorsion.exists_injective (h : NoTorsion 𝔸 M) (free : IsFree 𝔸 g) (fin : elen (M.obj a) ≠ ∞) (e : g + a = b) {ε : ℝ≥0∞} (pos : ε ≠ 0) :
    ∃ z ∈ 𝒜 g, (∀ y, Commute z y) ∧ moduleLength R (M.act a b z).hom.ker ≤ ε := by
  classical
  choose T sub span using fun i => Submodule.mem_span_finite_of_mem_span (free i).choose_spec
  have : SMulCommClass (Subring.center B) R (Tot M) := ⟨fun z => smul_comm z.1⟩
  obtain ⟨z, m, l⟩ := exists_general (R := R) (Z := Subring.center B) (V := Tot M) (.comap (Subring.center B).subtype (.ofClass (𝒜 g)))
    ((Finset.univ.biUnion T).subtype _) (fun x m => have ⟨i, _, m⟩ := Finset.mem_biUnion.1 (Finset.mem_subtype.1 m); (sub i m).1)
    (W := (Tot.of M a).range) (ne_top_of_le_ne_top fin (moduleLength_range_le _)) (by
      rintro _ ⟨u, rfl⟩ k
      refine Tot.of_eq_zero M |>.2 (h a u fun i => ?_)
      let c (x : T i) : Subring.center B := ⟨x, Subring.mem_center_iff.2 fun y => ((sub i x.2).2 y).symm⟩
      let N := ⨅ x, nilPart R (Tot M) (c x)
      have stable (y : B) {v} (m : v ∈ N) : y • v ∈ N := (Submodule.mem_iInf _).2 fun x => ((Submodule.mem_iInf _).1 m x).imp fun n z => by
        rw [smul_comm, z, smul_zero]
      let P : GradedModule₂ 𝒜 R := .mk' (fun a => .of R (N.comap (Tot.of M a))) (fun a b y m => ModuleCat.ofHom ((M.act a b y).hom.restrict fun v k =>
        Submodule.mem_comap.2 (Tot.of_act M m v ▸ stable y k))) (by intros; ext; simp) (by intros; ext; simp) fun _ _ _ _ _ m _ _ => by
          ext; simp [← M.act_comp m]
      obtain ⟨n, z⟩ := nilp_of_mem (M := P) (fun x m => (sub i m).2) (fun x m a v => ((Submodule.mem_iInf _).1 v.2 ⟨x, m⟩).imp fun n z b => by
        have d := SetLike.pow_mem_graded n (sub i m).1
        by_cases e : n • g + a = b
        · rw [GrMod.mk'_act (eq_sub_of_add_eq e ▸ d)]; exact Subtype.ext (smul_of_eq_zero.1 z b)
        · rw [P.act_of_ne d e]; rfl) (span i) a
        ⟨u, (Submodule.mem_iInf _).2 fun x => k _ (Finset.mem_subtype.2 (Finset.mem_biUnion.2 ⟨i, by simp, x.2⟩))⟩
      refine ⟨n, fun b => ?_⟩
      have d := SetLike.pow_mem_graded n (𝔸.mem i)
      by_cases e : n • 𝔸.h + a = b
      · replace z := z b
        rw [GrMod.mk'_act (eq_sub_of_add_eq e ▸ d)] at z; exact congr(($z).1)
      · rw [M.act_of_ne d e]; rfl) pos
  refine ⟨z, m, fun y => (Subring.mem_center_iff.1 z.2 y).symm, le_trans ?_ l⟩
  rw [moduleLength_congr (Submodule.equivMapOfInjective _ (Tot.of_injective M a) _)]
  exact moduleLength_mono (Submodule.map_le_iff_le_comap.2 fun u k => ⟨⟨u, rfl⟩, 1, by
    rw [pow_one]; exact (Tot.smul_of M m e u).trans ((Tot.of_eq_zero M).2 k)⟩)

end FormsAsCovers.Blur.Letters
