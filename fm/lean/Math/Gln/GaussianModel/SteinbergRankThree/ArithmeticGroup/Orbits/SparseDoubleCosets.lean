import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.Mixing
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.SL3AlmostSimple
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra

namespace SteinbergRankThree

open Filter Topology Set Γ Module
open Matrix.SpecialLinearGroup (transvection transvection_coe transvection_add transvection_inv)
open scoped MatrixGroups

variable [Datum]

def NearlyCentral (h : Addrˣ) : Prop := ∃ C : Set Addrˣ, IsCompact C ∧ ∀ g : G, g.1⁻¹ * h * g ∈ C

def IsNearlyCentralTranslate (h : Addrˣ) : Prop := ∃ δ, NearlyCentral (unitAddr δ * h)

theorem NearlyCentral.mat {h : Addrˣ} (c : NearlyCentral h) {K : Type} [NontriviallyNormedField K] (s : Split K) :
    ∃ z, s.mat h = algebraMap K _ z := by
  obtain ⟨C, c, m⟩ := c
  have flat {i j : Fin 3} (n : i ≠ j) (k l d) (e : ∀ t : K, ((transvection n (-t)).1 * s.mat h * (transvection n t).1) k l = s.mat h k l + t * d) : d = 0 := by
    obtain ⟨r, le⟩ := c.exists_bound_of_continuousOn ((s.continuous_mat.comp Units.continuous_val).matrix_elem k l).continuousOn
    obtain ⟨x, lt⟩ := NormedField.exists_lt_norm K r
    by_contra z
    have := le _ (m (s.sl (transvection n ((x - s.mat h k l) / d))))
    rw [← Subgroup.coe_inv, ← map_inv, transvection_inv] at this
    exact lt.not_ge (by simpa [e, z] using this)
  have off {i j} (n : i ≠ j) : s.mat h j i = 0 := flat n j j _ fun t => by simp [transvection_coe, mul_add, add_mul, n, n.symm, mul_comm]
  have on {i j} (n : i ≠ j) : s.mat h i i - s.mat h j j = 0 := flat n i j _ fun t => by simp [transvection_coe, mul_add, add_mul, off n]; ring
  refine ⟨s.mat h 0 0, Matrix.ext fun i j => ?_⟩
  rw [Matrix.algebraMap_matrix_apply]
  split_ifs with e
  · subst e; obtain rfl | n := eq_or_ne i 0; exacts [rfl, sub_eq_zero.1 (on n)]
  · exact off (Ne.symm e)

namespace Orbits

theorem exists_inner (φ : D →ₗ[E] D) (one : φ 1 ≠ 0) (mul : ∀ x y, φ (x * y) = φ x * φ y) : ∃ δ : Dˣ, ∀ x, δ * x = φ x * δ := by
  let L : (Fin 9 → D) →ₗ[E] D →ₗ[E] D := ∑ i, ((LinearMap.mul E D).compr₂ (.mulRight E (basisD i))) ∘ₗ .proj i
  have e (a x) : L a x = ∑ i, a i * x * basisD i := by simp [L]
  have inj : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, finrank_linearMap, finrank_D])).2
    fun f => (exists_sum_mul_mul f).imp fun a h => LinearMap.ext fun x => by rw [e, h]
  obtain ⟨a, h⟩ := exists_sum_mul_mul φ
  obtain ⟨i, n⟩ : ∃ i, a i ≠ 0 := by contrapose! one; simp [h, one]
  refine ⟨.mk0 _ n, fun x => congrFun (@inj (a · * x) (φ x * a ·) (LinearMap.ext fun y => ?_)) i⟩
  simpa only [e, h (x * y), h y, Finset.mul_sum, mul_assoc] using mul x y

variable (K : OpenSubgroup SL(3, ℚ_[ℓ])) (s : Split ℝ)

theorem exists_not_commute {n : ℕ} (ne : n ≠ 0) : ∃ γ δ, toSL γ ∈ K ∧ toSL δ ∈ K ∧ ¬Commute (γ ^ n) (δ ^ n) := by
  have near {i j : Fin 3} (h : i ≠ j) : ∀ᶠ t in 𝓝[≠] (0 : ℚ_[ℓ]), transvection h t ∈ K := nhdsWithin_le_nhds <|
    (continuous_induced_rng.2 (.congr (f := fun t : ℚ_[ℓ] => 1 + t • Matrix.single i j (1 : ℚ_[ℓ])) (by fun_prop) fun t => by simp; rfl) :
      Continuous (transvection (F := ℚ_[ℓ]) h)).tendsto' 0 1 (by simp) K.mem_nhds_one
  have pow {i j : Fin 3} (h : i ≠ j) (t : ℚ_[ℓ]) (n : ℕ) : transvection h t ^ n = transvection h (n * t) := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih, add_mul, transvection_add]
  obtain ⟨t, ⟨p, q⟩, z : t ≠ 0⟩ := (((near zero_ne_one).and (near one_ne_zero)).and self_mem_nhdsWithin).exists
  obtain ⟨⟨γ, δ⟩, ⟨p, q⟩, h⟩ := (denseRange_toSL.prodMap denseRange_toSL).exists_mem_open
    ((K.isOpen.prod K.isOpen).inter (isOpen_ne_fun (f := fun p => p.1 ^ n * p.2 ^ n) (g := fun p => p.2 ^ n * p.1 ^ n) (by fun_prop) (by fun_prop)))
    ⟨(_, _), ⟨p, q⟩, fun e => by
      replace e : (transvection zero_ne_one t ^ n * transvection one_ne_zero t ^ n : SL(3, ℚ_[ℓ])) = transvection one_ne_zero t ^ n * transvection zero_ne_one t ^ n := e
      simp only [pow] at e
      simpa [transvection_coe, mul_add, add_mul, ne, z] using congr($(e).1 0 0)⟩
  exact ⟨γ, δ, p, q, fun c => h (by simpa using (c.map toSL).eq)⟩

theorem exists_commute {g : Addrˣ} {a b a' b' : D} (n : ¬Commute a b) (p : SemiconjBy (s.mat g) (s.mat (addr a)) (s.mat (addr a')))
    (q : SemiconjBy (s.mat g) (s.mat (addr b)) (s.mat (addr b'))) : ∃ δ, ∀ x, Commute (s.glAt (unitAddr δ * g)) (s.glAt (unitAddr x)) := by
  let ρ := s.mat.comp addr
  have scalar (r : E) : SemiconjBy (s.mat g) (ρ (algebraMap E D r)) (ρ (algebraMap E D r)) := by
    simp only [ρ, RingHom.comp_apply, Alg.of_algebraMap, s.mat_algebraMap]; exact (Algebra.commutes ..).symm
  let A : Subalgebra E D :=
    { carrier := {x | ∃ y, SemiconjBy (s.mat g) (ρ x) (ρ y)}
      mul_mem' := fun ⟨x, p⟩ ⟨y, q⟩ => ⟨x * y, by simpa only [map_mul] using p.mul_right q⟩
      add_mem' := fun ⟨x, p⟩ ⟨y, q⟩ => ⟨x + y, by simpa only [map_add] using p.add_right q⟩
      algebraMap_mem' := fun r => ⟨_, scalar r⟩ }
  have all (x) : ∃ y, SemiconjBy (s.mat g) (ρ x) (ρ y) := Algebra.eq_top_iff.1 (subalgebra_eq_top (A := A) ⟨a', p⟩ ⟨b', q⟩ n) x
  choose φ h using all
  have eq {x y} (k : SemiconjBy (s.mat g) (ρ x) (ρ y)) : φ x = y := ρ.injective ((s.glAt g).mul_left_inj.1 ((h x).eq.symm.trans k))
  obtain ⟨δ, e⟩ := exists_inner ⟨⟨φ, fun x y => eq (by simpa only [map_add] using (h x).add_right (h y))⟩,
      fun r x => eq (by simpa only [Algebra.smul_def, map_mul, RingHom.id_apply] using (scalar r).mul_right (h x))⟩
    ((eq (x := 1) (y := 1) (by simp)).trans_ne one_ne_zero) fun x y => eq (y := φ x * φ y) (by simpa only [map_mul] using (h x).mul_right (h y))
  exact ⟨δ⁻¹, fun x => .units_of_val <| by rw [map_mul]; exact ((SemiconjBy.units_inv_symm_left (e x)).map ρ).mul_left (h x)⟩

theorem isNearlyCentralTranslate_of_finite {g : G} {C : Set G} (mem : ∀ γ ∈ Λ K, ∀ δ ∈ Λ K, γ * (g * δ) ∈ C)
    (fin : ∀ B, IsCompact B → (s.slAt '' (B ∩ C)).Finite) : IsNearlyCentralTranslate g := by
  obtain ⟨B, c, red⟩ := exists_compact K
  replace fin := fin B c
  have move (δ) (m : toSL δ ∈ K) : ∃ γ, toG γ * (g * toG δ) ∈ B ∩ C := by
    obtain ⟨_, p, q⟩ := red (g * toG δ)
    obtain ⟨γ, -, rfl⟩ := id p
    exact ⟨γ, q, mem _ p _ ⟨δ, m, rfl⟩⟩
  choose! γ move using move
  have pow {δ} (m : toSL δ ∈ K) : ∃ ε, SemiconjBy (s.slAt g) (s.slAt (toG (δ ^ fin.toFinset.card.factorial))) (s.slAt (toG ε)) := by
    obtain ⟨i, p, j, q, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .Iic fin.toFinset.card) (t := fin.toFinset) (by simp)
      fun i _ => fin.mem_toFinset.2 (mem_image_of_mem s.slAt (move (δ ^ i) (map_pow toSL δ i ▸ pow_mem m i)))
    wlog lt : i < j generalizing i j
    · exact this j q i p ne.symm e.symm (by omega)
    obtain ⟨k, h⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt) ((Nat.sub_le ..).trans (Finset.mem_Iic.1 q))
    refine ⟨((γ (δ ^ j))⁻¹ * γ (δ ^ i)) ^ k, ?_⟩
    simp only [h, pow_mul, map_pow _ _ k]
    refine .pow_right ?_ k
    simp only [map_mul] at e
    simp only [SemiconjBy, pow_sub _ lt.le, map_mul, map_inv, eq_mul_inv_of_mul_eq e]
    group
  obtain ⟨a, b, p, q, n⟩ := exists_not_commute K fin.toFinset.card.factorial_ne_zero
  obtain ⟨δ, comm⟩ := exists_commute s (g := g) (fun c => n (Subtype.ext (Units.ext c))) (congrArg Subtype.val (pow p).choose_spec)
    (congrArg Subtype.val (pow q).choose_spec)
  have S := (fin.image Matrix.SpecialLinearGroup.toGL).preimage (f := fun x => s.glAt (unitAddr x) * s.glAt (unitAddr δ * g))
    fun x _ y _ e => Units.ext ((s.mat.comp addr).injective congr($(mul_right_cancel e).1))
  refine ⟨δ, _, ((S.image unitAddr).isCompact.prod (c.prod c)).image (f := fun p => p.2.2.1⁻¹ * p.1⁻¹ * p.2.1.1 * p.2.2.1) (by fun_prop), fun x => ?_⟩
  obtain ⟨_, ⟨ε, m, rfl⟩, k⟩ := red x
  have h := move ε⁻¹ (inv_mem (s := K.toSubgroup.comap toSL) m)
  refine ⟨(_, _, _), ⟨mem_image_of_mem _ (x := (γ ε⁻¹).1 * δ⁻¹ * ε.1⁻¹) ⟨_, mem_image_of_mem _ h, ?_⟩, h.1, k⟩, by simp [mul_assoc]⟩
  dsimp only
  rw [show ∀ g, Matrix.SpecialLinearGroup.toGL (s.slAt g) = s.glAt g from fun _ => Units.ext rfl, map_mul unitAddr, map_mul s.glAt _ (unitAddr _), mul_assoc (s.glAt _), ← comm]
  simp [mul_assoc]

end Orbits

end SteinbergRankThree
