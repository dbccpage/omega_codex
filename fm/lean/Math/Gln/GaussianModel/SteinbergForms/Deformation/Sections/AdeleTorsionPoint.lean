import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.BasicLattice

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian NumberField Filter Topology

variable [Datum] (Λ : Submodule ℤ D) [Λ.IsLattice ℚ] {Λ' : Submodule ℤ D} [Λ'.IsLattice ℚ] {x y : Alg D Scal}

theorem tendsto_near_add (x y : Alg D Scal) : Tendsto (fun d : D × D => d.1 + d.2) (near x ×ˢ near y) (near (x + y)) := tendsto_comap_iff.2 <| by
  simp only [Function.comp_def, map_add, smul_add]
  have h (x : Alg D Scal) : Tendsto (fun d => (1 - Adelic.realUnit lams) • Alg.of Scal d) (near x) (𝓝 ((1 - Adelic.realUnit lams) • x)) := tendsto_comap
  exact ((h x).comp tendsto_fst).add ((h y).comp tendsto_snd)

theorem tendsto_near_mul (a : D) (x : Alg D Scal) : Tendsto (a * ·) (near x) (near (Alg.of Scal a * x)) := tendsto_comap_iff.2 <| by
  simp only [Function.comp_def, map_mul, ← mul_smul_comm]
  exact tendsto_comap.const_mul _

@[irreducible] def toPoint : Alg D Scal →+ tame Λ ℓ := .mk' (fun x => (omits_lams_prime.exists_near (Λ := Λ) x).choose) fun x y => by
  have h (x) := (omits_lams_prime.exists_near (Λ := Λ) x).choose_spec
  obtain ⟨d, ⟨a, b⟩, c⟩ := (((h x).prod_mk (h y)).and ((tendsto_near_add x y).eventually (h _))).exists
  exact c.symm.trans ((map_add ..).trans congr($a + $b))

theorem eventually_toPoint (x) : ∀ᶠ d in near x, toTame Λ ℓ d = toPoint Λ x := by
  unfold toPoint; exact (omits_lams_prime.exists_near (Λ := Λ) x).choose_spec

theorem eventually_mul (a x) : ∀ᶠ d in near x, toTame Λ ℓ (a * d) = toPoint Λ (Alg.of Scal a * x) :=
  (tendsto_near_mul a x).eventually (eventually_toPoint Λ _)

@[simp] theorem toPoint_of (a) : toPoint Λ (Alg.of Scal a) = toTame Λ ℓ a := ((eventually_comap.1 (eventually_toPoint Λ _)).self_of_nhds a rfl).symm

theorem toPoint_nhds (x) : ∀ᶠ y in 𝓝 x, toPoint Λ y = toPoint Λ x :=
  (((continuous_const_smul _).tendsto x).eventually (eventually_comap.1 (eventually_toPoint Λ x)).eventually_nhds).mono fun y h =>
    let ⟨_, a, b⟩ := ((eventually_toPoint Λ y).and (eventually_comap.2 h)).exists; a.symm.trans b

variable {Λ}

theorem eventually_mul_iff {a b} : (∀ᶠ d in near x, toTame Λ ℓ (a * d) = b) ↔ toPoint Λ (Alg.of Scal a * x) = b :=
  ⟨fun h => let ⟨_, a, b⟩ := ((eventually_mul Λ a x).and h).exists; a.symm.trans b, fun h => h ▸ eventually_mul Λ a x⟩

omit [Λ.IsLattice ℚ] in
theorem carries_iff : Carries Λ Λ' ℓ x ↔ ∀ a ∈ Λ, toPoint Λ' (Alg.of Scal a * x) = 0 := forall₂_congr fun _ _ => eventually_mul_iff

theorem apply_toPoint {f : tame Λ ℓ →+ tame Λ' ℓ} (h : Multiplies x f) (y) : f (toPoint Λ y) = toPoint Λ' (y * x) :=
  h.apply omits_lams_prime (eventually_toPoint ..) (eventually_toPoint ..)

theorem multiplies_nsmul {f : tame Λ ℓ →+ tame Λ' ℓ} (h : Multiplies x f) : ∀ k : ℕ, Multiplies (k • x) (k • f)
  | 0 => by simpa using (Multiplies.of_iff (f := (0 : tame Λ ℓ →+ tame Λ' ℓ)) omits_lams_prime (d := 0)).2 (by simp)
  | k + 1 => by simpa only [succ_nsmul] using (multiplies_nsmul h k).add omits_lams_prime h

theorem exists_multiplies (h : Carries Λ Λ' ℓ x) : ∃ f : tame Λ ℓ →+ tame Λ' ℓ, Multiplies x f :=
  (Tame.exists_lift ((toPoint Λ').comp ((AddMonoidHom.mulRight x).comp (Alg.of Scal).toAddMonoidHom)) (carries_iff.1 h)).imp fun _ e a =>
    (eventually_mul Λ' a x).mono fun _ h => (e a).trans h.symm

variable (Λ) in
theorem exists_kill {T : Type*} [AddCommGroup T] (f : D →+ T) (h : ∀ a ∈ Λ, ∃ k : ℕ, k.Coprime ℓ ∧ k • f a = 0) :
    ∃ k : ℕ, k.Coprime ℓ ∧ ∀ a ∈ Λ, k • f a = 0 := by
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := Λ)
  choose k c z using fun a : s => h a (e ▸ Submodule.subset_span a.2)
  refine ⟨∏ a, k a, .prod_left fun a _ => c a, ?_⟩
  rw [← e]
  refine Submodule.span_le (p := ((∏ a, k a) • f).ker.toIntSubmodule) |>.2 fun a m => show (∏ a, k a) • f a = 0 from ?_
  obtain ⟨d, e⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ ⟨a, m⟩)
  rw [e, mul_nsmul, z ⟨a, m⟩, smul_zero]

end SteinbergForms.Deform.Sections
