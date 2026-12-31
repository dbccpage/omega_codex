import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Splitting

noncomputable section

namespace SteinbergRankThree

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology

variable [Datum]

namespace Alg

section
variable {R S : Type} [CommRing R] [Algebra E R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [Algebra E S] [TopologicalSpace S] [IsTopologicalRing S]

theorem ext_coord {x y : Alg R} (h : ∀ i, coords x i = coords y i) : x = y := coords.injective (funext h)
theorem coord_map (φ : R →ₐ[E] S) (x i) : coords (map φ x) i = φ (coords x i) := repr_map ..
theorem coord_of (d i) : coords (of R d) i = algebraMap E R (basisD.repr d i) := repr_of ..

theorem sum_coord (x : Alg R) : ∑ i, coords x i • of R (basisD i) = x := by
  simpa only [basis_apply, coords_apply] using (basis R).sum_repr x

end

variable {K : Type} [NormedField K] [Algebra E K]

theorem norm_coords_le {x : Alg K} {r : ℝ} : ‖coords x‖ ≤ r ↔ ∀ i, ‖coords x i‖ ≤ r := pi_norm_le_iff_of_nonempty _

theorem norm_coords_mul {v : Place E} (x y : Alg (v.adicCompletion E)) : ‖coords (x * y)‖ ≤ ‖coords x‖ * ‖coords y‖ := by
  conv_lhs => rw [← sum_coord x, ← sum_coord y, Finset.sum_mul_sum]
  simp only [map_sum]
  iterate 2 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ => ?_
  rw [smul_mul_smul_comm, map_smul, norm_smul, norm_mul, ← map_mul]
  refine (mul_le_of_le_one_right (by positivity) (norm_coords_le.2 fun k => ?_)).trans (by gcongr <;> apply norm_le_pi_norm)
  rw [coord_of]; exact isIntegral_iff.1 (isIntegral_basisD ..) v

end Alg

structure Scal.Factor (K : Type) [CommRing K] [Algebra E K] [TopologicalSpace K] where
  val : Scal →ₐ[E] K
  single : K → Scal
  val_single (a) : val (single a) = a
  single_val (r) : single (val r) = single 1 * r
  continuous_val : Continuous val
  continuous_single : Continuous single

namespace Scal.Factor

variable {K : Type} [CommRing K] [Algebra E K] [TopologicalSpace K] [IsTopologicalRing K] (f : Factor K)

private theorem aux : ∃ g : Alg K →ₙ+* Addr, ∀ x, g x = Alg.coords.symm (f.single ∘ Alg.coords x) := by
  let g (x : Alg K) : Addr := Alg.coords.symm (f.single ∘ Alg.coords x)
  have a : (Alg.map f.val).toFun.Surjective := fun x => ⟨g x, Alg.ext_coord fun i => by simp [g, Alg.coord_map, val_single]⟩
  have b (x) : g (Alg.map f.val x) = f.single 1 • x := Alg.ext_coord fun i => by simp [g, Alg.coord_map, single_val]
  refine ⟨⟨⟨g, a.forall₂.2 fun x y => ?_⟩, by simpa using b 0, a.forall₂.2 fun x y => by simpa [b] using b (x + y)⟩, fun _ => rfl⟩
  simpa [b, smul_smul, ← single_val, val_single] using b (x * y)

def extend : Alg K →ₙ+* Addr := f.aux.choose

@[simp] theorem coords_extend (x i) : Alg.coords (f.extend x) i = f.single (Alg.coords x i) := by rw [extend, f.aux.choose_spec]; simp
@[simp] theorem map_extend (x) : Alg.map f.val (f.extend x) = x := Alg.ext_coord fun i => by simp [Alg.coord_map, val_single]
theorem extend_map (x) : f.extend (Alg.map f.val x) = f.single 1 • x := Alg.ext_coord fun i => by simp [Alg.coord_map, single_val]

theorem continuous_extend : Continuous f.extend := by
  have := f.continuous_single
  rw [extend, funext f.aux.choose_spec]; simp only [Function.comp_def]; fun_prop

def split (ρ : Alg K ≃ₐ[K] M3 K) : Split K where
  val := f.val
  mat := (ρ : Alg K →+* M3 K).comp (Alg.map f.val)
  single := f.extend.comp ρ.symm.toRingEquiv.toNonUnitalRingHom
  idem := f.single 1
  mat_algebraMap := by simp
  mat_single := by simp
  single_mat := by simp [extend_map]
  continuous_mat := (IsModuleTopology.continuous_of_linearMap ρ.toLinearMap).comp (Alg.continuous_map f.continuous_val)
  continuous_single :=
    have : IsModuleTopology K (M3 K) := inferInstanceAs (IsModuleTopology K (Fin 3 → Fin 3 → K))
    f.continuous_extend.comp (IsModuleTopology.continuous_of_linearMap ρ.symm.toLinearMap)

end Scal.Factor

variable {v w : Place E} (h : v ≠ lam)

def Scal.single (v : Place E) (a : v.adicCompletion E) : Scal := Away.proj lam (adeleAt v a)

theorem Scal.ext {x y : Scal} (a : Away.inf x = Away.inf y) (f : ∀ v h, Away.fin v h x = Away.fin v h y) : x = y := Away.ext a f
@[simp] theorem Scal.inf_single (a) : Away.inf (single v a) = 0 := by simp [single]
@[simp] theorem Scal.fin_single (a) : Away.fin v h (single v a) = a := by simp [single]
theorem Scal.fin_single_ne (n : v ≠ w) (a) : Away.fin v h (single w a) = 0 := by simp [single, ev_adeleAt_ne n]
@[simp] theorem Scal.inf_realUnit : Away.inf Addr.realUnit = 1 := by simp [Addr.realUnit]
@[simp] theorem Scal.fin_realUnit : Away.fin v h Addr.realUnit = 0 := by simp [Addr.realUnit]

open Classical in
@[fun_prop] theorem Scal.continuous_single : Continuous (single v) := by
  refine Away.continuous_proj.comp (continuous_const.prodMk ?_)
  have l : cofinite ≤ 𝓟 ({v}ᶜ : Set (Place E)) := by simp
  let f (a : v.adicCompletion E) : RestrictedProduct (fun w : Place E => w.adicCompletion E) (fun w => w.adicCompletionIntegers E) (𝓟 {v}ᶜ) :=
    ⟨Pi.single v a, fun w (n : w ≠ v) => by simp [n]⟩
  exact (RestrictedProduct.continuous_inclusion l).comp (f := f) (RestrictedProduct.continuous_rng_of_principal.2 (_root_.continuous_single v))

def Scal.factor (v : Place E) (h : v ≠ lam) : Factor (v.adicCompletion E) where
  val := ⟨Away.fin v h, by simp⟩
  single := single v
  val_single := fin_single h
  single_val r := ext (by simp) fun w k => by
    obtain rfl | n := eq_or_ne w v
    · simp
    · simp [fin_single_ne k n]
  continuous_val := Away.continuous_fin h
  continuous_single := continuous_single

namespace Addr

variable {x y : Addr} {N : ℕ}

def fin (v : Place E) (h : v ≠ lam) : Addr →+* Alg (v.adicCompletion E) := Alg.map (Scal.factor v h).val

def single (v : Place E) (h : v ≠ lam) : Alg (v.adicCompletion E) →ₙ+* Addr := (Scal.factor v h).extend

@[simp] theorem coords_fin (x i) : Alg.coords (fin v h x) i = Away.fin v h (Alg.coords x i) := Alg.coord_map ..
@[simp] theorem coords_single (a i) : Alg.coords (single v h a) i = Scal.single v (Alg.coords a i) := Scal.Factor.coords_extend ..
@[simp] theorem fin_addr (d) : fin v h (addr d) = Alg.of _ d := Alg.map_of ..
@[simp] theorem fin_algebraMap (r) : fin v h (algebraMap Scal _ r) = algebraMap _ _ (Away.fin v h r) := Alg.map_algebraMap ..
@[simp] theorem fin_smul (r : Scal) (x) : fin v h (r • x) = Away.fin v h r • fin v h x := Alg.map_smul ..
@[simp] theorem reducedTrace_fin (x) : trd (fin v h x) = Away.fin v h (trd x) := reducedTrace_map ..
@[simp] theorem reducedMiddleCoeff_fin (x) : reducedMiddleCoeff (fin v h x) = Away.fin v h (reducedMiddleCoeff x) := reducedMiddleCoeff_map ..
@[simp] theorem reducedNorm_fin (x) : reducedNorm₂ (fin v h x) = Away.fin v h (reducedNorm₂ x) := reducedNorm_map₂ ..
@[simp] theorem fin_single (a) : fin v h (single v h a) = a := Scal.Factor.map_extend ..
theorem single_fin (x) : single v h (fin v h x) = Scal.single v 1 • x := Scal.Factor.extend_map ..
@[fun_prop] theorem continuous_fin : Continuous (fin v h) := Alg.continuous_map (Away.continuous_fin h)
@[fun_prop] theorem continuous_single : Continuous (single v h) := Scal.Factor.continuous_extend _
theorem fin_single_ne (k : w ≠ lam) (n : v ≠ w) (a) : fin v h (single w k a) = 0 := Alg.ext_coord fun i => by simp [Scal.fin_single_ne h n]

theorem single_mul (a x) : single v h a * x = single v h (a * fin v h x) := by
  rw [← fin_single h a, ← map_mul, single_fin, single_fin, smul_mul_assoc]

theorem mul_single (x a) : x * single v h a = single v h (fin v h x * a) := by
  rw [← fin_single h a, ← map_mul, single_fin, single_fin, mul_smul_comm]

theorem realUnit_smul_eq_iff : realUnit • x = realUnit • y ↔ ∀ i, Away.inf (Alg.coords x i) = Away.inf (Alg.coords y i) :=
  ⟨fun e i => by simpa using congrArg (fun x => Away.inf (Alg.coords x i)) e, fun e => Alg.ext_coord fun i => Scal.ext (by simp [e]) (by simp)⟩

@[simp] theorem realUnit_smul_single (a) : realUnit • single v h a = 0 := (realUnit_smul_eq_iff.2 (by simp)).trans (smul_zero _)
theorem single_mem_finite (a) : single v h a ∈ finite := realUnit_smul_single h a

theorem ext_fin (a : realUnit • x = realUnit • y) (f : ∀ v h, fin v h x = fin v h y) : x = y :=
  Alg.ext_coord fun i => Scal.ext (realUnit_smul_eq_iff.1 a i) fun v h => by simp only [← coords_fin, f]

theorem mem_multiples_iff_fin : x ∈ multiples N ↔ ∀ v h, ‖Alg.coords (fin v h x)‖ ≤ ‖(N : v.adicCompletion E)‖ := by
  simp only [Alg.norm_coords_le, coords_fin]
  refine ⟨fun m v _ i => m i v, fun m i v => ?_⟩
  obtain rfl | h := eq_or_ne v lam
  · simp
  · exact m v h i

theorem single_mem_lattice {a} : single v h a ∈ lattice N ↔ ‖Alg.coords a‖ ≤ ‖(N : v.adicCompletion E)‖ := by
  refine ⟨fun m => by simpa using mem_multiples_iff_fin.1 m.2 v h, fun m => ⟨single_mem_finite h a, mem_multiples_iff_fin.2 fun w k => ?_⟩⟩
  obtain rfl | n := eq_or_ne w v
  · simpa
  · simp [fin_single_ne k h n]

theorem eventually_integral (x : Addr) : ∀ᶠ v in cofinite, ∀ h, ‖Alg.coords (fin v h x)‖ ≤ 1 :=
  (eventually_all.2 fun i => eventually_norm_le (Away.adele (Alg.coords x i))).mono fun _ k h => Alg.norm_coords_le.2 fun i => coords_fin h x i ▸ k i

theorem exists_fin_eq (y : Addr) (a : ∀ v : Place E, v ≠ lam → Alg (v.adicCompletion E)) (b : ∀ᶠ v in cofinite, ∀ h, ‖Alg.coords (a v h)‖ ≤ 1) :
    ∃ x, realUnit • x = realUnit • y ∧ ∀ v h, fin v h x = a v h := by
  classical
  have q (i) : ∃ z : Adele E, ∀ v h, ev v z = Alg.coords (a v h) i := by
    refine ⟨(0, ⟨fun v => if h : v ≠ lam then Alg.coords (a v h) i else 0, b.mono fun v k => mem_integers.2 ?_⟩), fun v h => dite_eq_left h⟩
    dsimp only; split
    · exact Alg.norm_coords_le.1 (k _) i
    · simp
  choose z e using q
  exact ⟨Alg.coords.symm fun i => Away.proj lam (withArch (Away.inf (Alg.coords y i)) (z i)), realUnit_smul_eq_iff.2 (by simp),
    fun v h => Alg.ext_coord fun i => by simp [e i v h]⟩

def unitAt (v : Place E) (h : v ≠ lam) : (Alg (v.adicCompletion E))ˣ →* Addrˣ :=
  Units.map ⟨⟨fun m => 1 + single v h (m - 1), by simp⟩, fun a b => by
    show 1 + _ = (1 + _) * (1 + _)
    rw [show a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) by noncomm_ring, map_add, map_add, map_mul]
    generalize single v h (a - 1) = x, single v h (b - 1) = y; noncomm_ring⟩

theorem val_unitAt (a) : (unitAt v h a).1 = 1 + single v h (a.1 - 1) := rfl
@[simp] theorem fin_unitAt (a) : fin v h (unitAt v h a) = a := by rw [val_unitAt, map_add, fin_single]; simp
theorem fin_unitAt_ne (k : w ≠ lam) (n : v ≠ w) (a) : fin v h (unitAt w k a) = 1 := by rw [val_unitAt, map_add, fin_single_ne h k n]; simp
@[simp] theorem realUnit_smul_unitAt (a) : realUnit • (unitAt v h a).1 = realUnit • 1 := by rw [val_unitAt, smul_add, realUnit_smul_single, add_zero]
@[fun_prop] theorem continuous_unitAt : Continuous (unitAt v h) := Units.continuous_map (show Continuous fun m => 1 + single v h (m - 1) by fun_prop)

end Addr

def Split.ofAlgEquiv (ρ : Alg (v.adicCompletion E) ≃ₐ[v.adicCompletion E] M3 (v.adicCompletion E)) : Split (v.adicCompletion E) :=
  (Scal.factor v h).split ρ

@[simp] theorem Split.ofAlgEquiv_val (ρ r) : (ofAlgEquiv h ρ).val r = Away.fin v h r := rfl
@[simp] theorem Split.ofAlgEquiv_mat (ρ x) : (ofAlgEquiv h ρ).mat x = ρ (Addr.fin v h x) := rfl
@[simp] theorem Split.ofAlgEquiv_single (ρ m) : (ofAlgEquiv h ρ).single m = Addr.single v h (ρ.symm m) := rfl
theorem Split.isAt_ofAlgEquiv (ρ) : (ofAlgEquiv h ρ).IsAt v := fun _ => rfl

end SteinbergRankThree
