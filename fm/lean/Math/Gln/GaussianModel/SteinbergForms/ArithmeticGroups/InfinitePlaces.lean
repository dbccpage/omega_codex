import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Commuting
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.FiniteCompletion
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

theorem Split.exists_of {K : Type} [NormedField K] (φ : Away S →+* K) (j : K → Away S) (a : ∀ a, φ (j a) = a) (b : ∀ r, j (φ r) = j 1 * r)
    (c : Continuous φ) (d : Continuous j) (ρ : B →+* Mat K) (h : ∀ a, ρ (algebraMap F B a) = algebraMap K _ (φ (algebraMap F _ a))) :
    ∃ s : Split B (Away S) K, s.val = φ ∧ ∀ d, s.mat (Alg.of _ d) = ρ d := by
  let := (φ.comp (algebraMap F _)).toAlgebra
  let f : Scal.Factor S K := ⟨⟨φ, fun _ => rfl⟩, j, a, b, c, d⟩
  let r : B →ₐ[F] Mat K := ⟨ρ, fun a => (h a).trans (IsScalarTower.algebraMap_apply F K _ a).symm⟩
  exact ⟨f.split (Alg.equivOf r), rfl, fun d => (congrArg (Alg.equivOf r) (Alg.map_of f.val d)).trans (Alg.equivOf_of r d)⟩

def cmTwist (w : InfinitePlace F) : ℂ →+* ℂ := if 0 < (w.embedding imag).im then .id ℂ else starRingEnd ℂ

@[simp] theorem cmTwist_cmTwist (w z) : cmTwist w (cmTwist w z) = z := by unfold cmTwist; split <;> simp
@[simp] theorem norm_cmTwist (w z) : ‖cmTwist w z‖ = ‖z‖ := by unfold cmTwist; split <;> simp
@[fun_prop] theorem continuous_cmTwist (w) : Continuous (cmTwist w) := (AddMonoidHomClass.isometry_of_norm _ (norm_cmTwist w)).continuous

def complexEmbeddingOver (w : InfinitePlace F) : M →+* ℂ := ComplexEmbedding.lift M ((cmTwist w).comp w.embedding)

theorem complexEmbeddingOver_algebraMap (w a) : complexEmbeddingOver w (algebraMap F M a) = cmTwist w (w.embedding a) := ComplexEmbedding.lift_algebraMap_apply ..

theorem im_complexEmbeddingOver_imag_pos (w) : 0 < (complexEmbeddingOver w (algebraMap F M imag)).im := by
  obtain ⟨d, z, e⟩ := imag_sq
  have e := congrArg (fun a => (w.embedding a).re) e
  have : (0 : ℝ) < d := by positivity
  rw [complexEmbeddingOver_algebraMap, cmTwist]; split
  · assumption
  · simp [sq] at e ⊢
    exact (not_lt.1 ‹_›).lt_of_ne fun h => by rw [h] at e; nlinarith

theorem exists_realSplit (w : InfinitePlace F) : ∃ s : Split B (Away S) ℂ,
    (∀ r, s.val r = cmTwist w ((Away.inf r).2 ⟨w, IsTotallyComplex.isComplex w⟩)) ∧ ∀ d, s.mat (Alg.of _ d) = (matM d).map (complexEmbeddingOver w) := by
  classical
  let u : {w : InfinitePlace F // w.IsComplex} := ⟨w, IsTotallyComplex.isComplex w⟩
  obtain ⟨s, a, b⟩ := Split.exists_of (B := B) (S := S) ((cmTwist w).comp ((Pi.evalRingHom _ u).comp ((RingHom.snd _ _).comp Away.inf)))
    (fun a => Away.proj S (withArch (0, Pi.single u (cmTwist w a)) 0)) (by simp)
    (fun r => Scal.ext (by simp [Prod.ext_iff, ← Pi.single_mul_left]) (by simp))
    ((continuous_cmTwist w).comp ((continuous_apply u).comp Away.continuous_inf.snd))
    (Away.continuous_proj.comp (continuous_withArch (continuous_const.prodMk ((continuous_single (A := fun _ => ℂ) u).comp (continuous_cmTwist w))) continuous_const))
    ((complexEmbeddingOver w).mapMatrix.comp (matM (B := B)).toRingHom) fun a => by
      ext i j; simp [Matrix.algebraMap_matrix_apply, apply_ite (complexEmbeddingOver w), complexEmbeddingOver_algebraMap, u]
  exact ⟨s, fun r => by rw [a]; rfl, b⟩

variable (B S) in
def realSplit (w : InfinitePlace F) : Split B (Away S) ℂ := (exists_realSplit w).choose

theorem val_realSplit (w r) : (realSplit B S w).val r = cmTwist w ((Away.inf r).2 ⟨w, IsTotallyComplex.isComplex w⟩) := (exists_realSplit w).choose_spec.1 r

theorem realSplit_of (w d) : (realSplit B S w).mat (Alg.of _ d) = (matM d).map (complexEmbeddingOver w) := (exists_realSplit w).choose_spec.2 d

theorem realSplit_apart {w w'} (h : w ≠ w') : (realSplit B S w).Apart (realSplit B S w') := by
  classical
  have := (realSplit B S w').val_eq_zero (r := Away.proj S (withArch (0, fun u => if w = u.1 then 1 else 0) 0)) |>.1 (by simp [val_realSplit, h])
  simpa [val_realSplit, Split.Apart] using congrArg (realSplit B S w).val this

theorem inf_ext {a b : mixedEmbedding.mixedSpace F} (h : ∀ w, a.2 ⟨w, IsTotallyComplex.isComplex w⟩ = b.2 ⟨w, IsTotallyComplex.isComplex w⟩) : a = b :=
  Prod.ext (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2).elim) (funext fun w => h w)

theorem fin_realSplit_idem {v} (h w) : Away.fin v h (realSplit B S w).idem = 0 := by
  simpa using congrArg (Away.fin v h) ((realSplit B S w).val_eq_zero (r := 1 - Adelic.realUnit S) |>.1 (by simp [val_realSplit]))

theorem Split.IsAt.apart_real {K : Type} [NormedField K] {s : Split B (Away S) K} {v} (a : s.IsAt v) (w) : s.Apart (realSplit B S w) := a.val_eq_zero.2 (fin_realSplit_idem ..)
theorem realSplit_ne {w w'} (h : w ≠ w') (m) : (realSplit B S w).mat ((realSplit B S w').single m) = 0 := (realSplit_apart h).mat_single m

theorem Scal.ext_real {a b : (Away S)} (r : ∀ w, (realSplit B S w).val a = (realSplit B S w).val b) (f : ∀ v h, Away.fin v h a = Away.fin v h b) : a = b :=
  Scal.ext (inf_ext fun w => (cmTwist w).injective (by simpa only [val_realSplit] using r w)) f

theorem sum_realSplit_idem : ∑ w, (realSplit B S w).idem = Adelic.realUnit S := Scal.ext_real (B := B) (fun w => by
  rw [map_sum, Fintype.sum_eq_single w fun _ n => realSplit_apart n.symm, Split.val_idem]; simp [val_realSplit]) (by simp [fin_realSplit_idem])

def realMat : (Alg B (Away S)) →+* (InfinitePlace F → Mat ℂ) := RingHom.pi fun w => (realSplit B S w).mat

private theorem mat_sum (m : InfinitePlace F → Mat ℂ) (w) : (realSplit B S w).mat (∑ u, (realSplit B S u).single (m u)) = m w := by
  rw [map_sum, Fintype.sum_eq_single w fun _ n => realSplit_ne n.symm _, Split.mat_single]

variable (B S) in
def Adelic.real : (InfinitePlace F → Mat ℂ) →ₙ+* (Alg B (Away S)) where
  toFun m := ∑ w, (realSplit B S w).single (m w)
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]
  map_mul' a b := by simp only [Finset.sum_mul, Split.single_mul, mat_sum, Pi.mul_apply]

@[simp] theorem realMat_realAddr (m) : realMat (Adelic.real B S m) = m := funext (mat_sum m)

theorem realAddr_realMat (x) : Adelic.real B S (realMat x) = Adelic.realUnit S • x := by
  rw [← sum_realSplit_idem (B := B), Finset.sum_smul]; exact Finset.sum_congr rfl fun w _ => Split.single_mat ..

theorem realMat_eq_zero {x} : realMat x = 0 ↔ x ∈ Adelic.finite B S := by
  rw [Addr.mem_finite, ← realAddr_realMat, map_eq_zero_iff _ (Function.LeftInverse.injective realMat_realAddr)]

@[simp] theorem Addr.fin_realAddr {v} (h m) : fin v h (Adelic.real B S m) = 0 := by rw [← realMat_realAddr (B := B) (S := S) m, realAddr_realMat]; simp

theorem Addr.ext_real {x y : Alg B (Away S)} (r : realMat x = realMat y) (f : ∀ v h, fin v h x = fin v h y) : x = y := ext_fin (by simp only [← realAddr_realMat, r]) f

@[fun_prop] theorem continuous_realMat : Continuous (realMat (B := B) (S := S)) := continuous_pi fun w => (realSplit B S w).continuous_mat

@[fun_prop] theorem continuous_realAddr : Continuous (Adelic.real B S) :=
  show Continuous fun m : InfinitePlace F → Mat ℂ => ∑ w, (realSplit B S w).single (m w) by fun_prop

abbrev ArchimedeanGroup := InfinitePlace F → SL(n, ℂ)

def G.realPart : NormOneGroup B (Away S) →* ArchimedeanGroup := MonoidHom.pi fun w => (realSplit B S w).slAt

theorem G.exists_real : ∃ f : ArchimedeanGroup →* NormOneGroup B (Away S), ∀ g, (f g).1.1 = 1 + Adelic.real B S fun w => (g w).1 - 1 := by
  have k (g : ArchimedeanGroup) : realMat (1 + Adelic.real B S fun w => (g w).1 - 1) = fun w => (g w).1 := funext fun w => by simp
  let f : ArchimedeanGroup →* (Alg B (Away S)) := ⟨⟨fun g => 1 + Adelic.real B S fun w => (g w).1 - 1, Addr.ext_real (by rw [k, map_one]; rfl) (by simp)⟩,
    fun a b => Addr.ext_real (by simp only [map_mul, k]; rfl) (by simp)⟩
  refine ⟨f.toHomUnits.codRestrict _ fun g => mem_G.2 (Scal.ext_real (B := B) (fun w => ?_) fun v h => ?_), fun _ => rfl⟩
  · rw [← Split.det_mat, map_one]; exact (congrArg _ (congrFun (k g) w)).trans (g w).2
  · simp [← Addr.reducedNorm_finiteComponent, f]

variable (B S) in
def NormOneGroup.real : ArchimedeanGroup →* NormOneGroup B (Away S) := G.exists_real.choose

theorem G.val_real (g) : (NormOneGroup.real B S g).1.1 = 1 + Adelic.real B S fun w => (g w).1 - 1 := exists_real.choose_spec g
@[simp] theorem G.fin_real {v} (h g) : Addr.fin v h (NormOneGroup.real B S g).1.1 = 1 := by simp [val_real]

theorem G.ext_real {g g' : NormOneGroup B (Away S)} (r : realPart g = realPart g') (f : ∀ v h, Addr.fin v h g.1.1 = Addr.fin v h g'.1.1) : g = g' :=
  Subtype.ext (Units.ext (Addr.ext_real (funext fun w => congrArg Subtype.val (congrFun r w)) f))

@[simp] theorem G.realPart_real (g) : realPart (NormOneGroup.real B S g) = g := funext fun w => Subtype.ext <| show realMat (NormOneGroup.real B S g).1.1 w = _ by simp [val_real]

theorem G.real_mulSingle [DecidableEq (InfinitePlace F)] (w g) : NormOneGroup.real B S (Pi.mulSingle w g) = (realSplit B S w).sl g :=
  Subtype.ext <| Units.ext <| (val_real _).trans <| congrArg (1 + ·) <| (Fintype.sum_eq_single w fun u n => by simp [n]).trans (by simp)

theorem G.conj_real (h : NormOneGroup B (Away S)) (g) : h * NormOneGroup.real B S g * h⁻¹ = NormOneGroup.real B S (realPart h * g * (realPart h)⁻¹) := ext_real (by simp) fun v k => by
  rw [fin_real, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, fin_real, mul_one, ← map_mul]; simp

@[fun_prop] theorem G.continuous_real : Continuous (NormOneGroup.real B S) := by
  have : Continuous fun g => (NormOneGroup.real B S g).1.1 := by simp only [val_real]; fun_prop
  exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨this, by simpa [Function.comp_def] using this.comp continuous_inv⟩)

@[fun_prop] theorem G.continuous_realPart : Continuous (realPart (B := B) (S := S)) := continuous_pi fun w => (realSplit B S w).continuous_slAt

theorem G.realPart_eq_one {g : NormOneGroup B (Away S)} : realPart g = 1 ↔ g.1.1 - 1 ∈ Adelic.finite B S := by
  rw [← realMat_eq_zero, map_sub, map_one, sub_eq_zero, funext_iff, funext_iff]; exact forall_congr' fun _ => Subtype.ext_iff

theorem G.realPart_of_level {N} {g : NormOneGroup B (Away S)} (h : g ∈ NormOneGroup.level B S N) : realPart g = 1 := realPart_eq_one.2 h.1.1

theorem G.eventually_level {N : ℕ} (h : N ≠ 0) : ∀ᶠ g in 𝓝 (1 : NormOneGroup B (Away S)), (NormOneGroup.real B S (realPart g))⁻¹ * g ∈ NormOneGroup.level B S N := by
  have o : ∀ᶠ x in 𝓝 (0 : (Alg B (Away S))), ∀ i, Away.adele (Alg.coords x i) ∈ GaussianFoundations.Ideles.multiples F N := eventually_all.2 fun i =>
    (Continuous.tendsto' (f := fun x : (Alg B (Away S)) => Away.adele (Alg.coords x i)) (by fun_prop) 0 0 (by simp)).eventually_mem
      ((GaussianFoundations.Ideles.isOpen_multiples h).mem_nhds (zero_mem _))
  have a : ∀ᶠ g in 𝓝 (1 : NormOneGroup B (Away S)), g.1.1 - 1 ∈ Adelic.multiples B S N :=
    (Continuous.tendsto' (f := fun g : NormOneGroup B (Away S) => g.1.1 - 1) (by fun_prop) 1 0 (sub_self _)).eventually o
  have b : ∀ᶠ g in 𝓝 (1 : NormOneGroup B (Away S)), realPart g = 1 → g ∈ NormOneGroup.level B S N := by
    filter_upwards [a, (continuous_inv.tendsto' (1 : NormOneGroup B (Away S)) 1 inv_one).eventually a] with g p q e
    exact ⟨⟨realPart_eq_one.1 e, p⟩, (realPart_eq_one (g := g⁻¹)).1 (by simp [e]), q⟩
  exact ((Continuous.tendsto' (f := fun g => (NormOneGroup.real B S (realPart g))⁻¹ * g) (by fun_prop) 1 1 (by simp)).eventually b).mono fun g k => k (by simp)

end SteinbergForms

namespace SteinbergForms

variable [Datum]

abbrev realAddr : (NumberField.InfinitePlace F → Mat ℂ) →ₙ+* Addr := Adelic.real D' lams
abbrev G.real : ArchimedeanGroup →* G := NormOneGroup.real D' lams

end SteinbergForms
