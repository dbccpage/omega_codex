import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CommutingPlaces
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.RealPlaces

noncomputable section

namespace SteinbergRankThree

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology
open scoped MatrixGroups

variable [Datum]

theorem eventually_split : ∀ᶠ v : Place E in cofinite, ∃ s : Split (v.adicCompletion E), (∀ r, s.val r = ev v (Away.adele r)) ∧ s.Integral :=
  Places.eventually_split

theorem eventually_split_padic : ∀ᶠ v : Place E in cofinite, ∀ (p : ℕ) [Fact p.Prime], pnorm v = p → ∃ s : Split ℚ_[p], s.IsAt v ∧ s.Integral :=
  Places.eventually_split_padic

theorem exists_realSplit (w : InfinitePlace E) : ∃ s : Split ℝ, ∀ r, s.val r = (Away.inf r).1 ⟨w, IsTotallyReal.isReal w⟩ := Places.exists_realSplit _

def realSplit (w : InfinitePlace E) : Split ℝ := (exists_realSplit w).choose

theorem val_realSplit (w r) : (realSplit w).val r = (Away.inf r).1 ⟨w, IsTotallyReal.isReal w⟩ := (exists_realSplit w).choose_spec r

theorem realSplit_apart {w w'} (h : w ≠ w') : (realSplit w).Apart (realSplit w') := by
  classical
  have := (realSplit w').val_eq_zero (r := Away.proj lam (withArch (fun u => if w = u.1 then 1 else 0, 0) 0)) |>.1 (by simp [val_realSplit, h])
  simpa [val_realSplit, Split.Apart] using congrArg (realSplit w).val this

theorem fin_realSplit_idem {v} (h w) : Away.fin v h (realSplit w).idem = 0 := by
  simpa using congrArg (Away.fin v h) ((realSplit w).val_eq_zero (r := 1 - Addr.realUnit) |>.1 (by simp [val_realSplit]))

theorem Split.IsAt.apart_real {K : Type} [NormedField K] {s : Split K} {v} (a : s.IsAt v) (w) : s.Apart (realSplit w) := a.val_eq_zero.2 (fin_realSplit_idem ..)
theorem realSplit_ne {w w'} (h : w ≠ w') (m) : (realSplit w).mat ((realSplit w').single m) = 0 := (realSplit_apart h).mat_single m

theorem Scal.ext_real {a b : Scal} (r : ∀ w, (realSplit w).val a = (realSplit w).val b) (f : ∀ v h, Away.fin v h a = Away.fin v h b) : a = b :=
  Scal.ext (Places.inf_ext (by simpa only [val_realSplit] using r)) f

theorem sum_realSplit_idem : ∑ w, (realSplit w).idem = Addr.realUnit := Scal.ext_real (fun w => by
  rw [map_sum, Fintype.sum_eq_single w fun _ n => realSplit_apart n.symm, Split.val_idem]; simp [val_realSplit]) (by simp [fin_realSplit_idem])

def realMat : Addr →+* (InfinitePlace E → M3 ℝ) := RingHom.pi fun w => (realSplit w).mat

private theorem mat_sum (m : InfinitePlace E → M3 ℝ) (w) : (realSplit w).mat (∑ u, (realSplit u).single (m u)) = m w := by
  rw [map_sum, Fintype.sum_eq_single w fun _ n => realSplit_ne n.symm _, Split.mat_single]

def realAddr : (InfinitePlace E → M3 ℝ) →ₙ+* Addr where
  toFun m := ∑ w, (realSplit w).single (m w)
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]
  map_mul' a b := by simp only [Finset.sum_mul, Split.single_mul, mat_sum, Pi.mul_apply]

@[simp] theorem realMat_realAddr (m) : realMat (realAddr m) = m := funext (mat_sum m)

theorem realAddr_realMat (x) : realAddr (realMat x) = Addr.realUnit • x := by
  rw [← sum_realSplit_idem, Finset.sum_smul]; exact Finset.sum_congr rfl fun w _ => Split.single_mat ..

theorem realMat_eq_zero {x} : realMat x = 0 ↔ x ∈ Addr.finite := by
  rw [Addr.mem_finite, ← realAddr_realMat, map_eq_zero_iff _ (Function.LeftInverse.injective realMat_realAddr)]

@[simp] theorem Addr.fin_realAddr {v} (h m) : fin v h (realAddr m) = 0 := by rw [← realMat_realAddr m, realAddr_realMat]; simp

theorem Addr.ext_real {x y} (r : realMat x = realMat y) (f : ∀ v h, fin v h x = fin v h y) : x = y := ext_fin (by simp only [← realAddr_realMat, r]) f

@[fun_prop] theorem continuous_realMat : Continuous realMat := continuous_pi fun w => (realSplit w).continuous_mat

@[fun_prop] theorem continuous_realAddr : Continuous realAddr :=
  show Continuous fun m : InfinitePlace E → M3 ℝ => ∑ w, (realSplit w).single (m w) by fun_prop

abbrev ArchimedeanGroup₂ := InfinitePlace E → SL(3, ℝ)

def G.realPart : G →* ArchimedeanGroup₂ := MonoidHom.pi fun w => (realSplit w).slAt

theorem G.exists_real : ∃ f : ArchimedeanGroup₂ →* G, ∀ g, (f g).1.1 = 1 + realAddr fun w => (g w).1 - 1 := by
  have k (g : ArchimedeanGroup₂) : realMat (1 + realAddr fun w => (g w).1 - 1) = fun w => (g w).1 := funext fun w => by simp
  let f : ArchimedeanGroup₂ →* Addr := ⟨⟨fun g => 1 + realAddr fun w => (g w).1 - 1, Addr.ext_real (by rw [k, map_one]; rfl) (by simp)⟩,
    fun a b => Addr.ext_real (by simp only [map_mul, k]; rfl) (by simp)⟩
  refine ⟨f.toHomUnits.codRestrict _ fun g => mem_G.2 (Scal.ext_real (fun w => ?_) fun v h => ?_), fun _ => rfl⟩
  · rw [← Split.det_mat, map_one]; exact (congrArg _ (congrFun (k g) w)).trans (g w).2
  · simp [← Addr.reducedNorm_fin, f]

def G.real : ArchimedeanGroup₂ →* G := exists_real.choose

theorem G.val_real (g) : (real g).1.1 = 1 + realAddr fun w => (g w).1 - 1 := exists_real.choose_spec g
@[simp] theorem G.fin_real {v} (h g) : Addr.fin v h (real g).1.1 = 1 := by simp [val_real]

theorem G.ext_real {g g' : G} (r : realPart g = realPart g') (f : ∀ v h, Addr.fin v h g.1.1 = Addr.fin v h g'.1.1) : g = g' :=
  Subtype.ext (Units.ext (Addr.ext_real (funext fun w => congrArg Subtype.val (congrFun r w)) f))

@[simp] theorem G.realPart_real (g) : realPart (real g) = g := funext fun w => Subtype.ext <| show realMat (real g).1.1 w = _ by simp [val_real]

theorem G.real_mulSingle [DecidableEq (InfinitePlace E)] (w g) : real (Pi.mulSingle w g) = (realSplit w).sl g :=
  Subtype.ext <| Units.ext <| (val_real _).trans <| congrArg (1 + ·) <| (Fintype.sum_eq_single w fun u n => by simp [n]).trans (by simp)

theorem G.conj_real (h : G) (g) : h * real g * h⁻¹ = real (realPart h * g * (realPart h)⁻¹) := ext_real (by simp) fun v k => by
  rw [fin_real, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, fin_real, mul_one, ← map_mul]; simp

@[fun_prop] theorem G.continuous_real : Continuous real := by
  have : Continuous fun g => (real g).1.1 := by simp only [val_real]; fun_prop
  exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨this, by simpa [Function.comp_def] using this.comp continuous_inv⟩)

@[fun_prop] theorem G.continuous_realPart : Continuous realPart := continuous_pi fun w => (realSplit w).continuous_slAt

theorem G.realPart_eq_one {g : G} : realPart g = 1 ↔ g.1.1 - 1 ∈ Addr.finite := by
  rw [← realMat_eq_zero, map_sub, map_one, sub_eq_zero, funext_iff, funext_iff]; exact forall_congr' fun _ => Subtype.ext_iff

theorem G.realPart_of_level {N} {g : G} (h : g ∈ G.level N) : realPart g = 1 := realPart_eq_one.2 h.1.1

theorem G.eventually_level {N : ℕ} (h : N ≠ 0) : ∀ᶠ g in 𝓝 (1 : G), (real (realPart g))⁻¹ * g ∈ G.level N := by
  have o : ∀ᶠ x in 𝓝 (0 : Addr), ∀ i, Away.adele (Alg.coords x i) ∈ multiples E N := eventually_all.2 fun i =>
    (Continuous.tendsto' (f := fun x : Addr => Away.adele (Alg.coords x i)) (by fun_prop) 0 0 (by simp)).eventually_mem
      ((GaussianFoundations.Ideles.isOpen_multiples h).mem_nhds (zero_mem _))
  have a : ∀ᶠ g in 𝓝 (1 : G), g.1.1 - 1 ∈ Addr.multiples N :=
    (Continuous.tendsto' (f := fun g : G => g.1.1 - 1) (by fun_prop) 1 0 (sub_self _)).eventually o
  have b : ∀ᶠ g in 𝓝 (1 : G), realPart g = 1 → g ∈ G.level N := by
    filter_upwards [a, (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually a] with g p q e
    exact ⟨⟨realPart_eq_one.1 e, p⟩, (realPart_eq_one (g := g⁻¹)).1 (by simp [e]), q⟩
  exact ((Continuous.tendsto' (f := fun g => (real (realPart g))⁻¹ * g) (by fun_prop) 1 1 (by simp)).eventually b).mono fun g k => k (by simp)

end SteinbergRankThree
