import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.HeckeOperators
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.PoincareVectors
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Main

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n m : ℕ} {E : Type} [Field E] [NumberField E] {u v : Place E} {f : GA n E → ℂ} {f' : GL (Fin n) (Loc u) → ℂ} {κ : GA n E → ℝ} {g : GA n E} {a : E}
  {h : Hecke n} {S : Finset (Place E)}

variable (u) in
def strip : GA n E →* GA n E := .mk' (fun g => g * (matrixAt u (comp u g))⁻¹) fun g x => by
  rw [mul_assoc g (_⁻¹), ← (commute_matrixAt (g := x * (matrixAt u (comp u x))⁻¹) (by simp) _).inv_right.eq]
  simp only [map_mul, mul_inv_rev, mul_assoc]

theorem strip_apply : strip u g = g * (matrixAt u (comp u g))⁻¹ := rfl

@[simp] theorem strip_matrixAt (x : GL (Fin n) (Loc u)) : strip u (matrixAt u x) = 1 := by simp [strip_apply]

@[fun_prop] theorem continuous_strip : Continuous (strip (n := n) u) := continuous_id.mul (continuous_matrixAt.comp continuous_comp).inv

theorem graft_apply : graft f' f g = f' (comp u g) * f (strip u g) := rfl

attribute [irreducible] strip

protected theorem Nice.graft (k : Nice f) (s : IsStep f') : Nice (graft f' f) := by
  rw [show graft f' f = _ from funext fun _ => graft_apply]
  exact ⟨(s.1.continuous.comp continuous_comp).mul (k.1.comp continuous_strip), .intro (IsCompact.mul k.2 (IsCompact.image s.2 continuous_matrixAt)) fun g o =>
    by_contra fun z => o ⟨_, subset_tsupport f (right_ne_zero_of_mul z), _, ⟨_, subset_tsupport f' (left_ne_zero_of_mul z), rfl⟩, by simp [strip_apply]⟩⟩

theorem upper_at (y : Above n → Loc u) : matrixAt u (upper y) = upper fun p => adeleAt u (y p) := Units.ext <| Matrix.ext fun i j => by
  simp only [matrixAt_apply, upper_apply]; split_ifs <;> first | omega | simp

theorem addChar_simple_adeleAt (y : Above n → Loc u) : adeleClassCharacter a (simple fun p => adeleAt u (y p)) = localAdditiveCharacter₂ a u (simple y) := by
  rw [waveAt_apply, simple, simple, map_sum (adeleAt u)]

theorem exists_squeeze (k : IsKernel κ) {V : Set (GL (Fin n) (Loc u))} (o : V ∈ 𝓝 1) : ∃ κ', IsKernel κ' ∧
    (∀ h, κ' h ≠ 0 → comp u h ∈ V ∧ ∃ x, κ (matrixAt u x * h) ≠ 0) ∧
    ∀ F : GA n E → ℂ, Continuous F → ∫ h, κ' h • F (strip u h) ∂haar = ∫ h, κ h • F (strip u h) ∂haar := by
  let O (x) : Set (GA n E) := (fun h => x⁻¹ * comp u h) ⁻¹' interior V
  have p (x) : IsOpen (O x) := isOpen_interior.preimage (continuous_comp.const_mul _)
  obtain ⟨s, l⟩ := k.2.elim_finite_subcover O p fun g _ => Set.mem_iUnion.2 ⟨comp u g, by simpa [O, mem_interior_iff_mem_nhds]⟩
  obtain ⟨ω, sub, -⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space k.2 (fun x : s => O x.1) (p ·.1) (locallyFinite_of_finite _)
    (by rwa [Set.iUnion_subtype])
  have part (i : s) : IsKernel fun h => ω i h * κ h := kernel_mul k (ω i).continuous
  have move (i : s) : IsKernel fun h => ω i (matrixAt u i.1 * h) * κ (matrixAt u i.1 * h) := (part i).translate (matrixAt u i.1)
  refine ⟨fun h => ∑ i : s, ω i (matrixAt u i.1 * h) * κ (matrixAt u i.1 * h), ⟨continuous_finsetSum _ fun i _ => (move i).1,
    by simpa only [Finset.sum_fn] using HasCompactSupport.finset_sum (s := .univ) fun i _ => (move i).2⟩, fun h z => ?_, fun F c => ?_⟩
  · obtain ⟨i, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    exact ⟨interior_subset (by simpa [O] using sub i (subset_tsupport _ (left_ne_zero_of_mul z))), i.1, right_ne_zero_of_mul z⟩
  have int {κ : GA n E → ℝ} (k : IsKernel κ) : Integrable (fun h => κ h • F (strip u h)) haar :=
    (k.1.smul (c.comp continuous_strip)).integrable_of_hasCompactSupport k.2.smul_right
  rw [integral_congr_ae (g := fun h => ∑ i, (ω i h * κ h) • F (strip u h)) (f := fun h => κ h • F (strip u h)) (.of_forall fun h => ?_)]
  · simp only [Finset.sum_smul]
    rw [integral_finsetSum _ fun i _ => int (move i), integral_finsetSum _ fun i _ => int (part i)]
    exact Finset.sum_congr rfl fun i _ => .trans (by simp only [map_mul, strip_matrixAt, one_mul]) (integral_mul_left_eq_self _ (matrixAt u i.1))
  by_cases z : κ h = 0
  · simp [z]
  · simp only [← Finset.sum_smul, ← Finset.sum_mul]; rw [← finsum_eq_sum_of_fintype, ω.sum_eq_one (subset_tsupport _ z), one_mul]

theorem exists_graft (k : IsKernel κ) (o : ∀ h, κ h ≠ 0 → comp u h ∈ maximalCompact n u) (c : Continuous f) (un : IsUnramified u f) (s : IsStep f') :
    ∃ κ', IsKernel κ' ∧ (∀ h, κ' h ≠ 0 → ∃ x, κ (matrixAt u x * h) ≠ 0) ∧ graft f' (conv κ f) = conv κ' (graft f' f) := by
  have a : ∀ᶠ y in 𝓝 1, ∀ x ∈ tsupport f', f' (x * y) = f' x := s.2.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(s.1.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x), (s.1.comp_continuous continuous_snd).eventually_eq (1, x)] with p a b
    simp_all
  obtain ⟨κ', k', near, e⟩ := exists_squeeze k (V := {y | ∀ x, f' (x * y) = f' x}) (by
    filter_upwards [a, (continuous_inv.tendsto' _ _ inv_one).eventually a] with y a b x
    by_contra ne
    exact ne ((image_eq_zero_of_notMem_tsupport fun o => ne (by simpa using (b (x * y) o).symm)).trans (image_eq_zero_of_notMem_tsupport (mt (a x) ne)).symm))
  refine ⟨κ', k', fun h z => (near h z).2, funext fun g => ?_⟩
  rw [graft_apply, Bounded.conv, ← integral_const_mul]
  refine .trans (integral_congr_ae (.of_forall fun h => ?_)) ((e (fun h => f' (comp u g) * f (strip u g * h)) (by fun_prop)).symm.trans
    (integral_congr_ae (.of_forall fun h => ?_)))
  · by_cases z : κ h = 0
    · simp [z]
    · simp only [strip_apply (g := h), ← mul_assoc, ← (matrixAt u).map_inv, un _ (inv_mem (o h z)), mul_smul_comm]
  · by_cases z : κ' h = 0
    · simp [z]
    · simp only [graft_apply, map_mul, (near h z).1 _]

theorem excess_whittaker (k : Nice f) (un : IsUnramified v f) (l : IsKernel κ) (o : ∀ g, κ g ≠ 0 → comp v g ∈ maximalCompact n v) (d : HasDegree (n * m) h)
    (pos : 0 ≤ flatOp v h m) (slow : ∀ V ∈ 𝓝 (1 : GA n E), ∃ ν : Measure (GA n E × GA n E), IsProbabilityMeasure ν ∧ (∀ᵐ g ∂ν, g ∈ V ×ˢ V) ∧
      Slow fun k => ‖∫ g, whittaker a (hecke v (h ^ k) (m * k) (poincare a fun x => conv κ f (g.1 * x))) g.2 ∂ν‖ₑ) :
    whittaker a (conv κ (fn (excess (flatOp v h m) (vec a f)))) 1 = 0 := by
  have e (j : ℕ) (x y) : whittaker a (hecke v (h ^ j) (m * j) (poincare a fun g => conv κ f (x * g))) y =
      ⟪vec a fun g => κ (y⁻¹ * g), (flatOp v h m ^ j) (vec a fun g => f (x * g))⟫_ℂ := by
    rw [inner_vec l (rep _), show (fun g => conv κ f (x * g)) = conv κ fun g => f (x * g) by unfold Bounded.conv; simp only [mul_assoc]]
    have c := (k.left x).convolve l
    have r := (c.rep_vec (a := a)).pow (unramified_series (unramified_seed (isUnramified_conv o fun k p g => by simp only [← mul_assoc, un k p]))) d j
    rw [← (k.left x).smooth_vec l, ← mul_apply_eq_comp, ((commute_smooth l fun g z => commute_flatOp (o g z)).pow_left j).eq, mul_apply_eq_comp] at r
    rw [r.unique (rep_smooth l (rep _)) (continuous_hecke ((Series.narrow_seed c.2).continuous (Series.continuous_mean c.1 c.2 _)))
      (l.continuous_conv (locallyIntegrable_fn _))]
  rw [← inner_vec l (rep _)]
  simpa only [one_mul] using slow_mean pos ((k.continuous_vec (a := a)).comp' continuous_fst) (((nice l).continuous_vec (a := a)).comp' continuous_snd.fun_inv)
    ((1, 1) : GA n E × GA n E) fun V p => by
      rw [nhds_prod_eq, mem_prod_self_iff] at p
      obtain ⟨W, p, sub⟩ := p
      exact (slow W p).imp fun ν ⟨a, b, c⟩ => ⟨a, b.mono sub, by simpa only [e] using c⟩

variable (n S) in
def integralOff : Subgroup (GA n E) := ⨅ p ∉ S, (maximalCompact n p).comap (comp p)

theorem mem_integralOff : g ∈ integralOff n S ↔ ∀ p ∉ S, comp p g ∈ maximalCompact n p := by simp [integralOff]

theorem exists_deep_prime (K : SlowKuznetsov n v) (ne : a ≠ 0) (out : v ∉ S) (dual : ∀ p ∉ S, SelfDual (localAdditiveCharacter₂ a p)) (small : Small (n * m) h)
    (pos : 0 ≤ flatOp v (square h) (2 * m : ℕ)) (k : Nice f) (basic : ∀ p ∉ S, IsBasic p f) : ∃ u ∉ S, u ≠ v ∧ ∃ ε > 0, ∀ κ, IsKernel κ →
    (∀ g, κ g ≠ 0 → g ∈ integralOff n S) → ∀ t, Deep ε t →
      whittaker a (conv κ (fn (excess (flatOp v (square h) (2 * m : ℕ)) (vec a f)))) (matrixAt u (Lat.torus t)) = 0 := by
  obtain ⟨u, off, other, K⟩ := K a S ne out dual
  obtain ⟨ε, p, deep⟩ := exists_deep n (dual u off)
  refine ⟨u, off, other, ε, p, fun κ l o t d => ?_⟩
  replace o (p) (q : p ∉ S) (g z) := mem_integralOff.1 (o g z) p q
  obtain ⟨Q, q⟩ : ∃ Q, excess (flatOp v (square h) (2 * m : ℕ)) = Q := ⟨_, rfl⟩
  have reg {f κ} (k : Nice f) (l : IsKernel κ) (o : ∀ g, κ g ≠ 0 → comp v g ∈ maximalCompact n v) :
      Continuous (conv κ (fn (Q (vec a f)))) ∧ Rep (Q (vec a (conv κ f))) (conv κ (fn (Q (vec a f)))) := by
    rw [← k.smooth_vec l, ← mul_apply_eq_comp, (commute_smooth l (A := Q) fun g z => q ▸ commute_excess (o g z)).eq, mul_apply_eq_comp]
    exact ⟨l.continuous_conv (locallyIntegrable_fn _), rep_smooth l (rep _)⟩
  have turn {f φ} (k : Nice f) (r : Continuous φ ∧ Rep (Q (vec a f)) φ) (x) :
      (Continuous fun g => φ (g * matrixAt u x)) ∧ Rep (Q (vec a fun g => f (g * matrixAt u x))) fun g => φ (g * matrixAt u x) := by
    rw [← k.right_vec, ← mul_apply_eq_comp, (q ▸ commute_excess (by simp [other.symm]) : Commute Q (right (matrixAt u x))).eq, mul_apply_eq_comp]
    exact ⟨r.1.comp (continuous_mul_const _), r.2.right _⟩
  have c := k.convolve l
  have b (p) (q : p ∉ S) : IsBasic p (conv κ f) := ⟨isUnramified_conv (o p q) (basic p q).1, fun g z => by
    obtain ⟨x, z⟩ := exists_ne_zero_of_integral_ne_zero z
    exact (mul_mem_cancel_right (o p q x (left_ne_zero_of_smul z))).1 (map_mul (comp p) g x ▸ (basic p q).2 _ (right_ne_zero_of_smul z))⟩
  have ex {f'} (s : IsStep f') : ∃ φ, (Continuous φ ∧ Rep (Q (vec a (graft f' (conv κ f)))) φ) ∧ (OnCell (v := u) f' → whittaker a φ 1 = 0) := by
    obtain ⟨κ', l', o', e⟩ := exists_graft l (o u off) k.1 (basic u off).1 s
    replace o' (g z) : comp v g ∈ maximalCompact n v := (o' g z).elim fun x z => by simpa [other.symm] using o v out _ z
    refine ⟨_, e ▸ reg (k.graft s) l' o', fun cell => q ▸ excess_whittaker (k.graft s) (fun x p g => ?_) l' o' (mul_left_comm 2 n m ▸ small.square.1) pos fun V p => ?_⟩
    · simp [graft_apply, strip_apply (g := matrixAt v x), other, (basic v out).1 x p]
    · exact (K _ f' ⟨c.1, c.2, S.eventually_cofinite_notMem.mono fun p q => (b p q).1⟩ b s cell m h small V p).imp fun ν ⟨a, b, c⟩ =>
        ⟨a, b.mono fun _ p => ⟨p.1, p.2.1⟩, by simpa only [e, Nat.cast_mul, Nat.cast_ofNat] using c⟩
  have (w : L2 n E) : ∃ z, ∀ {φ}, Continuous φ ∧ Rep w φ → z = whittaker a φ 1 := by
    by_cases e : ∃ φ, Continuous φ ∧ Rep w φ
    · obtain ⟨φ, c, r⟩ := e; exact ⟨whittaker a φ 1, fun s => by rw [r.unique s.2 c s.1]⟩
    · exact ⟨0, fun r => (e ⟨_, r⟩).elim⟩
  choose B val using this
  have z := deep (fun f' => B (Q (vec a (graft f' (conv κ f))))) ⟨fun {f₁ f₂} s t => ?_, fun {f'} z s => ?_, fun {f'} y s => ?_, fun {f'} y s => ?_,
    fun s cell => (ex s).elim fun φ r => (val _ r.1).trans (r.2 cell)⟩ t d
  · rw [show graft _ (conv κ f) = fun g => conv κ f (g * matrixAt u (Lat.torus t)) from funext fun g => ?_, val _ (turn c (reg k l (o v out)) _),
      whittaker_right, one_mul] at z
    · rwa [q]
    rw [graft_apply]
    by_cases p : comp u g * Lat.torus t ∈ maximalCompact n u
    · rw [← (b u off).1 _ p (strip u g)]; simp [p, strip_apply, mul_assoc]
    · rw [not_imp_comm.1 ((b u off).2 (g * matrixAt u (Lat.torus t))) (by simpa using p)]; simp [p]
  all_goals obtain ⟨φ, r, -⟩ := ex s
  · obtain ⟨ψ, r', -⟩ := ex t
    rw [val _ r, val _ r', show graft (f₁ + f₂) (conv κ f) = fun g => graft f₁ (conv κ f) g + graft f₂ (conv κ f) g from funext fun _ => add_mul ..,
      (c.graft s).vec_add (c.graft t), map_add, val _ ⟨r.1.fun_add r'.1, r.2.add r'.2⟩]
    simp only [whittaker, add_mul, integral_add (integrable_whittaker r.1) (integrable_whittaker r'.1)]
  · rw [val _ r, show graft (z • f') (conv κ f) = fun g => z * graft f' (conv κ f) g from funext fun _ => mul_assoc .., ← (c.graft s).smul_vec, map_smul,
      val _ ⟨r.1.const_mul z, r.2.smul z⟩, whittaker_mul fun _ => z]
  · rw [val _ r, show graft _ (conv κ f) = fun g => graft f' (conv κ f) (matrixAt u (upper y) * g) from funext fun _ => by simp [graft_apply],
      upper_at, (c.graft s).vec_upper, map_smul, addChar_simple_adeleAt, val _ ⟨r.1.const_mul _, r.2.smul _⟩, whittaker_mul fun _ => _]
  · rw [val _ r, show graft _ (conv κ f) = fun g => graft f' (conv κ f) (g * matrixAt u (upper y)) from funext fun _ => by simp [graft_apply],
      val _ (turn (c.graft s) r _), whittaker_right, ← addChar_simple_adeleAt, ← whittaker_upper (r.2.left r.1), one_mul, mul_one, upper_at]

end RamanujanBound.Change.Spectral
