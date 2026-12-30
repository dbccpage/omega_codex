import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Ideals

noncomputable section

open NumberField Filter Finset
open Real (exp log)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Hecke

theorem hasSum_act {Γ ι : Type} [Group Γ] (t : Alg Γ) {f : ι → Γ → ℂ} {F : Γ → ℂ} (h : ∀ g, HasSum (f · g) (F g)) (g : Γ) :
    HasSum (fun i => act t (f i) g) (act t F g) := by
  induction t using induction with
  | point r => simpa using h _
  | add s t hs ht => simpa using hs.add ht
  | smul c t ht => simpa using ht.mul_left c

theorem hasSum_antidiagonal {E : Type} [AddCommMonoid E] [HasAntidiagonal E] {f : E → E → ℂ} {g : E → ℂ} {a : ℂ} (s : Finset E)
    (zero : ∀ i ∉ s, ∀ j, f i j = 0) (inner : ∀ i, HasSum (f i) (g i)) (outer : HasSum g a) :
    HasSum (fun e => ∑ p ∈ antidiagonal e, f p.1 p.2) a := by
  have sum : Summable fun p : E × E => f p.1 p.2 := .of_norm <| (summable_prod_of_nonneg fun _ => norm_nonneg _).2
    ⟨fun i => (inner i).summable.norm, summable_of_ne_finset_zero (s := s) fun i hi => by simp [zero i hi]⟩
  rw [outer.unique (sum.hasSum.prod_fiberwise inner)]
  exact ((HasAntidiagonal.sigmaAntidiagonalEquivProd (A := E)).hasSum_iff.2 sum.hasSum).sigma fun e =>
    (HasAntidiagonal.antidiagonal e).hasSum fun p => f p.1 p.2

variable {K : Type} [Field K] [NumberField K] {n k N : ℕ} {v : Place K} {g r u : G K n} {e : Place K →₀ ℕ} {x D : ℝ}
  {a a' : Place K → Fin k → ℂ} {F F' : G K n → ℂ} {f : ℝ → ℂ} {t : Alg (G K n)}

def Omits (N : ℕ) (a : Place K → Fin k → ℂ) : Prop := ∀ v, Divides v N → a v = 0

theorem omits_off (N : ℕ) (a : Place K → Fin k → ℂ) : Omits N (off N a) := fun _ h => if_pos h

theorem omits_one (a : Place K → Fin k → ℂ) : Omits 1 a := fun v h => (v.isPrime.one_notMem (by simpa [Divides] using h)).elim

theorem Omits.of_dvd {M : ℕ} (h : Omits M a) (d : N ∣ M) : Omits N a := fun v hv => h v (divides_of_dvd hv d)

theorem Omits.pow (h : Omits N a) (c : ℕ) : Omits (N ^ c) a := fun v hv => h v (divides_of_pow hv)

theorem Omits.update (h : Omits N a) (v : Place K) : Omits N (Function.update a v 0) := fun w hw => by
  simp [Function.update_apply, h w hw]

theorem Omits.comp {l : ℕ} (h : Omits N a) (σ : Fin l → Fin k) : Omits N fun v i => a v (σ i) := fun v hv => by
  simp only [h v hv]; rfl

theorem norm_off_le (ha : ∀ v i, ‖a v i‖ ≤ 1) (N : ℕ) (v : Place K) (i : Fin k) : ‖off N a v i‖ ≤ 1 := by
  unfold off; split_ifs <;> simp [ha]

def DegreeLE (D : ℝ) (F : G K n → ℂ) : Prop := ∀ g, F g ≠ 0 → degree g ≤ D

def DegreeGE (D : ℝ) (F : G K n → ℂ) : Prop := ∀ g, F g ≠ 0 → D ≤ degree g

protected theorem DegreeGE.dual (h : DegreeGE D F) : DegreeLE (-D) fun g => F (dual g) := fun g hg => by
  linarith [h _ hg, degree_dual g]

theorem DegreeLE.act_eq_zero {M : ℝ} (hF : DegreeLE D F) (ht : HasMass (shell n e) M t) (he : e ∉ below K (D - degree g)) :
    act t F g = 0 :=
  ht.act_eq_zero fun r hr => by_contra fun h => he (mem_below.2 (by linarith [hF _ h, degree_mul g r, degree_of_mem_shell hr]))

theorem DegreeLE.act_shell {M : ℝ} (hF : DegreeLE D F) (ht : HasMass (shell n e) M t) : DegreeLE D (act t F) := fun g hg => by
  contrapose! hg
  exact hF.act_eq_zero ht (by rw [mem_below]; linarith [logNorm_nonneg e])

theorem DegreeLE.exists_act (hF : DegreeLE D F) (t : Alg (G K n)) : ∃ D, DegreeLE D (act t F) := by
  induction t using induction with
  | point r => exact ⟨D - degree r, fun g hg => by linarith [hF _ (act_point r F g ▸ hg), degree_mul g r]⟩
  | add s t hs ht =>
    obtain ⟨A, hs⟩ := hs; obtain ⟨B, ht⟩ := ht
    exact ⟨max A B, fun g hg => le_max_iff.2 (Or.imp (hs g) (ht g) (by contrapose! hg; simp [hg]))⟩
  | smul c t ht => exact ht.imp fun A h g hg => h g fun e => hg (by simp [e])

theorem hasSum_raiseBy (hF : DegreeLE D F) (b : Place K → ℂ) (g : G K n) :
    HasSum (fun e => power b e * act (sublattices n e) F g) (raiseBy b F g) := by
  suffices raiseBy b F g = ∑ e ∈ below K (D - degree g), power b e * act (sublattices n e) F g from
    this ▸ hasSum_sum_of_ne_finset_zero fun e he => by rw [hF.act_eq_zero (hasMass_sublattices e) he, mul_zero]
  have ord {e} {r : G K n} (h : r ∈ cosetsOf n e) (v) : (detOrder v r).toNat = e v := by
    simp [detOrder_eq, ((shell_of_mem_cosetsOf h).2 v).1.2]
  rw [raiseBy, finsum_mem_eq_sum_of_subset (t := (below K (D - degree g)).biUnion (cosetsOf n)), sum_biUnion]
  · refine sum_congr rfl fun e _ => ?_
    simp only [sublattices, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
      act_point, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    simp only [cosetWeight, ord hr, degree_of_mem_shell (shell_of_mem_cosetsOf hr), power, Finsupp.prod]
    rw [finprod_eq_prod_of_mulSupport_subset (s := e.support) _ (Function.mulSupport_subset_iff'.2 (by simp +contextual))]
    ring
  · exact fun e _ e' _ ne => disjoint_left.2 fun r h h' => ne (Finsupp.ext fun v => (ord h v).symm.trans (ord h' v))
  · rintro r ⟨hr, ne⟩
    obtain ⟨e, he⟩ := mem_cosets.1 hr
    exact mem_biUnion.2 ⟨e, mem_below.2 (by
      linarith [hF _ (right_ne_zero_of_mul ne), degree_mul g r, degree_of_mem_shell (shell_of_mem_cosetsOf he)]), he⟩
  · exact fun r hr => mem_cosets.2 ((mem_biUnion.1 hr).imp fun _ h => h.2)

@[simp] theorem raise_zero (a : Place K → Fin 0 → ℂ) (F : G K n → ℂ) : raise a F = F := rfl

theorem raise_succ (a : Place K → Fin (k + 1) → ℂ) (F : G K n → ℂ) :
    raise a F = raiseBy (a · 0) (raise (fun v i => a v i.succ) F) := by simp [raise]

theorem raiseBy_eq (b : Place K → ℂ) (F : G K n → ℂ) : raiseBy b F = raise (fun v (_ : Fin 1) => b v) F := by simp [raise_succ]

theorem lower_eq (a : Place K → Fin k → ℂ) (F : G K n → ℂ) : lower a F = fun g => raise a (fun y => F (dual y)) (dual g) := by
  unfold lower raise
  generalize List.ofFn _ = l
  induction l with
  | nil => simp
  | cons b l ih => ext g; simp only [List.foldr_cons, ih, lowerBy, raiseBy, map_mul, dual_dual]

theorem raise_left (a : Place K → Fin k → ℂ) (F : G K n → ℂ) (x g : G K n) :
    raise a F (x * g) = raise a (fun y => F (x * y)) g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [raise_succ, raiseBy, mul_assoc, ih]

theorem raise_const_mul (a : Place K → Fin k → ℂ) (c : ℂ) (F : G K n → ℂ) (g : G K n) :
    raise a (fun y => c * F y) g = c * raise a F g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [raise_succ, raiseBy, ih]; rw [mul_finsum_mem]; simp only [mul_left_comm c]

theorem lower_left (a : Place K → Fin k → ℂ) (F : G K n → ℂ) (x g : G K n) :
    lower a F (x * g) = lower a (fun y => F (x * y)) g := by simp only [lower_eq, map_mul, raise_left, dual_dual]

theorem lower_const_mul (a : Place K → Fin k → ℂ) (c : ℂ) (F : G K n → ℂ) (g : G K n) :
    lower a (fun y => c * F y) g = c * lower a F g := by simp only [lower_eq, raise_const_mul]

theorem isAutomorphic_raise (a : Place K → Fin k → ℂ) (hF : IsAutomorphic F) : IsAutomorphic (raise a F) := fun γ g => by
  simp only [raise_left, hF γ]

theorem isAutomorphic_lower (a : Place K → Fin k → ℂ) (hF : IsAutomorphic F) : IsAutomorphic (lower a F) := fun γ g => by
  simp only [lower_left, hF γ]

theorem isWhittaker_lower (a : Place K → Fin k → ℂ) (hF : IsWhittaker F) : IsWhittaker (lower a F) := fun x g => by
  simp only [lower_left, hF x, lower_const_mul]

variable (n) in
def graded : ∀ {k : ℕ}, (Place K → Fin k → ℂ) → (Place K →₀ ℕ) → Alg (G K n)
  | 0, _, e => if e = 0 then 1 else 0
  | _ + 1, a, e => ∑ p ∈ antidiagonal e, power (a · 0) p.1 • (sublattices n p.1 * graded (fun v i => a v i.succ) p.2)

theorem graded_eq_zero (ha : a v = 0) (he : e v ≠ 0) : graded n a e = 0 := by
  induction k generalizing e with
  | zero => exact if_neg (by rintro rfl; exact he rfl)
  | succ k ih =>
    refine sum_eq_zero fun p hp => ?_
    by_cases h : p.1 v = 0
    · rw [ih (by simp only [ha]; rfl) (by simpa [← mem_antidiagonal.1 hp, h] using he)]; simp
    · rw [power_eq_zero (b := (a · 0)) (congrFun ha 0) h, zero_smul]

@[simp] theorem graded_zero (a : Place K → Fin k → ℂ) : graded n a 0 = 1 := by induction k <;> simp [graded, power, *]

theorem graded_mem (ha : Omits N a) (e : Place K →₀ ℕ) : graded n a e ∈ algebra K n N := by
  induction k generalizing e with
  | zero => unfold graded; split_ifs <;> simp
  | succ k ih =>
    refine Subalgebra.sum_mem _ fun p _ => ?_
    by_cases h : power (a · 0) p.1 = 0
    · simp [h]
    exact Subalgebra.smul_mem _ (mul_mem (sublattices_mem fun v hv => by_contra fun ne =>
      h (power_eq_zero (b := (a · 0)) (congrFun (ha v hv) 0) ne)) (ih (ha.comp _) _)) _

theorem hasMass_graded_of_le {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, ∀ e' ≤ e, ‖power (a · i) e'‖ ≤ A) :
    HasMass (shell n e) ((A * exp (logNorm e) ^ (2 * n + 1)) ^ k) (graded n a e) := by
  induction k generalizing e with
  | zero => unfold graded; split_ifs with h; exacts [.one (h ▸ one_mem_shell), .zero zero_le_one]
  | succ k ih =>
    refine (HasMass.sum (M := A * (exp (logNorm e) ^ (2 * n) * (A * exp (logNorm e) ^ (2 * n + 1)) ^ k)) fun p hp => ?_).mono le_rfl ?_
    · obtain rfl := mem_antidiagonal.1 hp
      refine (((hasMass_sublattices _).mul (ih fun i e' h => ha _ e' (h.trans le_add_self)) fun _ h _ => mul_mem_shell h).smul
        (ha 0 _ le_self_add)).mono le_rfl ?_
      gcongr <;> simp [logNorm_nonneg]
    · grw [card_antidiagonal_le]; exact le_of_eq (by ring)

theorem hasMass_graded (ha : ∀ v i, ‖a v i‖ ≤ 1) (e : Place K →₀ ℕ) :
    HasMass (shell n e) (exp (logNorm e) ^ ((2 * n + 1) * k)) (graded n a e) := by
  simpa only [one_mul, ← pow_mul] using hasMass_graded_of_le (n := n) (e := e) zero_le_one fun i e _ => norm_power_le (ha · i) e

theorem exists_hasMass_graded (n : ℕ) (a : Place K → Fin k → ℂ) (e : Place K →₀ ℕ) : ∃ M, HasMass (shell n e) M (graded n a e) := by
  obtain ⟨A, h0, hA⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i =>
    (Set.finite_Iic e).eventually_all.2 fun e' _ => eventually_ge_atTop ‖power (a · i) e'‖)).exists
  exact ⟨_, hasMass_graded_of_le h0 hA⟩

private theorem degreeLE_of_hasSum (hF : DegreeLE D F) (h : ∀ g, HasSum (fun e => act (graded n a e) F g) (F' g)) :
    DegreeLE D F' := fun g hg => by
  by_contra lt
  exact hg ((h g).unique (hasSum_zero.congr_fun fun e =>
    not_imp_comm.1 (hF.act_shell (exists_hasMass_graded n a e).choose_spec g) lt))

theorem hasSum_raise (hF : DegreeLE D F) (a : Place K → Fin k → ℂ) (g : G K n) :
    HasSum (fun e => act (graded n a e) F g) (raise a F g) := by
  induction k generalizing g with
  | zero => exact (hasSum_ite_eq 0 (F g)).congr_fun fun e => by unfold graded; split_ifs <;> simp
  | succ k ih =>
    rw [raise_succ]
    refine (hasSum_antidiagonal (below K (D - degree g)) (fun e he e' => ?_)
      (fun e => (hasSum_act (sublattices n e) (ih fun v i => a v i.succ) g).mul_left (power (a · 0) e))
      (hasSum_raiseBy (degreeLE_of_hasSum hF (ih _)) _ g)).congr_fun fun e => by simp [graded]
    exact mul_eq_zero_of_right _ ((hF.act_shell (exists_hasMass_graded n _ e').choose_spec).act_eq_zero (hasMass_sublattices e) he)

theorem hasSum_lower (hF : DegreeGE D F) (a : Place K → Fin k → ℂ) (g : G K n) :
    HasSum (fun e => act (push dual (graded n a e)) F g) (lower a F g) := by
  simpa only [lower_eq, act_dual] using hasSum_raise hF.dual a (dual g)

protected theorem DegreeLE.raise (hF : DegreeLE D F) (a : Place K → Fin k → ℂ) : DegreeLE D (raise a F) :=
  degreeLE_of_hasSum hF (hasSum_raise hF a)

protected theorem DegreeGE.lower (hF : DegreeGE D F) (a : Place K → Fin k → ℂ) : DegreeGE D (lower a F) := fun g hg => by
  rw [lower_eq] at hg; linarith [hF.dual.raise a _ hg, degree_dual g]

theorem act_graded_weight (a : Place K → Fin k → ℂ) (e : Place K →₀ ℕ) (f : ℝ → ℂ) (F : G K n → ℂ) (g : G K n) :
    act (graded n a e) (fun y => f (degree y) * F y) g = f (degree g + logNorm e) * act (graded n a e) F g := by
  rw [← act_const_mul]
  exact (exists_hasMass_graded n a e).choose_spec.act_congr fun r hr => by simp only [degree_mul, degree_of_mem_shell hr]

variable (n) in
def weighted (a : Place K → Fin k → ℂ) (f : ℝ → ℂ) (x : ℝ) : Alg (G K n) := ∑ e ∈ below K x, f (logNorm e) • graded n a e

theorem weighted_mem (ha : Omits N a) (f : ℝ → ℂ) (x : ℝ) : weighted n a f x ∈ algebra K n N :=
  Subalgebra.sum_mem _ fun e _ => Subalgebra.smul_mem _ (graded_mem ha e) _

variable (K n k) in
theorem exists_hasMass_weighted : ∃ C : ℕ, ∀ N (a : Place K → Fin k → ℂ) (f : ℝ → ℂ) (M x : ℝ), Omits N a →
    (∀ v i, ‖a v i‖ ≤ 1) → (∀ y ∈ Set.Icc 0 x, ‖f y‖ ≤ M) → 0 ≤ x →
    HasMass {r | r ∈ away K n N ∧ IsIntegral r.val ∧ degree r ∈ Set.Icc 0 x ∧ f (degree r) ≠ 0} (M * exp (C * (x + 1)))
      (weighted n a f x) := by
  obtain ⟨C, hC⟩ := exists_card_below_le K
  refine ⟨C + (2 * n + 1) * k, fun N a f M x om ha hf hx => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0 ⟨le_rfl, hx⟩)
  refine (HasMass.sum (M := M * exp (x + 1) ^ ((2 * n + 1) * k)) fun e he => ?_).mono le_rfl ?_
  · by_cases z : f (logNorm e) • graded n a e = 0
    · exact z ▸ .zero (by positivity)
    have mem : logNorm e ∈ Set.Icc 0 x := ⟨logNorm_nonneg e, mem_below.1 he⟩
    refine ((hasMass_graded ha e).smul (hf _ mem)).mono (fun r hr => ⟨away_of_mem_shell hr fun v hv => ?_, integral_of_mem_shell hr,
      degree_of_mem_shell hr ▸ ⟨mem, left_ne_zero_of_smul z⟩⟩) (by gcongr; linarith [mem.2])
    by_contra ne; simp [graded_eq_zero (om v hv) ne] at z
  · grw [hC x hx, Real.exp_nat_mul, Real.exp_nat_mul]; exact le_of_eq (by ring)

theorem raise_eq_sum (hF : DegreeLE D F) (a : Place K → Fin k → ℂ) (hx : D ≤ degree g + x) :
    raise a F g = ∑ e ∈ below K x, act (graded n a e) F g :=
  (hasSum_raise hF a g).unique <| hasSum_sum_of_ne_finset_zero fun e he =>
    hF.act_eq_zero (exists_hasMass_graded n a e).choose_spec (by rw [mem_below] at *; linarith)

theorem raise_eq_act (hF : DegreeLE D F) (a : Place K → Fin k → ℂ) (hx : D ≤ degree g + x) :
    raise a F g = act (weighted n a 1 x) F g := by simp [raise_eq_sum hF a hx, weighted]

theorem lower_eq_act (hF : DegreeGE D F) (a : Place K → Fin k → ℂ) (hx : degree g ≤ D + x) :
    lower a F g = act (push dual (weighted n a 1 x)) F g := by
  rw [lower_eq, act_dual]; exact raise_eq_act hF.dual a (by linarith [degree_dual g])

theorem raise_weight (hf : ∀ y, f y ≠ 0 → y ≤ x) (a : Place K → Fin k → ℂ) (F : G K n → ℂ) (g : G K n) :
    raise a (fun y => f (degree y - degree g) * F y) g = act (weighted n a f x) F g := by
  rw [raise_eq_sum (D := degree g + x) (fun y h => by linarith [hf _ (left_ne_zero_of_mul h)]) a le_rfl]
  simp [act_graded_weight a _ fun d => f (d - degree g), weighted]

theorem lower_weight (hf : ∀ y, f y ≠ 0 → y ≤ x) (a : Place K → Fin k → ℂ) (F : G K n → ℂ) (g : G K n) :
    lower a (fun y => f (degree g - degree y) * F y) g = act (push dual (weighted n a f x)) F g := by
  simp only [lower_eq, act_dual, ← raise_weight hf, degree_dual, sub_neg_eq_add, add_comm]

theorem raise_right (ha : Omits N a) (hD : DegreeLE D F) (hF : IsSpherical N F) (hu : u ∈ unitsOff K n N) (g : G K n) :
    raise a F (g * u) = raise a (fun y => F (y * u)) g :=
  (hasSum_raise hD a _).unique <| (hasSum_raise (D := D - degree u) (fun y h => by linarith [hD _ h, degree_mul y u]) a g).congr_fun
    fun e => act_right (graded_mem ha e) hF hu g

theorem lower_right (ha : Omits N a) (hD : DegreeGE D F) (hF : IsSpherical N F) (hu : u ∈ unitsOff K n N) (g : G K n) :
    lower a F (g * u) = lower a (fun y => F (y * u)) g := by
  simp only [lower_eq, map_mul, raise_right ha hD.dual hF.dual (u := dual u) fun v hv => component_dual u ▸ dual_mem_maximalCompact₂ (hu v hv), dual_dual]

protected theorem IsSpherical.raise (hF : IsSpherical N F) (ha : Omits N a) (hD : DegreeLE D F) : IsSpherical N (raise a F) :=
  fun v hv k hk g => by simp only [raise_right ha hD hF (single_mem_unitsOff hk), hF v hv k hk]

protected theorem IsSpherical.lower (hF : IsSpherical N F) (ha : Omits N a) (hD : DegreeGE D F) : IsSpherical N (lower a F) :=
  lower_eq a F ▸ (hF.dual.raise ha hD.dual).dual

theorem act_raise (ht : t ∈ algebra K n N) (ha : Omits N a) (hD : DegreeLE D F) (hF : IsSpherical N F) :
    act t (raise a F) = raise a (act t F) := funext fun g =>
  (hasSum_act t (hasSum_raise hD a) g).unique <| (hasSum_raise (hD.exists_act t).choose_spec a g).congr_fun
    fun e => congrFun (act_comm ht (graded_mem ha e) hF) g

theorem act_graded {β : Place K → Fin n → ℂ} (ha : Omits N a) (h : ∀ v, ¬Divides v N → IsEigenAt v (β v) F) (e : Place K →₀ ℕ) :
    act (graded n a e) F = coefficient (tensor a β) e • F := by
  induction k generalizing e with
  | zero => by_cases he : e = 0
            · simp [he, coefficient]
            obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 he
            rw [coefficient, Finsupp.prod, prod_eq_zero hv (by simpa [PowerSeries.coeff_one] using hv)]; simp [graded, he]
  | succ k ih =>
    have split (v) : eulerSeries (tensor a β v) =
        PowerSeries.rescale (a v 0) (eulerSeries (β v)) * eulerSeries (tensor (fun v i => a v (Fin.succ i)) β v) := by
      simp [eulerSeries, tensor, Fintype.prod_prod_type, Fin.prod_univ_succ, PowerSeries.rescale_mk, mul_pow]
    simp only [coefficient_eq, split, PowerSeries.coeff_mul, PowerSeries.coeff_rescale]
    rw [← sum_prod_mul_prod (f := fun v m => a v 0 ^ m * PowerSeries.coeff m (eulerSeries (β v)))
      (f' := fun v m => PowerSeries.coeff m (eulerSeries (tensor (fun v i => a v (Fin.succ i)) β v))) (by simp) (by simp),
      graded, map_sum, LinearMap.sum_apply, sum_smul]
    refine sum_congr rfl fun p _ => ?_
    rw [Finsupp.prod_mul, ← coefficient_eq, ← coefficient_eq, ← power]
    by_cases z : power (a · 0) p.1 = 0
    · simp [z]
    simp only [map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, ih (ha.comp _),
      act_sublattices fun v ne => h v fun hv => z (power_eq_zero (b := (a · 0)) (congrFun (ha v hv) 0) ne)]
    module

theorem raise_eigen {β : Place K → Fin n → ℂ} (ha : Omits N a) (h : ∀ v, ¬Divides v N → IsEigenAt v (β v) F)
    (hf : ∀ y, f y ≠ 0 → y ≤ D) (g : G K n) : raise a (fun y => f (degree y) * F y) g =
      (∑ᶠ e, f (degree g + logNorm e) * coefficient (tensor a β) e) * F g := by
  rw [raise_eq_sum (x := D - degree g) (fun y h => hf _ (left_ne_zero_of_mul h)) a (by simp),
    finsum_eq_sum_of_support_subset (s := below K (D - degree g)) _ fun e he => mem_below.2 (by linarith [hf _ (left_ne_zero_of_mul he)])]
  simp [act_graded_weight, act_graded ha h, sum_mul, mul_assoc]

theorem raise_eq_smoothSum {β : Place K → Fin n → ℂ} (ha : Omits N a) (h : ∀ v, ¬Divides v N → IsEigenAt v (β v) F)
    {α : ℝ → ℝ} (hα : HasCompactSupport α) (x : ℝ) (g : G K n) :
    raise a (fun y => α (x - degree y) * F y) g = smoothSum α (tensor a β) (x - degree g) * F g := by
  obtain ⟨R, hR⟩ := hα.isCompact.bddBelow
  simpa only [smoothSum, sub_sub] using raise_eigen ha h (f := fun d => α (x - d)) (D := x - R)
    (fun y hy => by linarith [hR (subset_tsupport α (Complex.ofReal_ne_zero.1 hy))]) g

end FontaineMazurTheory.Automorphy.Hecke
