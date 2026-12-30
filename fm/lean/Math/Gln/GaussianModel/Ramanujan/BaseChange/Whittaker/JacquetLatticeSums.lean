import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Pieri
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.LatticeBlocks

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Finset IsLocalRing Constant Filter
variable {O K X : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {ψ : AddChar K ℂ}

variable (X) in
theorem exists_total : ∃ l : (X → ℂ) →ₗ[ℂ] ℂ, ∀ f (s : Finset X), (∀ x, f x ≠ 0 → x ∈ s) → l f = ∑ x ∈ s, f x := by
  obtain ⟨g, e⟩ := (Finsupp.lcoeFun (α := X) (M := ℂ) (R := ℂ)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  refine ⟨Finsupp.linearCombination ℂ 1 ∘ₗ g, fun f s h => ?_⟩
  rw [LinearMap.comp_apply, show g f = .onFinset s f h from congr($e (.onFinset s f h))]
  simp [Finsupp.linearCombination_onFinset]

section
variable {n j : ℕ} {μ ν : Fin n → ℤ} {w : Lat O K n → ℂ} {P : Laurent n}

def jac : (Lat O K n → ℂ) →ₗ[ℂ] (Fin n → ℤ) → ℂ :=
  .pi fun μ => half O μ • (exists_total _).choose ∘ₗ .pi fun A => if low A = μ then .proj A else 0

theorem jac_apply : jac w μ = half O μ * (exists_total _).choose fun A => if low A = μ then w A else 0 :=
  congrArg (_ * (exists_total _).choose ·) (funext fun A => by by_cases h : low A = μ <;> simp [h])

theorem jac_eq (s : Finset (Lat O K n)) (p : ∀ A ∈ s, low A = μ) (q : ∀ A, low A = μ → w A ≠ 0 → A ∈ s) : jac w μ = half O μ * ∑ A ∈ s, w A := by
  rw [jac_apply, (exists_total _).choose_spec _ s (by simpa), sum_ite_of_true p]

theorem jac_congr {w'} (h : ∀ A, low A = μ → w A = w' A) : jac w μ = jac w' μ := by simp +contextual only [jac_apply, h]

def Tame (w : Lat O K n → ℂ) : Prop := ∀ᶠ N in atTop, ∀ A, w A ≠ 0 → ∀ i, -N ≤ gr A i ∧ gr A i ≤ N

theorem Tame.scale (t : Tame w) (m) : Tame fun A : Lat O K n => w (A.scale m) :=
  t.exists.elim fun N h => (eventually_ge_atTop (N + m.natAbs)).mono fun M l A ne i => by have := h _ ne i; rw [gr_scale] at this; omega

def coeffs : Laurent n →ₗ[ℂ] (Fin n → ℤ) → ℂ := LinearMap.applyₗ (Pi.single 0 1) ∘ₗ shift.toLinearMap

theorem coeffs_mul (Q : Laurent n) : coeffs (Q * P) = shift Q (coeffs P) := by simp [coeffs]

theorem coeffs_single (c) : coeffs (.single ν c) μ = if μ + ν = 0 then c else 0 := by simp [coeffs, shift, Pi.single_apply]

theorem finite_sum (c : Fin n → ℤ) (s) : {μ | c ≤ μ ∧ ∑ i, μ i = s}.Finite := (Set.finite_Icc c fun i => c i + s - ∑ i, c i).subset fun μ ⟨l, e⟩ => ⟨l, fun i => by
  have := single_le_sum (f := fun i => μ i - c i) (fun i _ => sub_nonneg.2 (l i)) (mem_univ i)
  rw [sum_sub_distrib] at this; dsimp only; omega⟩

variable [Finite (ResidueField O)]

theorem Tame.finset (t : Tame w) (μ) : ∃ s : Finset _, ∀ A, A ∈ s ↔ low A = μ ∧ w A ≠ 0 := t.exists.elim fun N h =>
  (((Set.finite_Icc (fun _ => -N) fun _ => N).biUnion fun ν _ => finite_grades O K ν μ).subset (t := {A | low A = μ ∧ w A ≠ 0}) fun A m =>
    Set.mem_biUnion (x := gr A) (forall_and.1 (h A m.2)) ⟨rfl, m.1⟩).exists_finset

theorem Tame.act (t : Tame w) (h) : Tame (act O h w) := by
  induction h using MvPolynomial.induction_on with
  | C r => exact t.mono fun N h A ne => h A fun z => ne (by simp [z])
  | add _ _ p q => filter_upwards [p, q] with N p q A ne; exact (not_and_or.1 fun z => ne (by simp [z])).elim (p A) (q A)
  | mul_X h j ih =>
    obtain ⟨N, ih⟩ := ih.exists
    filter_upwards [eventually_gt_atTop N] with M l A ne i
    rw [mul_comm, map_mul, act_X, Module.End.mul_apply, step_eq] at ne
    obtain ⟨B, m, ne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ne)
    have p : gr B i ≤ _ := gr_anti (mem_between.1 m).1 i
    have q : _ ≤ gr B i := gr_anti (mem_between.1 m).2.1 i
    have := ih B ne i
    rw [gr_scale] at p; omega

open Classical in
theorem Tame.jac_step (t : Tame w) : jac (step O j w) μ = ∑ S ∈ powersetCard j univ, jac w (μ + ind S) := by
  choose s h using t.finset
  rw [jac_congr (w' := (root O ^ (j * (n - j)))⁻¹ • ∑ S ∈ powersetCard j univ, ∑ B ∈ s (μ + ind S), w B • fun A => if A ∈ up j B then 1 else 0)]
  · simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun S m => ?_
    obtain rfl := mem_powersetCard_univ.1 m
    rw [jac_eq (s (μ + ind S)) (by simp +contextual [h]) (by simp +contextual [h]), mul_sum]
    refine sum_congr rfl fun B m => ?_
    have e := ((h _ _).1 m).1
    rw [jac_eq {A ∈ up #S B | low B = low A + ind S} (by simp +contextual [e]) (by simp +contextual [e]), sum_ite_of_true (by simp +contextual), sum_const,
      card_up_low_eq_residues_pow_inversions, half_ind]
    simp only [nsmul_eq_mul, Nat.cast_pow]; ring
  rintro A rfl
  simp only [step_eq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [sum_by_ind (j := j) (fun B => low B - low A) fun B m => ?_]
  · refine congrArg _ (sum_congr rfl fun S _ => (sum_filter_ne_zero _).symm.trans (sum_congr (ext fun B => ?_) fun _ _ => rfl))
    simp only [mem_filter, h, mem_down, sub_eq_iff_eq_add']; tauto
  obtain ⟨p, q, e⟩ := mem_between.1 m
  have anti {A B : Lat O K n} (l : A ≤ B) (i) : low B i ≤ low A i := gr_anti (Lat.smul_le_smul.2 l) _
  exact ⟨fun i => ⟨sub_nonneg.2 (anti q i), by simpa using anti p i⟩, by simp [sum_low, e]⟩

theorem Tame.jac_act (t : Tame w) (e : jac w = coeffs P) (h) : jac (Change.act O h w) = coeffs (satake h * P) := by
  rw [coeffs_mul, ← e]
  induction h using MvPolynomial.induction_on with
  | C r => simp [-AddMonoidAlgebra.coe_algebraMap]
  | add _ _ p q => simp [p, q]
  | mul_X h j ih => ext; rw [mul_comm, ← gen_succ]; simp [(t.act h).jac_step, satake_gen, ih]

theorem Tame.jac_scale (t : Tame w) (e : jac w = coeffs P) (m) : jac (fun A : Lat O K n => w (A.scale m)) = coeffs (.single (fun _ => m) 1 * P) := by
  ext μ
  obtain ⟨s, h⟩ := (t.scale m).finset μ
  have l (A : Lat O K n) : low (A.scale m) = low A + fun _ => m := by ext; simp [add_comm]
  have z : height (fun _ : Fin n => m) = 0 := by
    have := card_inversions (S := (univ : Finset (Fin n)))
    rw [height, ← sum_mul]
    exact mul_eq_zero_of_left (by simpa [inversions, height, ind] using this.symm) _
  have inj : (Lat.scale m : Lat O K n → _).Injective := MulAction.injective _
  rw [coeffs_mul, ← e, shift_single, jac_eq s (by simp +contextual [h]) (by simp +contextual [h]),
    jac_eq (s.map ⟨Lat.scale m, inj⟩) (forall_mem_map.2 (by simp +contextual [h, l])) fun A => ?_]
  · simp [half, height_add, z]
  obtain ⟨A, rfl⟩ : ∃ B : Lat O K n, B.scale m = A := MulAction.surjective _ A
  exact fun p q => mem_map_of_mem _ ((h A).2 ⟨by simpa [l] using p, q⟩)

end

variable {a b : ℕ} {μ μ' : Fin a → ℤ} {ν ν' : Fin b → ℤ} {F : Lat O K a → Lat O K b → ℂ} {w : Lat O K (a + b) → ℂ}

def join (μ : Fin a → ℤ) (ν : Fin b → ℤ) : Fin (a + b) → ℤ := Fin.append μ ν ∘ (turn a b).symm

@[simp] theorem join_turn (i) : join μ ν (turn a b i) = Fin.append μ ν i := by simp [join]

theorem eq_join {ξ} : ξ = join μ ν ↔ (∀ i, ξ (turn a b (.castAdd b i)) = μ i) ∧ ∀ i, ξ (turn a b (.natAdd a i)) = ν i := by
  rw [funext_iff, (turn a b).surjective.forall, Fin.forall_fin_add]; simp

@[simp] theorem join_add : join μ ν + join μ' ν' = join (μ + μ') (ν + ν') := by simp [eq_join]

theorem height_join : height (join μ ν) = height μ + height ν + (a * ∑ i, ν i - b * ∑ i, μ i) := by
  rw [height, ← Equiv.sum_comp (turn a b), Fin.sum_univ_add, sub_eq_neg_add ((a : ℤ) * _), add_add_add_comm]
  simp only [height, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  congr! 2 <;> simp <;> ring

def late : Laurent a →ₐ[ℂ] Laurent (a + b) := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (.mk' (join · 0) (by simp))

def early : Laurent b →ₐ[ℂ] Laurent (a + b) := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (.mk' (join 0) (by simp))

@[simp] theorem jacquetLatticeSum_single (c) : late (b := b) (.single μ c) = .single (join μ 0) c := by simp [late]

@[simp] theorem early_single (c) : early (a := a) (.single ν c) = .single (join 0 ν) c := by simp [early]

def jac₂ (μ : Fin a → ℤ) (ν : Fin b → ℤ) : (Lat O K a → Lat O K b → ℂ) →ₗ[ℂ] ℂ := .proj μ ∘ₗ jac ∘ₗ (.proj ν ∘ₗ jac).compLeft _

theorem jac₂_apply : jac₂ μ ν F = jac (fun A => jac (F A) ν) μ := rfl

theorem jac₂_eq (s t : Finset _) (p : ∀ A ∈ s, low A = μ) (q : ∀ B ∈ t, low B = ν) (h : ∀ A B, low A = μ → low B = ν → F A B ≠ 0 → A ∈ s ∧ B ∈ t) :
    jac₂ μ ν F = half O μ * half O ν * ∑ p ∈ s ×ˢ t, F p.1 p.2 := by
  rw [jac₂_apply, jac_congr fun A e => jac_eq t q fun B f ne => (h A B e f ne).2, jac_eq s p fun A e ne => ?_, ← mul_sum, sum_product', mul_assoc]
  obtain ⟨B, m, ne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ne)
  exact (h A B e (q B m) ne).1

def tensor (u : Lat O K a → ℂ) (w : Lat O K b → ℂ) (A : Lat O K a) (B : Lat O K b) : ℂ := u A * w B

theorem jac₂_tensor {u : Lat O K a → ℂ} {w : Lat O K b → ℂ} {P P'} (p : jac u = coeffs P) (q : jac w = coeffs P') :
    jac₂ μ ν (tensor u w) = coeffs (late P * early P') (join μ ν) := by
  have : (fun A => jac (tensor u w A) ν) = jac w ν • u := funext fun A => (congrFun (jac.map_smul (u A) w) ν).trans (mul_comm ..)
  rw [jac₂_apply, this, map_smul, p, q, Pi.smul_apply, smul_eq_mul]
  clear * -
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ p q => simp [mul_add, add_mul, p, q]
  | single μ' c =>
    induction P' using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ p q => simp [mul_add, add_mul, p, q]
    | single ν' d =>
      have (μ : Fin a → ℤ) (ν : Fin b → ℤ) : join μ ν = 0 ↔ μ = 0 ∧ ν = 0 := by rw [eq_comm, eq_join]; simp [funext_iff, eq_comm]
      rw [mul_comm, coeffs_single, coeffs_single, ite_zero_mul_ite_zero]; simp [coeffs_single, this]

def push (w : Lat O K (a + b) → ℂ) (A : Lat O K a) (B : Lat O K b) : ℂ :=
  root O ^ (b * A.level - a * B.level) * ∑ᶠ L ∈ {L | part L = A ∧ quot L = B}, w (weyl a b K • L)

theorem low_weyl (L : Lat O K (a + b)) : low (weyl a b K • L) = join μ ν ↔ low (part L) = μ ∧ low (quot L) = ν := by
  rw [eq_join]; simp only [funext_iff, low_part, low_quot]

variable (O ψ a b) in
def nice : Submodule ℂ (Lat O K a → Lat O K b → ℂ) where
  carrier := {F | (∀ (y : Above a → K) (z : Above b → K) (A : Lat O K a) (B : Lat O K b), F (upper y • A) (upper z • B) = ψ (simple y + simple z) * F A B) ∧
    ∀ᶠ N in atTop, ∀ A B, F A B ≠ 0 → (∀ i, -N ≤ gr A i) ∧ ∀ i, gr B i ≤ N}
  zero_mem' := by simp
  add_mem' p q := ⟨by simp [p.1, q.1, mul_add], by
    filter_upwards [p.2, q.2] with N p q A B ne; exact (not_and_or.1 fun z => ne (by simp [z])).elim (p A B) (q A B)⟩
  smul_mem' c _ p := ⟨by simp [p.1, mul_left_comm], p.2.mono fun N h A B ne => h A B (right_ne_zero_of_mul ne)⟩

theorem nice_tensor {u : Lat O K a → ℂ} {w : Lat O K b → ℂ} (e : IsWhittakerEquivariant₂ ψ u) (f : IsWhittakerEquivariant₂ ψ w) (s : Tame u) (t : Tame w) : tensor u w ∈ nice O ψ a b :=
  ⟨fun y z A B => by rw [tensor, e, f, ψ.map_add_eq_mul, mul_mul_mul_comm, tensor], (s.and t).mono fun N h A B ne =>
    ⟨fun i => (h.1 A (left_ne_zero_of_mul ne) i).1, fun i => (h.2 B (right_ne_zero_of_mul ne) i).2⟩⟩

theorem exists_of_push {A B} (ne : push w A B ≠ 0) : ∃ L, (part L = A ∧ quot L = B) ∧ w (weyl a b K • L) ≠ 0 :=
  exists_ne_zero_of_finsum_mem_ne_zero (right_ne_zero_of_mul ne)

theorem nice_push (e : IsWhittakerEquivariant₂ ψ w) (t : Tame w) : push w ∈ nice O ψ a b := by
  refine ⟨fun y z A B => ?_, t.mono fun N h A B ne => ?_⟩
  · obtain ⟨u, p, q⟩ := weyl_levi y z
    rw [push, push, level_upper, level_upper, mul_left_comm, mul_finsum_mem _ (ψ _), ← finsum_comp_equiv (MulAction.toPerm (levi (upper y, upper z)))]
    simp [← mul_smul (weyl ..), p, mul_smul (upper u), e u, q]
  · obtain ⟨L, ⟨rfl, rfl⟩, z⟩ := exists_of_push ne
    exact ⟨fun i => (h _ z _).1.trans (le_gr_part i), fun i => (gr_quot_le i).trans (h _ z _).2⟩

variable [Finite (ResidueField O)]

theorem Tame.jac_push (t : Tame w) : jac₂ μ ν (push w) = jac w (join μ ν) := by
  classical
  obtain ⟨s, h⟩ := t.finset (join μ ν)
  rw [jac_eq s (by simp +contextual [h]) (by simp +contextual [h])]
  obtain ⟨s, rfl⟩ := (MulAction.toPerm (weyl a b K)).finsetCongr.surjective s
  replace h (L) : L ∈ s ↔ (low (part L) = μ ∧ low (quot L) = ν) ∧ w (weyl a b K • L) ≠ 0 := by simpa [low_weyl] using h (weyl a b K • L)
  have p : ∀ A ∈ s.image part, low A = μ := forall_mem_image.2 fun L m => ((h L).1 m).1.1
  have q : ∀ A ∈ s.image quot, low A = ν := forall_mem_image.2 fun L m => ((h L).1 m).1.2
  rw [jac₂_eq _ _ p q fun A B e f ne => ?_, Equiv.finsetCongr_apply, sum_map,
    ← sum_fiberwise_of_maps_to (s := s) fun L m => mk_mem_product (mem_image_of_mem part m) (mem_image_of_mem quot m), mul_sum, mul_sum]
  · refine sum_congr rfl fun ⟨A, B⟩ m => ?_
    obtain rfl := p A (mem_product.1 m).1
    obtain rfl := q B (mem_product.1 m).2
    rw [push, ← mul_assoc]
    congr 1
    · simp only [half, ← zpow_add₀ root_ne, height_join, sum_low]; congr 1; ring
    · exact finsum_cond_eq_sum_of_cond_iff _ (by simp +contextual [h])
  obtain ⟨L, ⟨rfl, rfl⟩, z⟩ := exists_of_push ne
  constructor <;> exact mem_image_of_mem _ ((h L).2 ⟨⟨e, f⟩, z⟩)

theorem eq_zero_of_jac (m : F ∈ nice O ψ a b) (z : ∀ μ ν, jac₂ μ ν F = 0) : F = 0 := funext₂ fun A₀ B₀ => by_contra fun ne => by
  obtain ⟨N, h⟩ := m.2.exists
  have d {A B} (ne : F A B ≠ 0) : F (Lat.diag O K (gr A)) (Lat.diag O K (gr B)) ≠ 0 := by
    obtain ⟨μ, y, rfl⟩ := exists_iwasawa A
    obtain ⟨ν, z, rfl⟩ := exists_iwasawa B
    rw [m.1] at ne; simpa using right_ne_zero_of_mul ne
  obtain ⟨⟨μ, ν⟩, ⟨ne, p, q⟩, max⟩ := Set.Finite.exists_maximalFor (fun p => (toLex p.1, toLex p.2))
    {p : _ × _ | F (Lat.diag O K p.1) (Lat.diag O K p.2) ≠ 0 ∧ ∑ i, p.1 i = -A₀.level ∧ ∑ i, p.2 i = -B₀.level}
    (((finite_sum (fun _ => -N) (-A₀.level)).prod (finite_sum (fun _ => -N) B₀.level).neg).subset fun p ⟨ne, e, f⟩ => by
      simpa [Pi.le_def, e, f] using h _ _ ne) ⟨(gr A₀, gr B₀), d ne, sum_gr _, sum_gr _⟩
  have := z μ ν
  rw [jac₂_eq {Lat.diag O K μ} {Lat.diag O K ν} (by simp) (by simp)] at this
  · exact ne (by simpa)
  rintro A B rfl rfl ne
  have le {n} (A : Lat O K n) : toLex (low A) ≤ toLex (gr A) := (le_total ..).elim id fun l => by rw [← eq_diag l]; simp
  have eq {n} {A : Lat O K n} (l : toLex (gr A) ≤ toLex (low A)) : A ∈ ({Lat.diag O K (low A)} : Finset _) := by rw [← eq_diag l]; simp
  exact (@max (gr A, gr B) ⟨d ne, by rw [← p, sum_gr, sum_low], by rw [← q, sum_gr, sum_low]⟩ ⟨le A, le B⟩).imp eq eq

end RamanujanBound.Change.Whittaker
