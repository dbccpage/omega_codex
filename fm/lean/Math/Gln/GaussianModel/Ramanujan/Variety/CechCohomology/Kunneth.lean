import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.KunnethShifting
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct Finset
variable {k : Type} [Field k] {X Y : Variety k} {M M' : X.Mod} {N N' : Y.Mod} {P P' : (X.prod Y).Mod} {i j n : ℕ} {g : X.G} {h : Y.G}

namespace Shift

theorem exists_part {ι : Type} [Fintype ι] (M : ι → X.Mod) (N : ι → Y.Mod) (P : (X.prod Y).Mod) (β : ∀ p, M p ⊗[k] N p →ₗ[k] P)
    (mem : ∀ p g h, ∀ m ∈ (M p).deg g, ∀ n ∈ (N p).deg h, β p (m ⊗ₜ n) ∈ P.deg (g, h))
    (b : Bijective fun x : ∀ p, M p ⊗[k] N p => ∑ p, β p (x p)) (g : X.G) (h : Y.G) :
    ∃ e : (∀ p, (M p).deg g ⊗[k] (N p).deg h) ≃ₗ[k] P.deg (g, h), ∀ x, (e x).1 = ∑ p, β p (mapIncl _ _ (x p)) := by
  let pr (p) := TensorProduct.map (((M p).proj g).codRestrict _ ((M p).proj_mem g)) (((N p).proj h).codRestrict _ ((N p).proj_mem h))
  have inv (p) : pr p ∘ₗ mapIncl _ _ = .id :=
    ext' fun m n => congrArg₂ (tmul k) (Subtype.ext ((M p).proj_of_mem m.2)) (Subtype.ext ((N p).proj_of_mem n.2))
  have key (p x) : β p (mapIncl _ _ (pr p x)) = P.proj (g, h) (β p x) := by
    induction x with
    | add x y e e' => simp only [map_add, e, e']
    | tmul m n =>
      induction m using (M p).induction with
      | add x y e e' => simp only [add_tmul, map_add, e, e']
      | mem g' m hm =>
        induction n using (N p).induction with
        | add x y e e' => simp only [tmul_add, map_add, e, e']
        | mem h' n hn =>
          change β p ((M p).proj g m ⊗ₜ (N p).proj h n) = _
          by_cases e : g' = g ∧ h' = h
          · obtain ⟨rfl, rfl⟩ := e
            rw [(M p).proj_of_mem hm, (N p).proj_of_mem hn, P.proj_of_mem (mem p _ _ m hm n hn)]
          · rw [P.proj_of_ne (g := (g, h)) (mem p _ _ m hm n hn) fun z => e (Prod.mk.inj z)]
            obtain e | e := not_and_or.1 e
            · rw [(M p).proj_of_ne hm e, zero_tmul, map_zero]
            · rw [(N p).proj_of_ne hn e, tmul_zero, map_zero]
  let u : (∀ p, (M p).deg g ⊗[k] (N p).deg h) →ₗ[k] P := ∑ p, β p ∘ₗ mapIncl _ _ ∘ₗ .proj p
  have hu (x) : u x = ∑ p, β p (mapIncl _ _ (x p)) := LinearMap.sum_apply ..
  have m (x) : u x ∈ P.deg (g, h) := hu x ▸ Submodule.sum_mem _ fun p _ => by
    rw [← show pr p (mapIncl _ _ (x p)) = x p from congr($(inv p) (x p)), key]; exact P.proj_mem ..
  refine ⟨.ofBijective (u.codRestrict _ m) ⟨fun x y e => funext fun p => LinearMap.injective_of_comp_eq_id _ _ (inv p) ?_, fun z => ?_⟩, hu⟩
  · exact congrFun (b.1 (a₁ := fun p => mapIncl _ _ (x p)) (a₂ := fun p => mapIncl _ _ (y p))
      ((hu x).symm.trans ((congrArg Subtype.val e).trans (hu y)))) p
  · obtain ⟨x, e⟩ := b.2 z
    refine ⟨fun p => pr p (x p), Subtype.ext ((hu _).trans ?_)⟩
    simp only [key, ← map_sum, e, P.proj_of_mem z.2]

theorem exists_pairs (T : ℕ → ℕ → Type) [∀ i j, Nonempty (T i j)] (s : Finset (ℕ × ℕ)) (x : ∀ p : s, T p.1.1 p.1.2) :
    ∃ y : ∀ i j, T i j, x = fun p : s => y p.1.1 p.1.2 :=
  ⟨fun i j => if e : (i, j) ∈ s then x ⟨_, e⟩ else Classical.arbitrary _, funext fun ⟨(i, j), e⟩ => by simp only [e, dite_true]⟩

theorem euler_eq_eval (p : Polynomial ℤ) (e : ∀ i, p.coeff i = M.h i g) : M.euler g = p.eval (-1) := by
  rw [Mod.euler, finsum_eq_sum_of_support_subset (s := p.support) _ fun i => by simp [e], Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, e, mul_comm]

variable (M g) in
theorem exists_poincare : ∃ p : Polynomial ℤ, ∀ i, p.coeff i = M.h i g := by
  obtain ⟨r, hr⟩ := X.exists_H_eq_zero
  refine ⟨∑ i ∈ range r, .monomial i (M.h i g : ℤ), fun i => ?_⟩
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_ite_eq', mem_range, ite_eq_left_iff, not_lt]
  intro le
  have := subsingleton_of_forall_eq 0 (hr M i le)
  rw [Mod.h, Module.finrank_zero_of_subsingleton]; rfl

variable (X Y) in
theorem charts : Map.Bil.Charts (X.fst Y) (X.snd Y) := fun _ ha _ hb =>
  Ideal.le_radical (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb))

end Shift

structure IsBox (M : X.Mod) (N : Y.Mod) (P : (X.prod Y).Mod) where
  equiv : M ⊗[k] N ≃ₗ[k] P
  smul_left (a : X.A) (m : M) (n : N) : equiv ((a • m) ⊗ₜ n) = (X.fst Y).ring a • equiv (m ⊗ₜ n)
  smul_right (b : Y.A) (m : M) (n : N) : equiv (m ⊗ₜ (b • n)) = (X.snd Y).ring b • equiv (m ⊗ₜ n)
  mem {g : X.G} {h : Y.G} {m : M} {n : N} : m ∈ M.deg g → n ∈ N.deg h → equiv (m ⊗ₜ n) ∈ P.deg (g, h)

namespace IsBox

variable (X Y) in
protected def O : IsBox X.O Y.O (X.prod Y).O where
  equiv := LinearEquiv.refl k (X.A ⊗[k] Y.A)
  smul_left a m n := show (a * m) ⊗ₜ[k] n = a ⊗ₜ[k] 1 * m ⊗ₜ[k] n by simp
  smul_right b m n := show m ⊗ₜ[k] (b * n) = 1 ⊗ₜ[k] b * m ⊗ₜ[k] n by simp
  mem a b := Submodule.apply_mem_map₂ (TensorProduct.mk k X.A Y.A) a b

variable (μ : IsBox M N P)

def ofIso (e : P ≅ P') : IsBox M N P' where
  equiv := μ.equiv ≪≫ₗ (Mod.equiv e).restrictScalars k
  smul_left a m n := (congrArg e.hom.hom (μ.smul_left a m n)).trans (e.hom.hom.map_smul ..)
  smul_right b m n := (congrArg e.hom.hom (μ.smul_right b m n)).trans (e.hom.hom.map_smul ..)
  mem a b := e.hom.map_mem (μ.mem a b)

def bil : Map.Bil (X.fst Y) (X.snd Y) M N P :=
  .mk₂'ₛₗ _ _ (fun m n => μ.equiv (m ⊗ₜ n)) (by simp [add_tmul]) μ.smul_left (by simp [tmul_add]) μ.smul_right

theorem bijective : Bijective μ.bil.tens := by
  convert μ.equiv.bijective using 1
  ext x
  induction x with
  | add x y e e' => simp only [map_add, e, e']
  | tmul m n => rfl

def cup (μ : IsBox M N P) (e : i + j = n) : X.H i M →ₗ[k] Y.H j N →ₗ[k] (X.prod Y).H n P :=
  .mk₂ k (Map.cup μ.bil e · ·) (fun _ _ _ => LinearMap.map_add₂ ..)
    (fun a c d => by rw [← algebraMap_smul X.A, LinearMap.map_smulₛₗ₂, Map.Linear.commutes]; exact algebraMap_smul ..) (fun _ => map_add _)
    fun a c d => by rw [← algebraMap_smul Y.A, map_smulₛₗ, Map.Linear.commutes]; exact algebraMap_smul ..

theorem cup_apply (e : i + j = n) (c : X.H i M) (d : Y.H j N) : μ.cup e c d = Map.cup μ.bil e c d := rfl

theorem cup_smul_left (e : i + j = n) (a : X.A) (c : X.H i M) (d : Y.H j N) : μ.cup e (a • c) d = (X.fst Y).ring a • μ.cup e c d :=
  (Map.cup μ.bil e).map_smulₛₗ₂ a c d

theorem cup_smul_right (e : i + j = n) (b : Y.A) (c : X.H i M) (d : Y.H j N) : μ.cup e c (b • d) = (X.snd Y).ring b • μ.cup e c d :=
  (Map.cup μ.bil e c).map_smulₛₗ b d

theorem cup_toH_toH (m : M) (n : N) : μ.cup (zero_add 0) (X.toH M m) (Y.toH N n) = (X.prod Y).toH P (μ.equiv (m ⊗ₜ n)) :=
  (Map.cup_toH μ.bil _ n).trans (Map.mapH_toH ..)

theorem cup_mem (e : i + j = n) {c : X.H i M} {d : Y.H j N} (hc : c ∈ (M.H i).deg g) (hd : d ∈ (N.H j).deg h) :
    μ.cup e c d ∈ (P.H n).deg (g, h) := by
  have : ∀ g h, (X.fst Y).deg g + (X.snd Y).deg h = (g, h) := fun g h => Prod.ext (add_zero g) (zero_add h)
  rw [← this]
  exact Map.cup_mem μ.bil (fun _ _ hm _ _ hn => by rw [this]; exact μ.mem hm hn) e hc hd

theorem cup_natural (μ' : IsBox M' N' P') (u : M →ₗ[X.A] M') (v : N →ₗ[Y.A] N') (w : P →ₗ[(X.prod Y).A] P')
    (hw : ∀ m n, w (μ.equiv (m ⊗ₜ n)) = μ'.equiv (u m ⊗ₜ v n)) (e : i + j = n) (c : X.H i M) (d : Y.H j N) :
    (X.prod Y).mapH n w (μ.cup e c d) = μ'.cup e (X.mapH i u c) (Y.mapH j v d) :=
  (Map.cup_natural μ.bil μ'.bil u v w (fun m n => (hw m n).symm) e c d).symm

theorem term_eq (e : i + j = n) (x) : μ.bil.term n i j x = lift (μ.cup e) x := by
  rw [Map.Bil.term_eq e]
  induction x with
  | add x y e e' => simp only [map_add, e, e']
  | tmul m n => rfl

theorem total_eq (x) : μ.bil.total n x = ∑ p : antidiagonal n, lift (μ.cup (mem_antidiagonal.1 p.2)) (x p.1.1 p.1.2) := by
  rw [Map.Bil.total_apply, ← sum_coe_sort]
  exact sum_congr rfl fun p _ => μ.term_eq _ _

theorem cup_bijective (n : ℕ) : Bijective fun x : ∀ p : antidiagonal n, X.H p.1.1 M ⊗[k] Y.H p.1.2 N =>
    ∑ p, lift (μ.cup (mem_antidiagonal.1 p.2)) (x p) := by
  have ex := Shift.exists_pairs (fun i j => X.H i M ⊗[k] Y.H j N) (antidiagonal n)
  refine ⟨fun x y e => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := ex x
    obtain ⟨y, rfl⟩ := ex y
    exact funext fun p => sub_eq_zero.1 <| Map.Bil.total_inj (Shift.charts X Y) μ.bijective n (x - y)
      (by rwa [map_sub, sub_eq_zero, total_eq, total_eq]) _ _ (mem_antidiagonal.1 p.2)
  · obtain ⟨x, rfl⟩ := Map.Bil.total_surj (Shift.charts X Y) μ.bijective n z
    exact ⟨fun p => x p.1.1 p.1.2, (μ.total_eq x).symm⟩

theorem exists_kunneth (n : ℕ) (g : X.G) (h : Y.G) :
    ∃ e : (∀ p : antidiagonal n, (M.H p.1.1).deg g ⊗[k] (N.H p.1.2).deg h) ≃ₗ[k] (P.H n).deg (g, h),
      ∀ x, (e x).1 = ∑ p, lift (μ.cup (mem_antidiagonal.1 p.2)) (mapIncl _ _ (x p)) :=
  Shift.exists_part (fun p : antidiagonal n => M.H p.1.1) (fun p => N.H p.1.2) (P.H n) _
    (fun p _ _ _ hc _ hd => μ.cup_mem (mem_antidiagonal.1 p.2) hc hd) (μ.cup_bijective n) g h

def kunneth (μ : IsBox M N P) (n : ℕ) (g : X.G) (h : Y.G) :
    (∀ p : antidiagonal n, (M.H p.1.1).deg g ⊗[k] (N.H p.1.2).deg h) ≃ₗ[k] (P.H n).deg (g, h) := (μ.exists_kunneth n g h).choose

theorem kunneth_single (p : antidiagonal n) (c : (M.H p.1.1).deg g) (d : (N.H p.1.2).deg h) :
    (μ.kunneth n g h (Pi.single p (c ⊗ₜ d))).1 = μ.cup (mem_antidiagonal.1 p.2) c d := by
  refine ((μ.exists_kunneth n g h).choose_spec _).trans ?_
  rw [Fintype.sum_eq_single p fun q ne => by rw [Pi.single_eq_of_ne ne, map_zero, map_zero], Pi.single_eq_same]; rfl

theorem cup_zero_bijective : Bijective (lift (μ.cup (zero_add 0))) := by
  have e (x) : lift (μ.cup (zero_add 0)) x = μ.bil.total 0 (Pi.single 0 (Pi.single 0 x)) := by
    rw [Map.Bil.total_apply, Nat.antidiagonal_zero, sum_singleton, μ.term_eq (zero_add 0)]
    simp only [Pi.single_eq_same]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x z => ?_, fun z => ?_⟩
  · simpa only [Pi.single_eq_same] using Map.Bil.total_inj (Shift.charts X Y) μ.bijective 0 _ ((e x).symm.trans z) 0 0 rfl
  · obtain ⟨x, rfl⟩ := Map.Bil.total_surj (Shift.charts X Y) μ.bijective 0 z
    exact ⟨x 0 0, by rw [Map.Bil.total_apply, Nat.antidiagonal_zero, sum_singleton, μ.term_eq (zero_add 0)]⟩

def sections (μ : IsBox M N P) : IsBox (M.H 0) (N.H 0) (P.H 0) where
  equiv := .ofBijective _ μ.cup_zero_bijective
  smul_left := μ.cup_smul_left (zero_add 0)
  smul_right := μ.cup_smul_right (zero_add 0)
  mem := μ.cup_mem (zero_add 0)

theorem sections_tmul (c : X.H 0 M) (d : Y.H 0 N) : μ.sections.equiv (c ⊗ₜ d) = μ.cup (zero_add 0) c d := rfl

theorem exists_part (g : X.G) (h : Y.G) : ∃ e : M.deg g ⊗[k] N.deg h ≃ₗ[k] P.deg (g, h), ∀ m n, (e (m ⊗ₜ n)).1 = μ.equiv (m.1 ⊗ₜ n.1) := by
  obtain ⟨e, he⟩ := Shift.exists_part (fun _ : Unit => M) (fun _ => N) P (fun _ => μ.equiv) (fun _ _ _ _ hm _ hn => μ.mem hm hn)
    (by simp only [Fintype.sum_unique]; exact μ.equiv.bijective.comp (Equiv.funUnique Unit _).bijective) g h
  exact ⟨(LinearEquiv.funUnique Unit k _).symm.trans e, fun m n => (he _).trans (by rw [Fintype.sum_unique]; rfl)⟩

def part (μ : IsBox M N P) (g : X.G) (h : Y.G) : M.deg g ⊗[k] N.deg h ≃ₗ[k] P.deg (g, h) := (μ.exists_part g h).choose

@[simp] theorem part_tmul (m : M.deg g) (n : N.deg h) : (μ.part g h (m ⊗ₜ n)).1 = μ.equiv (m.1 ⊗ₜ n.1) := (μ.exists_part g h).choose_spec m n

include μ

theorem H_eq_bot : (P.H n).deg (g, h) = ⊥ ↔ ∀ i j, i + j = n → (M.H i).deg g = ⊥ ∨ (N.H j).deg h = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot]
  refine Iff.trans (b := ∀ p : antidiagonal n, Subsingleton ((M.H p.1.1).deg g ⊗[k] (N.H p.1.2).deg h))
    ((μ.kunneth n g h).symm.toEquiv.subsingleton_congr.trans ⟨fun _ p => 
      (surjective_eval (β := fun p : antidiagonal n => (M.H p.1.1).deg g ⊗[k] (N.H p.1.2).deg h) p).subsingleton, fun _ => inferInstance⟩) ?_
  simp only [← rank_zero_iff (R := k), rank_tensorProduct', mul_eq_zero, Subtype.forall, Prod.forall, HasAntidiagonal.mem_antidiagonal]

theorem good (hM : M.Good g) (hN : N.Good h) : P.Good (g, h) := by
  refine Mod.good_iff_part.2 ⟨?_, fun n => μ.H_eq_bot.2 ?_⟩
  · let e := TensorProduct.congr (.ofBijective _ (Mod.good_iff_part.1 hM).1) (.ofBijective _ (Mod.good_iff_part.1 hN).1) ≪≫ₗ μ.sections.part g h
    have : P.toH.part (g, h) ∘ₗ (μ.part g h).toLinearMap = e.toLinearMap := ext' fun m n => Subtype.ext <|
      (congrArg ((X.prod Y).toH P) (μ.part_tmul m n)).trans ((μ.sections.part_tmul (M.toH.part g m) (N.toH.part h n)).trans (μ.cup_toH_toH m n)).symm
    exact (Bijective.of_comp_iff _ (μ.part g h).bijective).1 (congr(Bijective $this).mpr e.bijective)
  · rintro (_ | i) (_ | j) e
    exacts [by omega, .inr (hN.higher j), .inl (hM.higher i), .inl (hM.higher i)]

theorem h_eq (hM : ∀ i, Module.Finite k ((M.H i).deg g)) (hN : ∀ j, Module.Finite k ((N.H j).deg h)) (n : ℕ) :
    P.h n (g, h) = ∑ p ∈ antidiagonal n, M.h p.1 g * N.h p.2 h := by
  refine (μ.kunneth n g h).symm.finrank_eq.trans ?_
  rw [Module.finrank_pi_fintype, ← sum_coe_sort (antidiagonal n)]
  exact sum_congr rfl fun _ _ => Module.finrank_tensorProduct

theorem euler (hM : ∀ i, Module.Finite k ((M.H i).deg g)) (hN : ∀ j, Module.Finite k ((N.H j).deg h)) :
    P.euler (g, h) = M.euler g * N.euler h := by
  obtain ⟨p, hp⟩ := Shift.exists_poincare M g
  obtain ⟨q, hq⟩ := Shift.exists_poincare N h
  rw [Shift.euler_eq_eval p hp, Shift.euler_eq_eval q hq, ← Polynomial.eval_mul]
  exact Shift.euler_eq_eval _ fun n => by simp [μ.h_eq hM hN, Polynomial.coeff_mul, hp, hq]

end IsBox
end RamanujanBound.Variety
