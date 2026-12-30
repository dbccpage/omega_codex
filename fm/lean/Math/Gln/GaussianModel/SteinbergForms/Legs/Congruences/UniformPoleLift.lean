import Gln.GaussianModel.SteinbergForms.Legs.Congruences.BoundedPoles
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.NewtonIteration

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries IsLocalRing Filter
open Tower (red red_apply)

variable {α ι R : Type} [CommRing R] {vol vol' c L : ℕ} {π : R} {σ : R →+* R}

local notation "S" => α → MvPowerSeries ι R
local notation "ϖ" => algebraMap R (α → MvPowerSeries ι R) π

theorem C_dvd_iff {f : MvPowerSeries ι R} : C π ∣ f ↔ ∀ d, π ∣ coeff d f :=
  ⟨fun ⟨_, e⟩ => by simp [e], fun h => by choose g e using h; exact ⟨g, ext fun d => (e d).trans (coeff_C_mul d g π).symm⟩⟩

theorem dvd_iff_map [IsLocalRing R] (m : maximalIdeal R = .span {π}) {f : MvPowerSeries ι R} : C π ∣ f ↔ f.map (residue R) = 0 := by
  simp only [C_dvd_iff, MvPowerSeries.ext_iff, coeff_map, map_zero, residue_eq_zero_iff, m, Ideal.mem_span_singleton]

theorem dvd_iff_red [IsLocalRing R] (m : maximalIdeal R = .span {π}) {f : S} : ϖ ∣ f ↔ ∀ a, red a f = 0 :=
  pi_dvd_iff.trans (forall_congr' fun _ => dvd_iff_map m)

theorem dvd_sub_iff [IsLocalRing R] (m : maximalIdeal R = .span {π}) {f g : S} : ϖ ∣ f - g ↔ ∀ a, red a f = red a g := by
  simp only [dvd_iff_red m, map_sub, sub_eq_zero]

theorem map_mem_pow (θ : (S) →+* S) {A : Submodule R S} {B : Submodule ℤ S} (h : ∀ f ∈ A, θ f ∈ B) {n : ℕ} (p : 0 < n) : ∀ f ∈ A ^ n, θ f ∈ B ^ n := by
  induction n, p using Nat.le_induction with
  | base => simpa using h
  | succ n _ ih =>
    exact fun f m => Submodule.mul_induction_on m (fun x a y b => map_mul θ x y ▸ Submodule.mul_mem_mul (ih x a) (h y b)) fun x y a b => map_add θ x y ▸ add_mem a b

variable [Fintype ι]

def twist (σ : R →+* R) (χ : α → Germ ι ι R) : (S) →+* S :=
  RingHom.pi fun a => ((χ a).pull.toRingHom.comp (map σ)).comp (Pi.evalRingHom _ a)

variable {χ : α → Germ ι ι R} {ψ : Germ ι ι R}

theorem twist_apply (f : S) (a) : twist σ χ f a = (χ a).pull ((f a).map σ) := rfl

theorem twist_algebraMap (r : R) : twist σ χ (algebraMap R S r) = algebraMap R S (σ r) := by ext1; simp [twist_apply, MvPowerSeries.algebraMap_apply]
theorem twist_smul (r : R) (f : S) : twist σ χ (r • f) = σ r • twist σ χ f := by simp only [Algebra.smul_def, map_mul, twist_algebraMap]

namespace Tower
variable (Y : Tower α ι R vol) (Z : Tower α ι R vol')

abbrev G (j : ℕ) : Submodule ℤ S := (Y.T j).restrictScalars ℤ

theorem pow_le {U : Submodule ℤ S} (h : U ≤ Y.G c) : ∀ n : ℕ, U ^ n ≤ Y.G (n * c)
  | 0 => Submodule.one_le.2 (Y.one _)
  | n + 1 => Submodule.mul_le.2 fun _ a _ b => add_one_mul n c ▸ Y.mul (pow_le h n a) (h b)

variable [IsLocalRing R] (max : maximalIdeal R = .span {π}) (gen : ∀ j, Y.T j ≤ Y.T 1 ^ 2 ^ j) {y : α → Germ ι ι R} (my : ∀ i, funs y i ∈ Y.T c)
  (dy : ∀ a i, y a i - X i ∈ deep ι R 2)
include max gen my dy

theorem exists_germs [Fintype α] (reg : ∀ f ∈ Y.T 1, ∃ g ∈ Z.T 1, ϖ ∣ twist σ (fun _ => ψ) f - g) :
    ∃ χ : α → Germ ι ι R, (∀ a, (χ a).map (residue R) = ψ.map (residue R)) ∧ ∀ i, twist σ χ (funs y i) ∈ Z.T (2 ^ c + Fintype.card α) := by
  classical
  have H (i) : ∃ g ∈ Z.T (2 ^ c + Fintype.card α), (∀ a, constantCoeff (g a) = 0) ∧ ϖ ∣ g - twist σ (fun _ => ψ) (funs y i) := by
    obtain ⟨g, a, _, b, e⟩ := Submodule.mem_sup.1 (pow_le_mod le_rfl _ (map_mem_pow (twist σ fun _ => ψ) (B := Z.G 1 ⊔ mults ϖ 1)
      (fun f m => let ⟨g, a, b⟩ := reg f m; Submodule.mem_sup.2 ⟨g, a, _, mem_mults.2 ((pow_one _).dvd.trans b), add_sub_cancel ..⟩) (Nat.two_pow_pos c) _ (gen c (my i))))
    obtain ⟨h, rfl⟩ := mem_mults.1 b
    obtain ⟨E, m, k⟩ := Z.exists_values fun a => constantCoeff (h a)
    refine ⟨g + π • E, add_mem (Z.up (Z.pow_le le_rfl _ a) (by omega)) (Submodule.smul_mem _ _ (Z.up m le_add_self)), fun a => ?_, E - h, ?_⟩
    · simpa [k, twist_apply, funs, MvPowerSeries.algebraMap_apply] using congr(constantCoeff ($e a))
    · rw [← e, Algebra.smul_def]; ring
  choose g m z d using H
  have u (a) : IsUnit (jacobian ((y a).map σ)) := by simp [jacobian_eq_one (dy a)]
  have H (a) : ∃ χ : Germ ι ι R, ((y a).map σ).comp χ = ⟨(g · a), (z · a)⟩ := ⟨((y a).map σ).inv.comp ⟨(g · a), (z · a)⟩, by rw [← Germ.comp_assoc, Germ.comp_inv (u a), Germ.id_comp]⟩
  choose χ e using H
  refine ⟨χ, fun a => Germ.comp_cancel (z := ((y a).map σ).map (residue R)) (by simp [jacobian_eq_one (dy a)]) ?_, fun i => ?_⟩
  · rw [← Germ.map_comp, ← Germ.map_comp, e]
    exact Germ.ext fun i => (dvd_sub_iff max).1 (d i) a
  · exact (funext fun a => congr($(e a) i) : twist σ χ (funs y i) = g i) ▸ m i

theorem exists_equation (s : α) (c0 : 0 < c) (l : vol * ((Fintype.card ι + 1) * c) ^ Fintype.card ι < L) (ch : (L.factorial : ResidueField R) ≠ 0)
    (fix : σ π = π) (mz : ∀ i, twist σ χ (funs y i) ∈ Z.T c) {e} (he : e = Fintype.card ι * L * c + L * c) {U N : Submodule ℤ S} (u : Z.G e ≤ U)
    (n : ∀ f ∈ Y.T 1, twist σ χ f ∈ (U ⊔ N) ^ 2) {f x} (mf : f ∈ Y.T 1) (mx : x ∈ Z.T 1) (d : ϖ ∣ twist σ χ f - x) (mn : twist σ χ f - x ∈ N) :
    ∃ Δ ∈ Z.T e, ∃ D ∈ Y.T e, red s D ≠ 0 ∧ ϖ ∣ twist σ χ D - Δ ∧ Δ * (twist σ χ f - x) ∈ (U ⊔ N) ^ (2 * 2 ^ e + (L + 1)) * (ℤ ∙ ϖ ⊔ N * N) := by
  obtain ⟨P, deg, co, z, ne⟩ := Y.exists_separable my (dy s) (Y.up mf c0) c0 l ch
  set Q := P.map (MvPolynomial.aeval (R := R) (funs y)).toRingHom
  have dq : Q.natDegree ≤ L := Polynomial.natDegree_map_le.trans deg
  have cq (j) : Q.coeff j ∈ Y.T (Fintype.card ι * L * c) := by rw [Polynomial.coeff_map]; exact Y.aeval_mem my (co j)
  set Q' := Q.map (twist σ χ) with hQ
  have dq' : Q'.natDegree ≤ L := Polynomial.natDegree_map_le.trans dq
  have cq' (j) : Q'.coeff j ∈ Z.T (Fintype.card ι * L * c) := by
    convert Z.aeval_mem mz ((MvPolynomial.totalDegree_le_of_support_subset (MvPolynomial.support_map_subset σ _)).trans (co j))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    change twist σ χ (MvPolynomial.aeval _ _) = _
    induction P.coeff j using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.aeval_C, MvPolynomial.map_C, twist_algebraMap]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => simp only [map_mul, a, MvPolynomial.aeval_X, MvPolynomial.map_X]
  have ev (Q : Polynomial S) : (Q.map (twist σ χ)).eval (twist σ χ f) = twist σ χ (Q.eval f) := by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  obtain ⟨G, mG, eG⟩ := Y.sat (he ▸ Y.eval_mem cq dq (Y.up mf c0) : Q.eval f ∈ Y.T e) π s ((dvd_iff_map max).2 z)
  have ez : Q'.eval (twist σ χ f) = ϖ * twist σ χ G := by rw [ev, eG, twist_smul, fix, Algebra.smul_def]
  obtain ⟨G', mG', eG'⟩ := Z.sat (he ▸ Z.eval_mem cq' dq' (Z.up mx c0) : Q'.eval x ∈ Z.T e) π s
    (pi_dvd_iff.1 ((dvd_sub_right ⟨_, ez⟩).1 (d.trans (Q'.sub_dvd_eval_sub _ x))) s)
  have o : 1 ∈ U ⊔ N := Submodule.mem_sup_left (u (Z.one _))
  have ux : x ∈ U := u (Z.up mx (by have := l.pos; rw [he]; exact Nat.add_pos_right _ (Nat.mul_pos this c0)))
  obtain ⟨w, mw, ew⟩ := taylor_mem (z := twist σ χ f) o (Submodule.mem_sup_left ux) (Submodule.mem_sup.2 ⟨x, ux, _, mn, add_sub_cancel ..⟩)
    (fun j => Submodule.mem_sup_left (u (Z.up (cq' j) (by omega)))) dq'
  have up {a} (h : a ≤ 2 * 2 ^ e + (L + 1)) : (U ⊔ N) ^ a ≤ (U ⊔ N) ^ (2 * 2 ^ e + (L + 1)) := pow_le_pow_right' (a := U ⊔ N) (Submodule.one_le.2 o) h
  refine ⟨Q'.derivative.eval x, he ▸ Z.derivative_mem cq' dq' (Z.up mx c0), _, he ▸ Y.derivative_mem cq dq (Y.up mf c0), ne, ?_, ?_⟩
  · rw [← ev, ← Polynomial.derivative_map]; exact d.trans (Polynomial.sub_dvd_eval_sub ..)
  rw [show Q'.derivative.eval x * (twist σ χ f - x) = (twist σ χ G - G') * ϖ - w * ((twist σ χ f - x) * (twist σ χ f - x)) by
    rw [← ew, ez, eG', Algebra.smul_def]; ring]
  refine sub_mem (Submodule.mul_mem_mul (sub_mem (up le_self_add ?_) (up (a := 1) (by omega) ?_)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    (Submodule.mul_mem_mul (up le_add_self mw) (Submodule.mem_sup_right (Submodule.mul_mem_mul mn mn)))
  · rw [pow_mul]; exact map_mem_pow _ n (Nat.two_pow_pos e) _ (gen e mG)
  · rw [pow_one]; exact Submodule.mem_sup_left (u mG')

end Tower

variable (α ι) in
theorem exists_lift [Finite α] [Nonempty α] (vol : ℕ) : ∃ C : ℕ, ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {π : R} {vol'} (Y : Tower α ι R vol)
    (Z : Tower α ι R vol') {σ : R →+* R} {ψ : Germ ι ι R}, π ≠ 0 → maximalIdeal R = .span {π} → (C.factorial : ResidueField R) ≠ 0 → σ π = π →
    (∀ f : MvPowerSeries ι R, (ψ.pull (f.map σ)).map (residue R) = 0 → f.map (residue R) = 0) →
    (∀ j, Y.T j ≤ Y.T 1 ^ 2 ^ j) → (∀ f ∈ Y.T 1, ∃ g ∈ Z.T 1, ∀ a, red a (twist σ (fun _ => ψ) f) = red a g) →
    ∃ (χ : α → Germ ι ι R) (Δ D : α → MvPowerSeries ι R), (∀ a, (χ a).map (residue R) = ψ.map (residue R)) ∧
      (∀ a, red a (twist σ χ D) = red a Δ) ∧ (∀ a, (red a D).order < C) ∧
      ∀ T' ≤ Y.G 1, T'.FG → ∃ T ≤ Z.G 1, ∃ U ≤ Z.G C, T.FG ∧ U.FG ∧
        ∀ m k : ℕ, ∀ f ∈ T' ^ m, ∃ g ∈ T ^ m * U ^ k, algebraMap R (α → MvPowerSeries ι R) π ^ k ∣ Δ ^ k * twist σ χ f - g := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨s⟩ := ‹Nonempty α›
  obtain ⟨c, c1, c2⟩ := exists_ge_ge (2 * Fintype.card α + 1) (2 ^ (2 * Fintype.card α + 1) + Fintype.card α)
  obtain ⟨L, l⟩ := exists_gt (vol * ((Fintype.card ι + 1) * c) ^ Fintype.card ι)
  obtain ⟨e, he⟩ : ∃ e, e = Fintype.card ι * L * c + L * c := ⟨_, rfl⟩
  obtain ⟨L', l'⟩ := exists_gt (vol * ((Fintype.card ι + 1) * e) ^ Fintype.card ι)
  obtain ⟨E, e1, e2⟩ := exists_ge_ge e (vol * e)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * 2 ^ e + (L + 1) := ⟨_, rfl⟩
  have ce : c ≤ e := he ▸ le_add_left (Nat.le_mul_of_pos_left _ l.pos)
  refine ⟨L + (2 * (n + 1) + 3) * (vol * (Fintype.card ι * L')) + (2 * (n + 1) + 3) * (2 * E) + 1, @fun R _ _ _ π _ Y Z σ ψ ne max ch fix inj gen reg => ?_⟩
  obtain ⟨y, my, dy⟩ := Y.exists_coords
  obtain ⟨χ, eχ, mz⟩ := Y.exists_germs Z max gen my dy (by simpa only [dvd_sub_iff max] using reg)
  replace my (i) := Y.up (my i) c1
  obtain ⟨b, sp⟩ : ∃ b : Fin vol → _, Y.T 1 = .span R (Set.range b) := by have := Y.dim one_pos; rwa [one_pow, mul_one] at this
  have mb (i) : b i ∈ Y.T 1 := sp ▸ Submodule.subset_span ⟨i, rfl⟩
  choose x mx d using fun i => reg _ (mb i)
  let η (i) := twist σ χ (b i) - x i
  replace d (i) : algebraMap R _ π ∣ η i := (dvd_sub_iff max).2 fun a => by simpa only [red_apply, twist_apply, Germ.map_pull, eχ] using d i a
  have one (f) (m : f ∈ Y.T 1) : ∃ g ∈ Z.T 1, ∃ r : Fin vol → R, twist σ χ f = g + ∑ i, r i • η i := by
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (sp ▸ m)
    exact ⟨∑ i, σ (r i) • x i, sum_mem fun i _ => Submodule.smul_mem _ _ (mx i), σ ∘ r, by simp [η, twist_smul, smul_sub]⟩
  choose Δ mΔ D mD nD dD key using fun i => Y.exists_equation Z max gen my dy s (by omega) l
    (ne_zero_of_dvd_ne_zero ch (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega)))) fix (fun i => Z.up (mz i) c2) he (U := Z.G E)
    (N := .span ℤ (Set.range η)) (fun _ m => Z.up m e1) (fun f m => by
      obtain ⟨g, a, r, k⟩ := one f m
      rw [k, sq, ← mul_one g]
      exact add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Z.up a (by omega))) (Submodule.mem_sup_left (Z.one _))) (sum_mem fun i _ =>
        smul_one_mul (r i) (η i) ▸ Submodule.mul_mem_mul (Submodule.mem_sup_left ((Z.T E).smul_mem _ (Z.one _))) (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))))
    (mb i) (mx i) (d i) (Submodule.subset_span ⟨i, rfl⟩)
  have nD (i a) : red a (D i) ≠ 0 := fun k => let ⟨g, _, k⟩ := Y.sat (mD i) π a ((dvd_iff_map max).2 k)
    nD i ((dvd_iff_red max).1 ⟨g, k.trans (Algebra.smul_def ..)⟩ s)
  simp only [dvd_sub_iff max] at dD
  refine ⟨χ, (∏ i, Δ i) ^ (2 * (n + 1) + 3), (∏ i, D i) ^ (2 * (n + 1) + 3), eχ, fun a => by simp only [map_pow, map_prod, dD], fun a => ?_, ?_⟩
  · have : (red a (∏ i, D i)).order ≤ (vol * (Fintype.card ι * L') : ℕ) := by
      rw [map_prod, order_prod]
      simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ => Y.order_le (fun i => Y.up (my i) ce) (dy a) (mD i) (by omega) l' (nD i a)
    rw [map_pow, ← Fin.prod_const, order_prod]
    refine (Finset.sum_le_card_nsmul _ _ _ fun _ _ => this).trans_lt ?_
    rw [Finset.card_fin, nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_lt]; omega
  rintro _ le ⟨t, rfl⟩
  choose g mg r er using fun f : t => one f (le (Submodule.subset_span f.2))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin vol ⊕ t → Fin vol → R, ρ = Sum.elim (Pi.single · 1) r := ⟨_, rfl⟩
  let N := Submodule.span ℤ (Set.range fun j => ∑ i, ρ j i • η i)
  have lN : .span ℤ (Set.range η) ≤ N := Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨.inl i, by simp [hρ, Pi.single_apply]⟩)
  have mp (u : Finset (Fin vol)) : ∏ i ∈ u, Δ i ∈ Z.T E := Z.up (Z.prod u mΔ) (le_trans (by simpa using Nat.mul_le_mul_right e (card_finset_fin_le u)) e2)
  have H (j) : (∏ i, Δ i) * ∑ i, ρ j i • η i ∈ (Z.G E ⊔ N) ^ (n + 1) * (ℤ ∙ algebraMap R _ π ⊔ N * N) := by
    rw [Finset.mul_sum, pow_succ' (Z.G E ⊔ N), mul_assoc]
    refine sum_mem fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul_comm, mul_assoc, ← smul_mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left ((Z.T E).smul_mem _ (mp _)))
      (mul_le_mul' (pow_le_pow_left' (sup_le_sup_left lN _) n) (sup_le_sup_left (mul_le_mul' lN lN) _) (hn ▸ key i))
  have re : Reach atTop (fun u : Finset (α → MvPowerSeries ι R) => .span ℤ (↑u ∩ Z.G E)) (Z.G E) := fun f m =>
    (eventually_ge_atTop {f}).mono fun u h => Submodule.subset_span ⟨h (by simp), m⟩
  obtain ⟨u, o, p, δ, H⟩ := ((re _ (Z.one _)).and ((re (algebraMap R _ π) (Algebra.algebraMap_eq_smul_one (A := α → MvPowerSeries ι R) π ▸ (Z.T E).smul_mem _ (Z.one _))).and
    ((re _ (mp .univ)).and (eventually_all.2 fun j => ((re.sup .const).pow _).mul .const _ (H j))))).exists
  refine ⟨.span ℤ (insert 1 (Set.range g)), Submodule.span_le.2 (Set.insert_subset (Z.one _) (Set.range_subset_iff.2 mg)), _,
    fun _ m => Z.up (Z.pow_le (Z.pow_le (Submodule.span_le.2 (Set.inter_subset_right (s := ↑u))) 2 (c := E)) (2 * (n + 1) + 3) m) (by omega),
    Submodule.fg_span (Set.toFinite _), ((Submodule.fg_span (Set.toFinite _)).pow _).pow _, fun m k f mf => ?_⟩
  rw [sq (M := Submodule ℤ (α → MvPowerSeries ι R))]
  refine newton (N := N) o (Submodule.subset_span (.inl rfl)) p δ (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => mem_mults.2 ?_))
    (fun _ m => Submodule.span_induction (p := fun x _ => (∏ i, Δ i) * x ∈ _) (by rintro _ ⟨j, rfl⟩; exact H j) (by simp)
      (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b) (fun _ _ _ a => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a) m) (fun z h => pi_dvd_iff.2 fun a => ?_)
    (pow_le_pow_left' (Submodule.span_le.2 ?_) m (Submodule.map_pow _ (twist σ χ).toIntAlgHom m |>.trans (by rw [Submodule.map_span]) |>.le ⟨f, mf, rfl⟩))
  · rw [pow_one]; exact Finset.dvd_sum fun i _ => dvd_smul_of_dvd _ (d i)
  · have P : Prime (C π : MvPowerSeries ι R) := ⟨(map_ne_zero_iff _ C_injective).2 ne, by simp [isUnit_iff_dvd_one, dvd_iff_map max], by simp [dvd_iff_map max]⟩
    refine P.pow_dvd_of_dvd_mul_left k (a := (∏ i, Δ i) a) (fun z => ?_) (pi_dvd_iff.1 h a)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 ((map_prod (red a) Δ .univ).symm.trans ((dvd_iff_map max).1 z))
    exact nD i a (inj (D i a) (by simpa only [red_apply, twist_apply, Germ.map_pull, eχ] using (dD i a).trans z))
  · rintro _ ⟨f, m, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span (.inr ⟨⟨f, m⟩, rfl⟩), _, Submodule.subset_span ⟨.inr ⟨f, m⟩, by rw [hρ]; rfl⟩, (er ⟨f, m⟩).symm⟩

end SteinbergForms.Legs.Congr
