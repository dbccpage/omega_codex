import Gln.GaussianModel.Varieties.MarkedSpace.DivisionBySection
import Gln.GaussianModel.Varieties.Heart.Defs

noncomputable section
namespace GaussianVarieties.Marked
open GaussianCohomology Filter Topology GaussianFoundations.Laurent MulOpposite TensorProduct Heart Finset
open GaussianFoundations (Site)
open RamanujanBound (copyAlong)
open Fintype (card)
variable {S : Blocks} {F R J ι : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype ι]

theorem abs_solve_sub_le {U V V' : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {x : Marked R R J V}
    {y : Marked R R J V'} (A D : Submodule R U) [FinDim R A] (act : Rᵐᵒᵖ → U → U) (g : U →ₗ[R] V) (g' : U →ₗ[R] V') (i : Function.Injective g) (i' : Function.Injective g')
    (t : A.map g = x.top) (t' : A.map g' = y.top) (l : ∀ c v, x.act c (g v) = g (act c v)) (l' : ∀ c v, y.act c (g' v) = g' (act c v)) {s : Finset J}
    (stable : ∀ c, ∀ v ∈ A ⊓ D, act c v ∈ A ⊓ D) (h : ∀ j, ∀ v ∈ A ⊓ D, g v ∈ x.mark j ↔ g' v ∈ y.mark j) (w) : |rdim R (x.solve s w) - rdim R (y.solve s w)| ≤ exc A D := by
  have key {V : Type} [AddCommGroup V] [Module R V] {x : Marked R R J V} {g} (i : Function.Injective (g : U →ₗ[R] V)) (t : A.map g = x.top) :
      rdim R (x.solve s w) - rdim R ↥(A ⊓ (x.solve s w).comap g ⊓ D) ∈ Set.Icc 0 (exc A D) := by
    rw [show rdim R (x.solve s w) = rdim R ↥(A ⊓ (x.solve s w).comap g) by
      rw [← realDim_map_eq₂ (g := g) fun _ _ => (map_eq_zero_iff _ i).1, ← Submodule.map_inf_eq_map_inf_comap, t, inf_of_le_right (by exact inf_le_left)]]
    exact ⟨excess_nonneg₅, excess_mono₄ inf_le_left le_rfl⟩
  have a := key i t
  rw [show A ⊓ (x.solve s w).comap g ⊓ D = A ⊓ (y.solve s w).comap g' ⊓ D from Submodule.ext fun v => and_congr_left fun d => and_congr_right fun a => by
    simp [mem_solve, Option.forall, l, l', h _ _ (stable _ v ⟨a, d⟩), map_eq_zero_iff, i, i', t.le ⟨v, a, rfl⟩, t'.le ⟨v, a, rfl⟩]] at a
  have := key i' t'; grind

theorem exists_turn (r M : ℕ) : ∃ (z : Turn r) (Q : Matrix (Fin (r + 1) → Fin M) z.μ Qbar) (Q' : Matrix z.μ (Fin (r + 1) → Fin M) Qbar),
    card z.μ = M ^ (r + 1) ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
    ∀ (a b) (ν : _ → ℕ), (∀ j, (a j).1 + ν j = (b j).1) → Matrix.vecMul (Q a) (z.t (∏ j, .X j ^ ν j)) = Q b := by
  let kron : (Fin (r + 1) → Matrix (Fin M) (Fin M) Qbar) →* Matrix (Fin (r + 1) → Fin M) (Fin (r + 1) → Fin M) Qbar :=
    ⟨⟨fun A => .of fun a b => ∏ j, A j (a j) (b j), by ext; simp [Matrix.one_apply, prod_boole, funext_iff]⟩, fun _ _ => by ext; simp [Matrix.mul_apply, prod_univ_sum, prod_mul_distrib]⟩
  let B : Matrix (Fin M) (Fin M) Qbar := 1 + .of fun p q => if p.1 + 1 = q then 1 else 0
  obtain ⟨t, e⟩ := exists_poly Qbar (fun j => kron (Pi.mulSingle j B)) fun i j => (Pi.mulSingle_apply_commute (fun _ => B) i j).map kron
  let P : Matrix (Fin M) (Fin M) Qbar := .of fun p q => p.1.choose q
  obtain ⟨Q, hQ⟩ : IsUnit (kron fun _ => P) := (Pi.isUnit_iff.2 fun _ => P.isUnit_iff_isUnit_det.2 (by
    rw [P.det_of_isLowerTriangular fun p q l => by simp [P, Nat.choose_eq_zero_of_lt (show p.1 < q from l)]]; simp [P])).map kron
  let row (a : Fin (r + 1) → ℕ) (b : Fin (r + 1) → Fin M) : Qbar := ∏ j, ((a j).choose (b j) : Qbar)
  have step (a j) : Matrix.vecMul (row a) (t (.X j)) = row (a + Pi.single j 1) := funext fun b => by
    rw [e]
    refine .trans (by simp [Matrix.vecMul, dotProduct, row, kron, prod_univ_sum, prod_mul_distrib]) (prod_congr rfl fun k _ =>
      show ∑ p : Fin M, ((a k).choose p : Qbar) * (Pi.mulSingle j B : _ → Matrix _ _ _) k p (b k) = _ from ?_)
    obtain rfl | n := eq_or_ne k j
    · rcases b k with ⟨_ | q, l⟩
      · simp [B, Matrix.one_apply]
      · simp [B, Matrix.one_apply, mul_add, sum_add_distrib, Nat.choose_succ_succ', add_comm ((a k).choose q : Qbar), show ∀ p : Fin M, p.1 = q ↔ p = ⟨q, by omega⟩ by simp [Fin.ext_iff]]
    · simp [n, Matrix.one_apply]
  have steps (ν : Fin (r + 1) → ℕ) : ∀ a, Matrix.vecMul (row a) (t (∏ j, .X j ^ ν j)) = row (a + ν) := by
    induction ν using Pi.single_induction with
    | zero => simp
    | add _ _ p q => simp [pow_add, prod_mul_distrib, ← Matrix.vecMul_vecMul, p, q, add_assoc]
    | single j n =>
      simp only [Pi.single_apply, pow_ite, pow_zero, prod_ite_eq', mem_univ, ite_true, map_pow]
      induction n with | zero => simp | succ n p => simp [pow_succ, ← Matrix.vecMul_vecMul, p, step, Pi.single_add, add_assoc]
  refine ⟨⟨.of _, t, fun a => ∑ j, (a j).1, fun j (a b : Fin (r + 1) → Fin M) (n : (t (.X j) - 1) a b ≠ 0) => ?_⟩,
    Q.1, Q.2, by simp, Q.3, Q.4, fun a b ν h => by rw [hQ]; exact (steps ν (a · |>.1)).trans (congrArg row (funext h))⟩
  have tri (k p q) : q ≤ p → (Pi.mulSingle j B : _ → Matrix _ _ _) k p q = (1 : Matrix _ _ Qbar) p q := fun l => by
    by_cases h : k = j <;> simp [h, B]; omega
  replace n : (kron (Pi.mulSingle j B) - 1) a b ≠ 0 := e j ▸ n
  have ne : a ≠ b := by rintro rfl; simp [kron, tri] at n
  have le (k) : a k ≤ b k := not_lt.1 fun l => by simp [kron, ne, prod_eq_zero_iff] at n; simpa [tri _ _ _ l.le, l.ne'] using n k
  exact sum_lt_sum (fun k _ => le k) ((Function.ne_iff.1 ne).imp fun k n => ⟨mem_univ _, (le k).lt_of_ne n⟩)

def turn (r n : ℕ) : Turn r := (exists_turn r n.factorial).choose

theorem card_turn (r n : ℕ) : card (turn r n).μ = n.factorial ^ (r + 1) := let ⟨_, _, h, _⟩ := (exists_turn r n.factorial).choose_spec; h

@[elab_as_elim] theorem toric_induction {r e f} {p : Toric R r → Prop} (h : f ∈ (toric R r).deg e) (zero : p 0) (add : ∀ a b, p a → p b → p (a + b))
    (monomial : ∀ c (ν : Fin (r + 1) → ℕ), (∑ j, ν j : ℕ) = e → p (c ⊗ₜ ∏ j, .X j ^ ν j)) : p f := by
  obtain ⟨f, rfl⟩ := h
  induction f with
  | add _ _ a b => rw [map_add]; exact add _ _ a b
  | tmul c q =>
    obtain ⟨q, m⟩ := q
    simp only [LinearMap.baseChange_tmul, Submodule.subtype_apply]
    induction m using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => rwa [tmul_zero]
    | add _ _ _ _ a b => rw [tmul_add]; exact add _ _ a b
    | monomial d a w =>
      simpa [MvPolynomial.monomial_eq, MvPolynomial.C_mul', smul_tmul'] using monomial (a • c) d (by simp [← w, Finsupp.weight_apply, Finsupp.sum_fintype])

theorem exists_expansion {r e f} (h : f ∈ (toric R r).deg e) : ∃ c : (Fin (r + 1) → ℕ) → R, f = ∑ ν ∈ Nat.antidiagonalTuple (r + 1) e.toNat, c ν ⊗ₜ ∏ j, .X j ^ ν j :=
  toric_induction h ⟨0, by simp⟩ (fun _ _ ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, by simp [a, b, add_tmul, sum_add_distrib]⟩)
    fun c ν w => ⟨Pi.single ν c, by simp [Pi.single_apply, ite_tmul, Nat.mem_antidiagonalTuple, show ∑ j, ν j = e.toNat by omega]⟩

variable (z : Stage R S.width) (n : ℕ) {κ : Type}

abbrev pulled (f : Matrix ι κ (Toric R S.width)) : (ι × z.μ → R ⊗[Qbar] S.Ring) →ₗ[R] κ × z.μ → R ⊗[Qbar] S.Ring :=
  (Matrix.comp _ _ _ _ _ (f.map (z.pull n))).vecMulLinear.restrictScalars R

theorem pulled_apply (f : Matrix ι κ (Toric R S.width)) (v l) : pulled z n f v l = ∑ k, v k * z.pull n (f k.1 l.1) k.2 l.2 := rfl

theorem pull_monomial (c : R) (ν : _ → ℕ) : z.pull n (c ⊗ₜ ∏ j, .X j ^ ν j) = (z.t (∏ j, .X j ^ ν j)).map (· • z.κ c ⊗ₜ S.toric (S.units n) ν) := by
  obtain ⟨a, b⟩ := (z.exists_pull n).choose_spec
  let M : Submonoid (MvPolynomial (Fin (S.width + 1)) Qbar × S.Ring) := ⟨⟨{p | z.pull n (1 ⊗ₜ p.1) = (z.t p.1).map (· • 1 ⊗ₜ p.2)}, fun {p q} (a : _ = _) (b : _ = _) =>
    .trans (by simp [← map_mul]) ((congrArg₂ (· * ·) a b).trans (by ext : 1; simp [Matrix.mul_apply, sum_smul, smul_smul, mul_comm]))⟩,
    by simp [← Algebra.TensorProduct.one_def]⟩
  have : _ = _ := M.prod_mem (t := univ) fun j _ => M.pow_mem (x := (.X j, S.reduce (S.axes Qbar (S.units n) j))) ((b j).trans (by simp)) (ν j)
  simp only [Prod.fst_prod, Prod.snd_prod, Prod.pow_mk] at this
  refine .trans (by simp [← map_mul, Stage.pull]) ((congrArg₂ (· * ·) (a c) this).trans ?_)
  ext : 1; simp [Blocks.toric]

variable {z} in
theorem commute_pull {c : R} (h : ∀ b, Commute c (z.κ b)) (y : S.Ring) (f : R ⊗[Qbar] MvPolynomial (Fin (S.width + 1)) Qbar) (a b) :
    Commute (c ⊗ₜ[Qbar] y) (z.pull n f a b) := by
  induction f with
  | add _ _ x y => simpa using x.add_right y
  | tmul d f => induction f using MvPolynomial.induction_on' with
    | add _ _ x y => simpa [tmul_add] using x.add_right y
    | monomial ν t =>
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_mul', ← smul_tmul, Finsupp.prod_pow, pull_monomial]
      rw [Matrix.map_apply]; exact .smul_right (M := Qbar) (Commute.tmul (R := Qbar) (h _) (Commute.all y _)) _

variable {z} in
theorem pulled_mul {c : R} (h : ∀ b, Commute c (z.κ b)) (y : S.Ring) (f : Matrix ι κ _) (v : _ → _) : pulled z n f (v · * c ⊗ₜ y) = (pulled z n f v · * c ⊗ₜ y) :=
  funext fun _ => by simp only [pulled_apply, sum_mul, (commute_pull n h ..).right_comm]

theorem pulled_stable {c : R} (h : ∀ b, Commute c (z.κ b)) {f : Matrix ι κ _} {m v} : letI A := (Submodule.pi .univ fun _ => (S.marked R (S.units n)).mark m).comap (pulled z n f)
    v ∈ A → (v · * c ⊗ₜ 1) ∈ A := by
  simp only [Submodule.mem_comap, pulled_mul n h, Submodule.mem_pi, Blocks.marked_mark]; exact fun h k t => Blocks.mul_mem_baseChange _ (h k t)

def toricSpace (θ : R →+* R) (comm : ∀ a b, Commute (θ a) (z.κ b)) (d : ℤ) (m : J → S.Mark) {κ : J → Type} (f : ∀ j, Matrix ι (κ j) (Toric R S.width)) :
    Marked R R J (ι × z.μ → R ⊗[Qbar] S.Ring) :=
  letI x := ((S.lineSpace R (S.units n) fun i => d * (S.units n i : ℕ)).along θ).pi (ι × z.μ)
  ⟨x.act, x.top, fun j => (Submodule.pi .univ fun _ => (S.marked R (S.units n)).mark (m j)).comap (pulled z n (f j)), x.act_top, fun c _ _ => pulled_stable z n (comm c.unop)⟩

instance finDim_toric (θ comm d m) {κ : J → Type} (f : ∀ j, Matrix ι (κ j) _) : FinDim R (toricSpace z n θ comm d m f).top := finDim_pi fun _ => (S.sections _).baseChange R

abbrev Box (r N : ℕ) := Fin (r + 1) → Fin N

def Box.power {r N} (a : Box r N) (e : ℕ) : Fin (r + 1) → ℕ := (N - a ·) + Pi.single 0 (∑ j, (a j).1 - e)

variable [DecidableEq ι]

def toricBoxConditions (N : ℕ) (m : J → S.Mark) (deg : J → ℕ) {κ : J → Type} (c : ∀ j, ι → κ j → (Fin (S.width + 1) → ℕ) → R) : Option J → Conds S.Mark R (ι × Box S.width N)
  | none => .range fun p : (ι × Box _ N) × S.ι => (some (.divisor (S.exponents (p.1.2.power 0)) p.2), Pi.single p.1 1)
  | some j => .range fun p : κ j × Box _ N => (some ((m j).shift (S.exponents (p.2.power (deg j)))), fun a =>
      ∑ ν ∈ Nat.antidiagonalTuple _ (deg j), if ∀ i, (a.2 i).1 + ν i = p.2 i then c j a.1 p.1 ν else 0)

theorem pulled_box {τ : Type} [Fintype τ] {N e} {Q : Matrix (τ × Box S.width N) z.μ Qbar}
    (shift : ∀ (q a b) (ν : _ → ℕ), (∀ j, (a j).1 + ν j = (b j).1) → Matrix.vecMul (Q (q, a)) (z.t (∏ j, .X j ^ ν j)) = Q (q, b)) {f : ι → Toric R S.width} {c : ι → _ → R}
    (hc : ∀ k, f k = ∑ ν ∈ Nat.antidiagonalTuple _ e, c k ν ⊗ₜ ∏ j, .X j ^ ν j) (s : τ → ι × Box S.width N → R ⊗[Qbar] S.Ring) (good : ∀ q a, s q a ≠ 0 → ∀ j, a.2 j + e < N) :
    ∃ T : τ × Box _ N → R ⊗[Qbar] S.Ring, (∀ b, ∑ k : ι × z.μ, (∑ p, Q p k.2 • s p.1 (k.1, p.2)) * z.pull n (f k.1) k.2 b = ∑ p, Q p b • T p) ∧
      ∀ q b, T (q, b) * 1 ⊗ₜ S.toric (S.units n) (b.power e) = ∑ a, s q a * 1 ⊗ₜ S.toric (S.units n) (a.2.power 0) *
        z.κ (∑ ν ∈ Nat.antidiagonalTuple _ e, if ∀ i, (a.2 i).1 + ν i = b i then c a.1 ν else 0) ⊗ₜ 1 := by
  let Y (a : ι × Box S.width N) (b : Box S.width N) :=
    ∑ ν ∈ Nat.antidiagonalTuple _ e, if ∀ i, (a.2 i).1 + ν i = b i then z.κ (c a.1 ν) ⊗ₜ[Qbar] S.toric (S.units n) ν else 0
  refine ⟨fun p => ∑ a, s p.1 a * Y a p.2, fun l => ?_, fun q b => ?_⟩
  · have key (q a) : s q a * ∑ m, Q (q, a.2) m • z.pull n (f a.1) m l = s q a * ∑ b, Q (q, b) l • Y a b := by
      obtain h | h := eq_or_ne (s q a) 0
      · rw [h, zero_mul, zero_mul]
      simp only [hc, map_sum, Matrix.sum_apply, pull_monomial, smul_sum, Y, Matrix.map_apply]
      rw [sum_comm, sum_comm (s := univ)]
      refine congrArg _ (sum_congr rfl fun ν m => ?_)
      let b : Box S.width N := fun j => ⟨a.2 j + ν j, by grw [single_le_sum (f := ν) (by simp) (mem_univ j), Nat.mem_antidiagonalTuple.1 m]; exact good q a h j⟩
      simp only [show ∀ x : Box _ N, (∀ i, (a.2 i).1 + ν i = x i) ↔ b = x by simp [funext_iff, Fin.ext_iff, b], smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true,
        ← shift q a.2 b ν fun _ => rfl, smul_smul, ← sum_smul]; rfl
    simp only [mul_sum, mul_smul_comm] at key
    simp only [sum_mul, smul_mul_assoc, smul_sum]
    rw [sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => .trans ?_ ((sum_congr rfl fun a _ => key q a).trans sum_comm)
    simp only [Fintype.sum_prod_type]; exact sum_comm
  · simp only [Y, sum_mul, mul_sum, mul_assoc, map_sum, sum_tmul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun ν m => congrArg _ ?_
    split_ifs with h
    · rw [show a.2.power 0 = ν + b.power e from funext fun j => by have := h j; simp [Box.power, ← h, sum_add_distrib, Nat.mem_antidiagonalTuple.1 m]; omega]
      simp [Blocks.toric_add]
    · simp

set_option maxHeartbeats 400000 in
theorem abs_box_le {τ : Type} [Fintype τ] [DecidableEq τ] {N D} {Q : Matrix (τ × Box S.width N) z.μ Qbar} {Q' : Matrix z.μ (τ × Box S.width N) Qbar}
    (one : Q * Q' = 1) (two : Q' * Q = 1)
    (shift : ∀ (q a b) (ν : _ → ℕ), (∀ j, (a j).1 + ν j = (b j).1) → Matrix.vecMul (Q (q, a)) (z.t (∏ j, .X j ^ ν j)) = Q (q, b)) {ρ : R →+* R} (hρ : ∀ c, z.κ c = ρ (evens c))
    (comm) {a₀ : ℕ} (div : S.Divides a₀) {d : ℤ} (large : a₀ ≤ d) (pos : 0 < n) (m : J → S.Mark) {κ : J → Type} {f : ∀ j, Matrix ι (κ j) (Toric R S.width)} {deg c}
    (le : ∀ j, deg j ≤ D) (hc : ∀ j k l, f j k l = ∑ ν ∈ Nat.antidiagonalTuple _ ((deg : J → ℕ) j), (c : ∀ j, ι → κ j → _ → R) j k l ν ⊗ₜ ∏ j, .X j ^ ν j) (s v) :
    |rdim R ((toricSpace z n (ρ.comp odds) comm d m f).solve s v) - card τ *
      rdim R ((((S.lineSpace R (S.units n) fun k => (d + ((S.width + 1) * N : ℕ)) * (S.units n k : ℕ)).along ρ).derive (toricBoxConditions N m deg c) (·)).solve s v)| ≤
        card τ * card ι * (N ^ (S.width + 1) - (N - D : ℕ) ^ (S.width + 1)) * Module.finrank Qbar (S.sections fun k => d * (S.units n k : ℕ)) := by
  let Γ := (S.sections fun k => d * (S.units n k : ℕ)).baseChange R
  obtain ⟨g, hg⟩ : ∃ g : (τ → ι × Box _ N → R ⊗[Qbar] S.Ring) →ₗ[R] ι × z.μ → R ⊗[Qbar] S.Ring, ∀ s k, g s k = ∑ p, Q p k.2 • s p.1 (k.1, p.2) :=
    ⟨⟨⟨fun s k => ∑ p, Q p k.2 • s p.1 (k.1, p.2), by simp [funext_iff, sum_add_distrib]⟩, fun r _ => by simp [funext_iff, smul_sum, smul_comm _ r]⟩, fun _ _ => rfl⟩
  have inv {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {A : Matrix α β Qbar} {B : Matrix β α Qbar} (e : A * B = 1) (s : α → R ⊗[Qbar] S.Ring) (a) :
      ∑ b, B b a • ∑ p, A p b • s p = s a := by
    simp only [smul_sum, smul_smul, mul_comm (B ..)]; rw [sum_comm]; simp [← sum_smul, ← Matrix.mul_apply, e, Matrix.one_apply]
  have all (A : Submodule R (R ⊗[Qbar] S.Ring)) (s : τ × Box _ N → _) : (∀ b, ∑ p, Q p b • s p ∈ A) ↔ ∀ p, s p ∈ A :=
    ⟨fun h p => inv one s p ▸ sum_mem fun b _ => A.smul_of_tower_mem _ (h b), fun h b => sum_mem fun p _ => A.smul_of_tower_mem _ (h p)⟩
  let good := Fintype.piFinset fun _ : Fin (S.width + 1) => ({a | a.1 < N - D} : Finset (Fin N))
  let y := ((S.lineSpace R (S.units n) fun k => (d + ((S.width + 1) * N : ℕ)) * (S.units n k : ℕ)).along ρ).derive (toricBoxConditions N m deg c) (·)
  have top (r) : r ∈ y.top ↔ ∀ a, ∃ s ∈ Γ, s * 1 ⊗ₜ S.toric (S.units n) (a.2.power 0) = r a := by
    refine .trans ?_ (forall_congr' fun a => div.iff (h := fun k => (d + ((S.width + 1) * N : ℕ)) * (S.units n k : ℕ)) (S.units_pos pos) (fun _ => by gcongr) fun _ => ?_)
    · simp only [y, derive, mem_sol, Conds.map, Set.forall_mem_image, toricBoxConditions, Set.forall_mem_range, forall_and]
      simp [Pi.single_apply, apply_ite ρ, ite_tmul, ← Algebra.TensorProduct.one_def]
    · simp only [Box.power, Pi.add_apply, sum_add_distrib, sum_pi_single', ← add_mul]; simp [← sum_add_distrib, -Nat.cast_add]
  rw [← rdim_solve_pi_eq_card_mul]
  refine (abs_solve_sub_le (y := y.pi τ) (.pi .univ fun _ : τ => .pi .univ fun _ : ι × Box _ N => Γ) (.pi .univ fun _ => .pi .univ fun a => if a.2 ∈ good then Γ else ⊥)
    (fun c s q a => s q a * ρ (odds c.unop) ⊗ₜ 1) g (.compLeft (.pi fun a : ι × Box _ N => .mulRight R (1 ⊗ₜ S.toric (S.units n) (a.2.power 0)) ∘ₗ
      LinearMap.proj (R := R) (φ := fun _ => R ⊗[Qbar] S.Ring) a) τ)
    ((injective_iff_map_eq_zero _).2 fun s h => funext₂ fun q a => (all ⊥ fun p => s p.1 (a.1, p.2)).1 (fun b => (hg s (a.1, b)).symm.trans (congrFun h _)) (q, a.2))
    ((injective_iff_map_eq_zero _).2 fun s h => funext₂ fun q a => by exact Blocks.eq_zero_of_toric (congrFun (congrFun h q) a)) (le_antisymm ?_ fun v h => ?_) (le_antisymm ?_ fun v h => ?_)
    (fun c s => funext fun k => show g s k * ρ (odds c.unop) ⊗ₜ 1 = _ by simp only [hg, sum_mul, smul_mul_assoc])
    (fun c s => funext₂ fun q a => by simp [y, derive, mul_assoc]) (fun c s h => ?_) (fun j s h => ?_) v).trans ?_
  · rintro _ ⟨s, h, rfl⟩ k _; rw [hg]; exact (all Γ _).2 (fun _ => h _ trivial _ trivial) _
  · exact ⟨fun q a => ∑ b, Q' b (q, a.2) • v (a.1, b), fun _ _ _ _ => sum_mem fun _ _ => Γ.smul_of_tower_mem _ (h _ trivial), funext fun k => by rw [hg]; exact inv two (fun b => v (k.1, b)) k.2⟩
  · rintro _ ⟨s, h, rfl⟩ q _; exact (top _).2 fun a => ⟨_, h q trivial a trivial, rfl⟩
  · choose s m e using fun q => (top _).1 (h q trivial); exact ⟨s, fun _ _ _ _ => m .., funext₂ e⟩
  · refine ⟨fun _ _ _ _ => Blocks.mul_mem_baseChange _ (h.1 _ trivial _ trivial), fun q _ a _ => ?_⟩
    have := h.2 q trivial a trivial
    dsimp only at this ⊢; split_ifs at this ⊢; exacts [Blocks.mul_mem_baseChange _ this, mul_eq_zero_of_left this _]
  · choose T a b using fun l => pulled_box z n shift (hc j · l) s fun q a n i => by
      have : a.2 ∈ good := by_contra fun k => n (by simpa [k] using h.2 q trivial a trivial)
      have := (mem_filter.1 (Fintype.mem_piFinset.1 this i)).2; have := le j; omega
    refine .trans (b := ∀ q l b, T l (q, b) ∈ (S.marked R (S.units n)).mark (m j)) ?_ (forall_congr' fun q => .trans ?_ (imp_iff_right trivial).symm)
    · simp only [toricSpace, Submodule.mem_comap, Submodule.mem_pi, pulled_apply, hg, a, Prod.forall, Set.mem_univ, true_imp_iff, all]; exact forall_comm
    · refine .trans ?_ ((mem_sol _).trans (and_iff_right ((mem_sol _).1 ((top _).2 fun a => ⟨_, h.1 q trivial a trivial, rfl⟩)).1)).symm
      simp only [Conds.map, Set.forall_mem_image, toricBoxConditions, Set.forall_mem_range]
      refine .trans (forall₂_congr fun l p => (Blocks.mul_toric_mem (ν := Box.power p (deg j))).symm.trans ?_) Prod.forall.symm
      simp only [b, hρ, form_apply]; rfl
  · have fin (a : ι × Box _ N) : FinDim R ↥(if a.2 ∈ good then Γ else ⊥) := finDim_of_le (B := Γ) (by split_ifs <;> simp)
    have count : ∑ a, rdim R ↥(if a ∈ good then Γ else ⊥) = (N - D : ℕ) ^ (S.width + 1) * rdim R Γ := by
      simp only [apply_ite fun A : Submodule R _ => rdim R A, realDim_of_subsingleton (M := (⊥ : Submodule R _)), sum_ite_mem]; simp [good, Fin.card_filter_val_lt]
    rw [excess_of_ge₃ (Submodule.pi_mono fun _ _ => Submodule.pi_mono fun _ _ => by split_ifs <;> simp)]
    simp only [rdim_submodule_pi_eq_sum, Fintype.sum_prod_type, count]; simp [Γ, rdim_baseChange_eq_finrank]; linarith

theorem isRational_toric (γ : Germs F R) [γ.HasSections] (e : R →ₐ[Qbar] R) (H : Site ↪ Site) (hH : ∀ c, even e c = copyAlong H (evens c))
    (comm : ∀ a b, Commute (copyAlong H (odds a)) (even e b)) {a₀ : ℕ} (div : S.Divides a₀) {d : ℤ} (large : a₀ ≤ d) (m : J → S.Mark) {κ : J → Type} [∀ j, Finite (κ j)]
    {f : ∀ j, Matrix ι (κ j) (Toric R S.width)} (hom : ∀ j, ∃ e, ∀ k l, f j k l ∈ (toric R S.width).deg e) :
    γ.IsRational (fun i => card (turn S.width (γ.n i)).μ * S.volume (γ.n i)) fun i => toricSpace ⟨turn _ (γ.n i), e⟩ (γ.n i) ((copyAlong H).comp odds) comm d m f := by
  have (i : _) : FinDim R (toricSpace ⟨turn _ (γ.n i), e⟩ (γ.n i) ((copyAlong H).comp odds) comm d m f).top := finDim_toric ..
  refine Germs.isRational_of_finite fun J' s ε pos => ?_
  choose deg hom using hom
  choose c hc using fun (j : J') k l => exists_expansion (hom j k l)
  obtain ⟨D, le⟩ := Finite.exists_le fun j : J' => (deg j).toNat
  obtain ⟨B, bound⟩ := (γ.eventually_finrank_le (S := S) fun _ => d).exists
  obtain ⟨N, big, small⟩ := ((eventually_gt_atTop D).and ((((((tendsto_const_div_atTop_nhds_zero_nat (D : ℝ)).const_sub 1).pow (S.width + 1)).const_sub 1).const_mul
    (card ι * B : ℝ)).eventually_le_const (u := ε / 2) (by simpa))).exists
  have : NeZero N := ⟨by omega⟩
  obtain ⟨r, rp, y, near⟩ := ((γ.isRational_lineSpace (S := S) (a := fun _ => (d + ((S.width + 1) * N : ℕ) : ℤ)) fun _ =>
    Int.cast_pos.2 (add_pos_of_nonneg_of_pos (by omega) (Nat.cast_pos.2 (NeZero.pos _)))).along H).derive (K := toricBoxConditions N (fun j : J' => m j) (deg · |>.toNat) c)
    (by rintro (_ | _) <;> exact Set.finite_range _) (l := fun c _ => c) (fun c => ⟨γ.const c, congr($γ.emb_const c)⟩) s _ (half_pos pos)
  refine ⟨r / N ^ (S.width + 1), by have := NeZero.pos N; positivity, y, Germs.isNear_iff.2 ?_⟩
  filter_upwards [Germs.isNear_iff.1 near, γ.tendsto.eventually_ge_atTop N] with i near ge v
  specialize near v; specialize bound i; rw [γ.round_int] at near bound
  obtain ⟨M, hM⟩ := exists_eq_mul_left_of_dvd (Nat.dvd_factorial (NeZero.pos _) ge)
  obtain ⟨Q, Q', -, a, b, h⟩ := (exists_turn S.width (γ.n i).factorial).choose_spec
  let σ : Box S.width M × Box S.width N ≃ _ := (Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ => finProdFinEquiv.trans (finCongr hM.symm))
  have key := abs_box_le ⟨turn _ (γ.n i), e⟩ (γ.n i) (Q := Q.submatrix σ id) (Q' := Q'.submatrix id σ) ((congrArg (Matrix.submatrix · σ σ) a).trans (by simp))
    ((Matrix.submatrix_mul_equiv ..).trans b) (fun q a b ν e => h _ _ _ fun j => by simp [σ, ← e]; ring) hH comm div large (γ.pos i) (fun j : J' => m j) le hc s v
  have Mp : 0 < M := Nat.pos_of_mul_pos_right (hM ▸ Nat.factorial_pos _)
  have Np := NeZero.pos N
  have vp := γ.volume_pos S i
  have alg {x y p G : ℝ} (l : G ≤ B * S.volume (γ.n i)) (near : |y / S.volume (γ.n i) - r * p| ≤ ε / 2)
      (k : |x - card (Box S.width M) * y| ≤ card (Box S.width M) * card ι * (N ^ (S.width + 1) - (N - D : ℕ) ^ (S.width + 1)) * G) :
      |x / (card (turn S.width (γ.n i)).μ * S.volume (γ.n i)) - r / N ^ (S.width + 1) * p| ≤ ε := by
    have : (0 : ℝ) ≤ N ^ (S.width + 1) - (N - D : ℕ) ^ (S.width + 1) := sub_nonneg.2 (by gcongr; omega)
    rw [show x / _ - _ = (x - card (Box S.width M) * y) / ((M * N) ^ (S.width + 1) * S.volume (γ.n i)) + (y / S.volume (γ.n i) - r * p) / N ^ (S.width + 1) by
      simp [card_turn, hM, mul_pow]; field_simp; ring]
    grw [abs_add_le, abs_div, abs_div, k, l, near, abs_of_pos (by positivity), abs_of_pos (by positivity), div_le_self (half_pos pos).le (one_le_pow₀ (by simpa))]
    refine (add_le_add_left (le_of_eq_of_le ?_ small) _).trans (add_halves ε).le
    rw [one_sub_div (by positivity)]; simp [big.le, mul_pow, div_pow]; field_simp
  exact alg (by exact_mod_cast bound) near key

attribute [irreducible] turn

end GaussianVarieties.Marked
