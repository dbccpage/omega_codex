import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace LeviRepresentativeEntries
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem upperRep_val_apply (j : ℕ) (N : PairAcrossCut j → Fin l) (a b : Ixh) :
    (upR u l hl j N).val a b = ((if a = b then 1 else 0) + cutMatrix j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) a b) *
      (if b.val < j then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  simp only [upR, lam, diagonalPrimePowers, Units.val_mul, upU, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem permMatrix_mul_mul_permMatrix_val (σ : Equiv.Perm Ixh) (X : LocalGL₃ u) (a b : Ixh) :
    (localPermutationMatrix₂ u σ * X * localPermutationMatrix₂ u σ).val a b = X.val (σ.symm a) (σ b) := by
  simp [localPermutationMatrix₂, Units.val_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, Equiv.Perm.inv_def, Equiv.symm_symm]

include hl in
variable (u l) in
theorem inPar_mul (hJ : JumpNormalFormRotation) (hd : DegOne u l) {τ : Ixh → Fin 3} {g g' : LocalGL₃ u} (hg : InPar τ g)
    (hg' : InPar τ g') : InPar τ (g * g') :=
  ((hJ E u l hl hd).2.2.2.2.1 τ 0 g hg).2.2 g' hg'

include hl in
theorem lev_eq (hJ : JumpNormalFormRotation) (hd : DegOne u l) {τ : Ixh → Fin 3} {A : Type} [AddCommGroup A] {F : LocalGL₃ u → A}
    (hF : LevInv τ F) {g X X' : LocalGL₃ u} (hg : InPar τ g) (hX : InPar τ X) (hX' : InPar τ X')
    (he : ∀ a b, τ a = τ b → X.val a b = X'.val a b) (hdet : Valued.v X.val.det = Valued.v X'.val.det) :
    F (g * X) = F (g * X') := by
  refine hF _ _ (inPar_mul u l hl hJ hd hg hX) (inPar_mul u l hl hJ hd hg hX') ⟨fun a b hab _ => ?_, ?_⟩
  · simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : τ c = τ a
    · rw [he c b (hc.trans hab)]
    · rcases lt_or_gt_of_ne hc with h | h
      · simp [hg a c h]
      · rw [hX c b (hab ▸ h), hX' c b (hab ▸ h)]
  · simp only [Units.val_mul, Matrix.det_mul, map_mul, hdet]

variable (u) in
def sqU (C : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (hC : C * C = 0) : LocalGL₃ u :=
  ⟨1 + C, 1 - C, by simp [mul_sub, add_mul, hC], by simp [sub_mul, mul_add, hC]⟩

theorem squareZero_unipotent_mem_iwahori (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (C : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (hC : C * C = 0)
    (hup : ∀ a b, b ≤ a → C a b = 0) (hint : ∀ a b, Valued.v (C a b) ≤ 1) :
    sqU u C hC ∈ ParahoricSubgroup u l hl sAll := by
  have hv : ∀ a b, Valued.v (((1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a b)) ≤ 1 := fun a b => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  refine ((h E u l hl hd sAll).1 _).2 ⟨(UnitarySimilitudeShimura.B1.mem_integralGL₂ u (2 * Rank.r)).2 ⟨fun a b => ?_, fun a b => ?_⟩, fun c _ x y hy hx => ?_⟩
  · show Valued.v ((1 + C) a b) ≤ 1
    exact (Valuation.map_add _ _ _).trans (max_le (hv a b) (hint a b))
  · show Valued.v ((1 - C) a b) ≤ 1
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans (max_le (hv a b) (by rw [Valuation.map_neg]; exact hint a b))
  · have hxy : x ≠ y := fun e => by subst e; omega
    show Valued.v ((1 + C) x y) < 1
    rw [Matrix.add_apply, Matrix.one_apply_ne hxy, hup x y (by rw [Fin.le_def]; omega)]; simp

end LeviRepresentativeEntries
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryVanishing
namespace OrdinaryParameterMatrix
open IwahoriModel (Rank)
variable [Rank] {l : ℕ} (hl : l ≠ 0)

def pa {j : ℕ} (N : PairAcrossCut j → Fin l) (a b : Ixh) : ℕ := if h : a.val < j ∧ j ≤ b.val then (N ⟨(a, b), h⟩).val else 0

def mk (k : ℕ) : Fin l := ⟨k % l, Nat.mod_lt _ (Nat.pos_of_ne_zero hl)⟩

variable (i : ℕ) (hi : i < 2 * Rank.r)

def mz : Ixh := ⟨i - 1, by omega⟩
def mo : Ixh := ⟨i, hi⟩

def thA (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) : (PairAcrossCut i → Fin l) × (PairAcrossCut i → Fin l) :=
  (fun x => if x.1.1.val = i - 1 then (if x.1.2.val = i then ν else mk hl (pa q.2 (mz i hi) x.1.2))
      else if x.1.2.val = i then mk hl (pa q.1 x.1.1 (mo i hi))
      else mk hl (pa q.1 x.1.1 x.1.2 + l * pa q.2 x.1.1 x.1.2 + pa q.1 x.1.1 (mz i hi) * pa q.2 (mz i hi) x.1.2),
   fun x => if x.1.1.val = i - 1 then (if x.1.2.val = i then mk hl 0 else mk hl (pa q.2 (mo i hi) x.1.2))
      else if x.1.2.val = i then mk hl (pa q.1 x.1.1 (mz i hi))
      else mk hl ((pa q.1 x.1.1 x.1.2 + l * pa q.2 x.1.1 x.1.2 + pa q.1 x.1.1 (mz i hi) * pa q.2 (mz i hi) x.1.2) / l))

def firstIndexInverse (p : (PairAcrossCut i → Fin l) × (PairAcrossCut i → Fin l)) : Fin l × ((PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) :=
  let z : Ixh → Ixh → ℕ := fun a b =>
    (pa p.1 a b + l * pa p.2 a b + l ^ 2 - pa p.2 a (mo i hi) * pa p.1 (mz i hi) b) % l ^ 2
  (mk hl (pa p.1 (mz i hi) (mo i hi)),
   fun x => if x.1.2.val = i - 1 then mk hl (pa p.2 x.1.1 (mo i hi))
      else if x.1.2.val = i then mk hl (pa p.1 x.1.1 (mo i hi)) else mk hl (z x.1.1 x.1.2),
   fun x => if x.1.1.val = i - 1 then mk hl (pa p.1 (mz i hi) x.1.2)
      else if x.1.1.val = i then mk hl (pa p.2 (mz i hi) x.1.2) else mk hl (z x.1.1 x.1.2 / l))

def thB (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) : (PairAcrossCut i → Fin l) × (PairAcrossCut i → Fin l) :=
  (fun x => if x.1.1.val = i - 1 then (if x.1.2.val = i then mk hl 0 else mk hl (pa q.2 (mo i hi) x.1.2))
      else if x.1.2.val = i then mk hl (pa q.1 x.1.1 (mz i hi))
      else mk hl (pa q.1 x.1.1 x.1.2 + l * pa q.2 x.1.1 x.1.2 + pa q.1 x.1.1 (mo i hi) * pa q.2 (mo i hi) x.1.2),
   fun x => if x.1.1.val = i - 1 then (if x.1.2.val = i then ν else mk hl (pa q.2 (mz i hi) x.1.2))
      else if x.1.2.val = i then mk hl (pa q.1 x.1.1 (mo i hi))
      else mk hl ((pa q.1 x.1.1 x.1.2 + l * pa q.2 x.1.1 x.1.2 + pa q.1 x.1.1 (mo i hi) * pa q.2 (mo i hi) x.1.2) / l))

def thBi (p : (PairAcrossCut i → Fin l) × (PairAcrossCut i → Fin l)) : Fin l × ((PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) :=
  let z : Ixh → Ixh → ℕ := fun a b =>
    (pa p.1 a b + l * pa p.2 a b + l ^ 2 - pa p.2 a (mo i hi) * pa p.1 (mz i hi) b) % l ^ 2
  (mk hl (pa p.2 (mz i hi) (mo i hi)),
   fun x => if x.1.2.val = i - 1 then mk hl (pa p.1 x.1.1 (mo i hi))
      else if x.1.2.val = i then mk hl (pa p.2 x.1.1 (mo i hi)) else mk hl (z x.1.1 x.1.2),
   fun x => if x.1.1.val = i - 1 then mk hl (pa p.2 (mz i hi) x.1.2)
      else if x.1.1.val = i then mk hl (pa p.1 (mz i hi) x.1.2) else mk hl (z x.1.1 x.1.2 / l))

theorem fiber_sum {α β A : Type} [AddCommGroup A] (I : Finset α) (J : Finset β) (θ : Fin l × β → α)
    (ι : α → Fin l × β) (h1 : ∀ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ J, θ p ∈ I)
    (h2 : ∀ a ∈ I, ι a ∈ (Finset.univ : Finset (Fin l)) ×ˢ J)
    (h3 : ∀ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ J, ι (θ p) = p) (h4 : ∀ a ∈ I, θ (ι a) = a)
    (f : α → A) (g : β → A) (hfg : ∀ ν, ∀ y ∈ J, f (θ (ν, y)) = g y) :
    ∑ a ∈ I, f a = l • ∑ y ∈ J, g y := by
  rw [← Finset.sum_nbij' θ ι h1 h2 h3 h4 (fun p _ => rfl), Finset.sum_product]
  rw [Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun y hy => hfg ν y hy]
  simp

theorem lt_sq {l P Q : ℕ} (hP : P < l) (hQ : Q < l) : P + l * Q < l * l := by
  have : l * (Q + 1) ≤ l * l := Nat.mul_le_mul_left _ hQ
  rw [Nat.mul_succ] at this; omega

theorem carry1 {l P Q a m : ℕ} (hP : P < l) (hQ : Q < l) (ha : a < l) (hm : m < l) :
    ((P + l * Q + a * m) % l + l * ((P + l * Q + a * m) / l % l) + l ^ 2 - a * m) % l ^ 2 = P + l * Q := by
  rw [← Nat.mod_mul, sq]
  have h1 := lt_sq hP hQ
  have h2 : a * m < l * l := Nat.mul_lt_mul'' ha hm
  have hd := Nat.mod_add_div (P + l * Q + a * m) (l * l)
  have ht : (P + l * Q + a * m) / (l * l) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by nlinarith)]; omega
  generalize (P + l * Q + a * m) / (l * l) = t at hd ht
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · rw [Nat.mul_zero, Nat.add_zero] at hd
    rw [show (P + l * Q + a * m) % (l * l) + l * l - a * m = P + l * Q + l * l by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt h1]
  · rw [Nat.mul_one] at hd
    rw [show (P + l * Q + a * m) % (l * l) + l * l - a * m = P + l * Q by omega, Nat.mod_eq_of_lt h1]

theorem carry2 {l N M a m : ℕ} (hN : N < l) (hM : M < l) (ha : a < l) (hm : m < l) :
    ((N + l * M + l ^ 2 - a * m) % l ^ 2 + a * m) % l = N ∧
      ((N + l * M + l ^ 2 - a * m) % l ^ 2 + a * m) / l % l = M := by
  rw [sq]
  have h1 := lt_sq hN hM
  have h2 : a * m < l * l := Nat.mul_lt_mul'' ha hm
  have hl : 0 < l := by omega
  have key : ((N + l * M + l * l - a * m) % (l * l) + a * m) % (l * l) = N + l * M := by
    have hd := Nat.mod_add_div (N + l * M + l * l - a * m) (l * l)
    have ht : (N + l * M + l * l - a * m) / (l * l) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by nlinarith)]; omega
    generalize (N + l * M + l * l - a * m) / (l * l) = t at hd ht
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · rw [Nat.mul_zero, Nat.add_zero] at hd
      rw [show (N + l * M + l * l - a * m) % (l * l) + a * m = N + l * M + l * l by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt h1]
    · rw [Nat.mul_one] at hd
      rw [show (N + l * M + l * l - a * m) % (l * l) + a * m = N + l * M by omega, Nat.mod_eq_of_lt h1]
  constructor
  · rw [← Nat.mod_mul_right_mod _ l l, key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hN]
  · rw [← Nat.mod_mul_right_div_self, key, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hN, Nat.zero_add]

theorem pa_lt_of_ne_zero {j : ℕ} (hl : l ≠ 0) (N : PairAcrossCut j → Fin l) (a b : Ixh) : pa N a b < l := by
  unfold pa; split_ifs
  · exact (N _).2
  · omega

theorem pa_eq_zero_of_admU {τ : Ixh → Fin 3} {j : ℕ} {N : PairAcrossCut j → Fin l} (hN : IsUpperAdmissible τ N) {a b : Ixh} (h : τ b < τ a) :
    pa N a b = 0 := by
  unfold pa; split_ifs with h'
  · exact hN _ h
  · rfl

theorem paramMatrix_apply_pair {j : ℕ} (N : PairAcrossCut j → Fin l) (x : PairAcrossCut j) : pa N x.1.1 x.1.2 = (N x).val := by
  unfold pa; rw [dif_pos x.2]

theorem mk_val (k : ℕ) : (mk hl k).val = k % l := rfl

theorem mk_of_lt {k : ℕ} (h : k < l) : mk hl k = ⟨k, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

theorem adjacentTransposition_val_pred {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r) (c : Ixh) :
    (adjacentTransposition i c).val = if c.val = i - 1 then i else if c.val = i then i - 1 else c.val := by
  rw [adjacentTransposition, dif_pos ⟨hi1, hi⟩]
  split_ifs with h1 h2
  · have : c = ⟨i - 1, by omega⟩ := Fin.ext h1
    rw [this, Equiv.swap_apply_left]
  · have : c = ⟨i, hi⟩ := Fin.ext h2
    rw [this, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))]

end OrdinaryParameterMatrix
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace FirstIndexBijection
open IwahoriModel (Rank)
open OrdinaryParameterMatrix
variable [Rank] {l : ℕ} (hl : l ≠ 0)

def iR (τ : Ixh → Fin 3) (i : ℕ) : Finset ((PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) :=
  (Finset.univ.filter (IsUpperAdmissible τ)) ×ˢ (Finset.univ.filter (IsUpperAdmissible τ))
def iS (τ : Ixh → Fin 3) (i : ℕ) : Finset (PairAcrossCut i → Fin l) :=
  Finset.univ.filter (fun M => IsUpperAdmissible (τ ∘ adjacentTransposition i) M ∧ NoMid M)
def iU (τ : Ixh → Fin 3) (i : ℕ) : Finset (PairAcrossCut i → Fin l) := Finset.univ.filter (IsUpperAdmissible τ)

theorem le2 (t : Fin 3) : ¬ 2 < t := by revert t; decide
theorem fin_three_not_lt_zero (t : Fin 3) : ¬ t < 0 := by revert t; decide

theorem mk_zero : (mk hl 0).val = 0 := by simp [mk_val]
theorem paramMatrix_of_across {j : ℕ} (N : PairAcrossCut j → Fin l) {a b : Ixh} (h : a.val < j ∧ j ≤ b.val) :
    pa N a b = (N ⟨(a, b), h⟩).val := dif_pos h

theorem mk_mk (k : ℕ) : mk hl (mk hl k).val = mk hl k := Fin.ext (by simp [mk_val])
theorem mk_fin (k : Fin l) : mk hl k.val = k := Fin.ext (by simp [mk_val, Nat.mod_eq_of_lt k.2])

variable {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r)
include hi1 hi

theorem adjacentTransposition_of_eq_pred {a : Ixh} (h : a.val = i - 1) : adjacentTransposition i a = mo i hi := Fin.ext (by rw [adjacentTransposition_val_pred hi1 hi, if_pos h]; rfl)
theorem adjacentTransposition_of_eq {a : Ixh} (h : a.val = i) : adjacentTransposition i a = mz i hi :=
  Fin.ext (by rw [adjacentTransposition_val_pred hi1 hi, if_neg (by omega), if_pos h]; rfl)
theorem adjacentTransposition_of_ne_of_ne {a : Ixh} (h : a.val ≠ i - 1) (h' : a.val ≠ i) : adjacentTransposition i a = a :=
  Fin.ext (by rw [adjacentTransposition_val_pred hi1 hi, if_neg h, if_neg h'])
omit hi1


include hi1 in
theorem firstIndexMap_mem (τ : Ixh → Fin 3) (hB : AtB τ i 0 2) (ν : Fin l) (q) (hq : q ∈ iR τ i) :
    thA hl i hi ν q ∈ iU τ i ×ˢ iS τ i := by
  have h0 : τ (mz i hi) = 0 := (hB _).1 (by simp [mz]; omega)
  have h2 : τ (mo i hi) = 2 := (hB _).2 rfl
  simp only [iR, iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [thA]
    split_ifs with e1 e2 e3
    · rw [show x.1.2 = mo i hi from Fin.ext e2, h2] at hx; exact absurd hx (le2 _)
    · rw [show x.1.1 = mz i hi from Fin.ext e1, h0] at hx; exact absurd hx (fin_three_not_lt_zero _)
    · rw [show x.1.2 = mo i hi from Fin.ext e3, h2] at hx; exact absurd hx (le2 _)
    · have hz : τ (mz i hi) < τ x.1.1 := h0 ▸ lt_of_le_of_lt (Fin.zero_le _) hx
      rw [pa_eq_zero_of_admU hq1 hx, pa_eq_zero_of_admU hq2 hx, pa_eq_zero_of_admU hq1 hz]; simp [mk_val]
  · simp only [thA]
    have hb : x.1.2.val ≠ i - 1 := by have := x.2; omega
    split_ifs with e1 e2 e3
    · exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_eq_pred hi1 hi e1, adjacentTransposition_of_ne_of_ne hi1 hi hb e2] at hx
      rw [pa_eq_zero_of_admU hq2 hx]; exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_eq hi1 hi e3, adjacentTransposition_of_ne_of_ne hi1 hi e1 (by have := x.2; omega)] at hx
      rw [pa_eq_zero_of_admU hq1 hx]; exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_ne_of_ne hi1 hi e1 (by have := x.2; omega), adjacentTransposition_of_ne_of_ne hi1 hi hb e3] at hx
      have hz : τ (mz i hi) < τ x.1.1 := h0 ▸ lt_of_le_of_lt (Fin.zero_le _) hx
      rw [pa_eq_zero_of_admU hq1 hx, pa_eq_zero_of_admU hq2 hx, pa_eq_zero_of_admU hq1 hz]; simp [mk_val]
  · simp only [thA]
    rw [if_pos (by have := hx.1; omega), if_pos hx.2]; exact mk_zero hl

include hi1 in
theorem firstIndexInverse_mem (τ : Ixh → Fin 3) (hB : AtB τ i 0 2) (p) (hp : p ∈ iU τ i ×ˢ iS τ i) :
    firstIndexInverse hl i hi p ∈ (Finset.univ : Finset (Fin l)) ×ˢ iR τ i := by
  have h0 : τ (mz i hi) = 0 := (hB _).1 (by simp [mz]; omega)
  have h2 : τ (mo i hi) = 2 := (hB _).2 rfl
  simp only [iR, iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨hN, hM, -⟩ := hp
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have ha := x.2.1
    dsimp only [firstIndexInverse]
    split_ifs with e1 e2
    · rw [show x.1.2 = mz i hi from Fin.ext e1] at hx
      rw [pa_eq_zero_of_admU hM (by simp only [Function.comp, adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.1) (by omega) (by omega)]; exact hx)]
      exact mk_zero hl
    · rw [show x.1.2 = mo i hi from Fin.ext e2, h2] at hx; exact absurd hx (le2 _)
    · have hz : τ (mz i hi) < τ x.1.1 := h0 ▸ lt_of_le_of_lt (Fin.zero_le _) hx
      have e3 : (τ ∘ adjacentTransposition i) x.1.2 < (τ ∘ adjacentTransposition i) x.1.1 := by
        simp only [Function.comp, adjacentTransposition_of_ne_of_ne hi1 hi e1 e2, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.1) (by omega) (by omega)]; exact hx
      have e4 : (τ ∘ adjacentTransposition i) (mo i hi) < (τ ∘ adjacentTransposition i) x.1.1 := by
        simp only [Function.comp, adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.1) (by omega) (by omega)]; exact hz
      rw [pa_eq_zero_of_admU hN hx, pa_eq_zero_of_admU hM e3, pa_eq_zero_of_admU hM e4]; simp [mk_val]
  · have hb := x.2.2
    dsimp only [firstIndexInverse]
    split_ifs with e1 e2
    · rw [show x.1.1 = mz i hi from Fin.ext e1, h0] at hx; exact absurd hx (fin_three_not_lt_zero _)
    · rw [show x.1.1 = mo i hi from Fin.ext e2] at hx
      rw [pa_eq_zero_of_admU hM (by simp only [Function.comp, adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.2) (by omega) (by omega)]; exact hx)]
      exact mk_zero hl
    · have hz : τ (mz i hi) < τ x.1.1 := h0 ▸ lt_of_le_of_lt (Fin.zero_le _) hx
      have e3 : (τ ∘ adjacentTransposition i) x.1.2 < (τ ∘ adjacentTransposition i) x.1.1 := by
        simp only [Function.comp, adjacentTransposition_of_ne_of_ne hi1 hi e1 e2, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.2) (by omega) (by omega)]; exact hx
      have e4 : (τ ∘ adjacentTransposition i) (mo i hi) < (τ ∘ adjacentTransposition i) x.1.1 := by
        simp only [Function.comp, adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi e1 e2]; exact hz
      rw [pa_eq_zero_of_admU hN hx, pa_eq_zero_of_admU hM e3, pa_eq_zero_of_admU hM e4]; simp [mk_val]


include hi1 in
theorem firstIndexInverse_firstIndexMap (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) :
    firstIndexInverse hl i hi (thA hl i hi ν q) = (ν, q) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [firstIndexInverse]
    rw [paramMatrix_of_across (thA hl i hi ν q).1 (show (mz i hi).val < i ∧ i ≤ (mo i hi).val by simp [mz, mo]; omega)]
    simp only [thA, mz, mo, if_true, mk_fin]
  · funext x
    have ha := x.2.1
    dsimp only [firstIndexInverse]
    split_ifs with e1 e2
    · rw [paramMatrix_of_across (thA hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by simp [mo]; omega)]
      simp only [thA, mo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega), mk_mk]
      rw [show mz i hi = x.1.2 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thA hl i hi ν q).1 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by simp [mo]; omega)]
      simp only [thA, mo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega), mk_mk]
      rw [show (⟨i, hi⟩ : Ixh) = x.1.2 from Fin.ext e2.symm, paramMatrix_apply_pair, mk_fin]
    · have hb : i < x.1.2.val := by have := x.2.2; omega
      have hmz : (mz i hi).val = i - 1 := rfl
      have hmo : (mo i hi).val = i := rfl
      rw [paramMatrix_of_across (thA hl i hi ν q).1 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thA hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thA hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by rw [hmo]; omega),
        paramMatrix_of_across (thA hl i hi ν q).1 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thA, hmz, hmo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega),
        if_neg (show x.1.2.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.1 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.2 _ _),
        carry1 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _), paramMatrix_apply_pair]
      exact Fin.ext (by rw [mk_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (q.1 x).2])
  · funext x
    have hb : i + 1 ≤ x.1.2.val := x.2.2
    have hmz : (mz i hi).val = i - 1 := rfl
    have hmo : (mo i hi).val = i := rfl
    dsimp only [firstIndexInverse]
    split_ifs with e1 e2
    · rw [paramMatrix_of_across (thA hl i hi ν q).1 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thA, hmz, if_true, if_neg (show x.1.2.val ≠ i by omega), mk_mk]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thA hl i hi ν q).2 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thA, hmz, if_true, if_neg (show x.1.2.val ≠ i by omega), mk_mk]
      rw [show mo i hi = x.1.1 from Fin.ext e2.symm, paramMatrix_apply_pair, mk_fin]
    · have ha : x.1.1.val < i - 1 := by have := x.2.1; omega
      rw [paramMatrix_of_across (thA hl i hi ν q).1 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thA hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thA hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by rw [hmo]; omega),
        paramMatrix_of_across (thA hl i hi ν q).1 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thA, hmz, hmo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega),
        if_neg (show x.1.2.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.1 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.2 _ _),
        carry1 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _), paramMatrix_apply_pair]
      have hl0 : 0 < l := Nat.pos_of_ne_zero hl
      exact Fin.ext (by rw [mk_val, Nat.add_mul_div_left _ _ hl0, Nat.div_eq_of_lt (pa_lt_of_ne_zero hl _ _ _), Nat.zero_add,
        Nat.mod_eq_of_lt (q.2 x).2])

include hi1 in
theorem firstIndexMap_firstIndexInverse (τ : Ixh → Fin 3) (p) (hp : p ∈ iU τ i ×ˢ iS τ i) :
    thA hl i hi (firstIndexInverse hl i hi p).1 (firstIndexInverse hl i hi p).2 = p := by
  simp only [iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hM0 := hp.2.2
  have hmz : (mz i hi).val = i - 1 := rfl
  have hmo : (mo i hi).val = i := rfl
  have hl0 : 0 < l := Nat.pos_of_ne_zero hl
  have dig : ∀ z : ℕ, z % l + l * (z / l % l) = z % (l * l) := fun z => Nat.mod_mul.symm
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · have hx := x.2
    dsimp only [thA]
    split_ifs with e1 e2 e3
    · dsimp only [firstIndexInverse]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, show mo i hi = x.1.2 from Fin.ext e2.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (firstIndexInverse hl i hi p).2.2 (show (mz i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmz]; omega)]
      dsimp only [firstIndexInverse]; simp only [hmz, if_true, mk_mk]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (firstIndexInverse hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mo i hi).val by rw [hmo]; omega)]
      dsimp only [firstIndexInverse]; simp only [hmo, if_neg (show i ≠ i - 1 by omega), if_true, mk_mk]
      rw [show mo i hi = x.1.2 from Fin.ext e3.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (firstIndexInverse hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (firstIndexInverse hl i hi p).2.2 (show x.1.1.val < i + 1 ∧ i + 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (firstIndexInverse hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mz i hi).val by rw [hmz]; omega),
        paramMatrix_of_across (firstIndexInverse hl i hi p).2.2 (show (mz i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmz]; omega)]
      dsimp only [firstIndexInverse]
      simp only [hmz, if_true, if_neg e1, if_neg e3, if_neg (show x.1.2.val ≠ i - 1 by omega),
        if_neg (show x.1.1.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.2 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.1 _ _), dig, sq,
        Nat.mod_mod_of_dvd _ (dvd_refl _)]
      exact Fin.ext (by rw [mk_val, ← sq, (carry2 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _)
        (pa_lt_of_ne_zero hl _ _ _)).1, paramMatrix_apply_pair])
  · have hx := x.2
    dsimp only [thA]
    split_ifs with e1 e2 e3
    · exact Fin.ext (by rw [mk_zero]; exact (hM0 x ⟨by omega, e2⟩).symm)
    · rw [paramMatrix_of_across (firstIndexInverse hl i hi p).2.2 (show (mo i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmo]; omega)]
      dsimp only [firstIndexInverse]; simp only [hmo, if_neg (show i ≠ i - 1 by omega), if_true, mk_mk]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (firstIndexInverse hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mz i hi).val by rw [hmz]; omega)]
      dsimp only [firstIndexInverse]; simp only [hmz, if_true, mk_mk]
      rw [show mo i hi = x.1.2 from Fin.ext e3.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (firstIndexInverse hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (firstIndexInverse hl i hi p).2.2 (show x.1.1.val < i + 1 ∧ i + 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (firstIndexInverse hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mz i hi).val by rw [hmz]; omega),
        paramMatrix_of_across (firstIndexInverse hl i hi p).2.2 (show (mz i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmz]; omega)]
      dsimp only [firstIndexInverse]
      simp only [hmz, if_true, if_neg e1, if_neg e3, if_neg (show x.1.2.val ≠ i - 1 by omega),
        if_neg (show x.1.1.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.2 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.1 _ _), dig, sq,
        Nat.mod_mod_of_dvd _ (dvd_refl _)]
      exact Fin.ext (by rw [mk_val, ← sq, (carry2 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _)
        (pa_lt_of_ne_zero hl _ _ _)).2, paramMatrix_apply_pair])

end FirstIndexBijection
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace SecondIndexBijection
open IwahoriModel (Rank)
open OrdinaryParameterMatrix FirstIndexBijection
variable [Rank] {l : ℕ} (hl : l ≠ 0)
variable {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r)
include hi1 hi

theorem secondIndexMap_mem (τ : Ixh → Fin 3) (hB : AtB τ i 0 2) (ν : Fin l) (q) (hq : q ∈ iR τ i) :
    thB hl i hi ν q ∈ iS τ i ×ˢ iU τ i := by
  have h0 : τ (mz i hi) = 0 := (hB _).1 (by simp [mz]; omega)
  have h2 : τ (mo i hi) = 2 := (hB _).2 rfl
  simp only [iR, iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · simp only [thB]
    have hb : x.1.2.val ≠ i - 1 := by have := x.2; omega
    split_ifs with e1 e2 e3
    · exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_eq_pred hi1 hi e1, adjacentTransposition_of_ne_of_ne hi1 hi hb e2] at hx
      rw [pa_eq_zero_of_admU hq2 hx]; exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_eq hi1 hi e3, adjacentTransposition_of_ne_of_ne hi1 hi e1 (by have := x.2; omega)] at hx
      rw [pa_eq_zero_of_admU hq1 hx]; exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_ne_of_ne hi1 hi e1 (by have := x.2; omega), adjacentTransposition_of_ne_of_ne hi1 hi hb e3] at hx
      have hz : τ x.1.2 < τ (mo i hi) := by rw [h2]; exact lt_of_lt_of_le hx (not_lt.1 (le2 _))
      rw [pa_eq_zero_of_admU hq1 hx, pa_eq_zero_of_admU hq2 hx, pa_eq_zero_of_admU hq2 hz]; simp [mk_val]
  · simp only [thB]
    rw [if_pos (by have := hx.1; omega), if_pos hx.2]; exact mk_zero hl
  · simp only [thB]
    split_ifs with e1 e2 e3
    · rw [show x.1.2 = mo i hi from Fin.ext e2, h2] at hx; exact absurd hx (le2 _)
    · rw [show x.1.1 = mz i hi from Fin.ext e1, h0] at hx; exact absurd hx (fin_three_not_lt_zero _)
    · rw [show x.1.2 = mo i hi from Fin.ext e3, h2] at hx; exact absurd hx (le2 _)
    · have hz : τ x.1.2 < τ (mo i hi) := by rw [h2]; exact lt_of_lt_of_le hx (not_lt.1 (le2 _))
      rw [pa_eq_zero_of_admU hq1 hx, pa_eq_zero_of_admU hq2 hx, pa_eq_zero_of_admU hq2 hz]; simp [mk_val]

theorem thBi_mem (τ : Ixh → Fin 3) (hB : AtB τ i 0 2) (p) (hp : p ∈ iS τ i ×ˢ iU τ i) :
    thBi hl i hi p ∈ (Finset.univ : Finset (Fin l)) ×ˢ iR τ i := by
  have h2 : τ (mo i hi) = 2 := (hB _).2 rfl
  simp only [iR, iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨⟨hM, -⟩, hN⟩ := hp
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have ha := x.2.1
    dsimp only [thBi]
    split_ifs with e1 e2
    · rw [show x.1.2 = mz i hi from Fin.ext e1] at hx
      rw [pa_eq_zero_of_admU hM (by simp only [Function.comp, adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.1) (by omega) (by omega)]; exact hx)]
      exact mk_zero hl
    · rw [show x.1.2 = mo i hi from Fin.ext e2, h2] at hx; exact absurd hx (le2 _)
    · have hz : τ x.1.2 < τ (mo i hi) := by rw [h2]; exact lt_of_lt_of_le hx (not_lt.1 (le2 _))
      have e3 : (τ ∘ adjacentTransposition i) x.1.2 < (τ ∘ adjacentTransposition i) x.1.1 := by
        simp only [Function.comp, adjacentTransposition_of_ne_of_ne hi1 hi e1 e2, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.1) (by omega) (by omega)]; exact hx
      have e4 : (τ ∘ adjacentTransposition i) x.1.2 < (τ ∘ adjacentTransposition i) (mz i hi) := by
        simp only [Function.comp, adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi e1 e2]; exact hz
      rw [pa_eq_zero_of_admU hM e3, pa_eq_zero_of_admU hN hx, pa_eq_zero_of_admU hM e4]; simp [mk_val]
  · have hb := x.2.2
    dsimp only [thBi]
    split_ifs with e1 e2
    · rw [show x.1.1 = mz i hi from Fin.ext e1] at hx
      rw [pa_eq_zero_of_admU hN hx]; exact mk_zero hl
    · rw [show x.1.1 = mo i hi from Fin.ext e2] at hx
      rw [pa_eq_zero_of_admU hM (by simp only [Function.comp, adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.2) (by omega) (by omega)]; exact hx)]
      exact mk_zero hl
    · have hz : τ x.1.2 < τ (mo i hi) := by rw [h2]; exact lt_of_lt_of_le hx (not_lt.1 (le2 _))
      have e3 : (τ ∘ adjacentTransposition i) x.1.2 < (τ ∘ adjacentTransposition i) x.1.1 := by
        simp only [Function.comp, adjacentTransposition_of_ne_of_ne hi1 hi e1 e2, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.2) (by omega) (by omega)]; exact hx
      have e4 : (τ ∘ adjacentTransposition i) x.1.2 < (τ ∘ adjacentTransposition i) (mz i hi) := by
        simp only [Function.comp, adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl, adjacentTransposition_of_ne_of_ne hi1 hi (a := x.1.2) (by omega) (by omega)]; exact hz
      rw [pa_eq_zero_of_admU hM e3, pa_eq_zero_of_admU hN hx, pa_eq_zero_of_admU hM e4]; simp [mk_val]

theorem thBi_thB (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) :
    thBi hl i hi (thB hl i hi ν q) = (ν, q) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [thBi]
    rw [paramMatrix_of_across (thB hl i hi ν q).2 (show (mz i hi).val < i ∧ i ≤ (mo i hi).val by simp [mz, mo]; omega)]
    simp only [thB, mz, mo, if_true, mk_fin]
  · funext x
    have ha := x.2.1
    dsimp only [thBi]
    split_ifs with e1 e2
    · rw [paramMatrix_of_across (thB hl i hi ν q).1 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by simp [mo]; omega)]
      simp only [thB, mo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega), mk_mk]
      rw [show mz i hi = x.1.2 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thB hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by simp [mo]; omega)]
      simp only [thB, mo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega), mk_mk]
      rw [show (⟨i, hi⟩ : Ixh) = x.1.2 from Fin.ext e2.symm, paramMatrix_apply_pair, mk_fin]
    · have hb : i < x.1.2.val := by have := x.2.2; omega
      have hmz : (mz i hi).val = i - 1 := rfl
      have hmo : (mo i hi).val = i := rfl
      rw [paramMatrix_of_across (thB hl i hi ν q).1 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thB hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thB hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by rw [hmo]; omega),
        paramMatrix_of_across (thB hl i hi ν q).1 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thB, hmz, hmo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega),
        if_neg (show x.1.2.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.1 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.2 _ _),
        carry1 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _), paramMatrix_apply_pair]
      exact Fin.ext (by rw [mk_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (q.1 x).2])
  · funext x
    have hb : i + 1 ≤ x.1.2.val := x.2.2
    have hmz : (mz i hi).val = i - 1 := rfl
    have hmo : (mo i hi).val = i := rfl
    dsimp only [thBi]
    split_ifs with e1 e2
    · rw [paramMatrix_of_across (thB hl i hi ν q).2 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thB, hmz, if_true, if_neg (show x.1.2.val ≠ i by omega), mk_mk]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thB hl i hi ν q).1 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thB, hmz, if_true, if_neg (show x.1.2.val ≠ i by omega), mk_mk]
      rw [show mo i hi = x.1.1 from Fin.ext e2.symm, paramMatrix_apply_pair, mk_fin]
    · have ha : x.1.1.val < i - 1 := by have := x.2.1; omega
      rw [paramMatrix_of_across (thB hl i hi ν q).1 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thB hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ x.1.2.val by omega),
        paramMatrix_of_across (thB hl i hi ν q).2 (show x.1.1.val < i ∧ i ≤ (mo i hi).val by rw [hmo]; omega),
        paramMatrix_of_across (thB hl i hi ν q).1 (show (mz i hi).val < i ∧ i ≤ x.1.2.val by rw [hmz]; omega)]
      simp only [thB, hmz, hmo, if_true, if_neg (show x.1.1.val ≠ i - 1 by omega),
        if_neg (show x.1.2.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.1 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl q.2 _ _),
        carry1 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _), paramMatrix_apply_pair]
      have hl0 : 0 < l := Nat.pos_of_ne_zero hl
      exact Fin.ext (by rw [mk_val, Nat.add_mul_div_left _ _ hl0, Nat.div_eq_of_lt (pa_lt_of_ne_zero hl _ _ _), Nat.zero_add,
        Nat.mod_eq_of_lt (q.2 x).2])

theorem thB_thBi_of_mem (τ : Ixh → Fin 3) (p) (hp : p ∈ iS τ i ×ˢ iU τ i) :
    thB hl i hi (thBi hl i hi p).1 (thBi hl i hi p).2 = p := by
  simp only [iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hM0 := hp.1.2
  have hmz : (mz i hi).val = i - 1 := rfl
  have hmo : (mo i hi).val = i := rfl
  have hl0 : 0 < l := Nat.pos_of_ne_zero hl
  have dig : ∀ z : ℕ, z % l + l * (z / l % l) = z % (l * l) := fun z => Nat.mod_mul.symm
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · have hx := x.2
    dsimp only [thB]
    split_ifs with e1 e2 e3
    · exact Fin.ext (by rw [mk_zero]; exact (hM0 x ⟨by omega, e2⟩).symm)
    · rw [paramMatrix_of_across (thBi hl i hi p).2.2 (show (mo i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmo]; omega)]
      dsimp only [thBi]; simp only [hmo, if_neg (show i ≠ i - 1 by omega), if_true, mk_mk]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thBi hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mz i hi).val by rw [hmz]; omega)]
      dsimp only [thBi]; simp only [hmz, if_true, mk_mk]
      rw [show mo i hi = x.1.2 from Fin.ext e3.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thBi hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (thBi hl i hi p).2.2 (show x.1.1.val < i + 1 ∧ i + 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (thBi hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mo i hi).val by rw [hmo]; omega),
        paramMatrix_of_across (thBi hl i hi p).2.2 (show (mo i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmo]; omega)]
      dsimp only [thBi]
      simp only [hmo, if_neg (show i ≠ i - 1 by omega), if_true, if_neg e1, if_neg e3,
        if_neg (show x.1.2.val ≠ i - 1 by omega), if_neg (show x.1.1.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.2 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.1 _ _), dig, sq,
        Nat.mod_mod_of_dvd _ (dvd_refl _)]
      exact Fin.ext (by rw [mk_val, ← sq, (carry2 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _)
        (pa_lt_of_ne_zero hl _ _ _)).1, paramMatrix_apply_pair])
  · have hx := x.2
    dsimp only [thB]
    split_ifs with e1 e2 e3
    · dsimp only [thBi]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, show mo i hi = x.1.2 from Fin.ext e2.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thBi hl i hi p).2.2 (show (mz i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmz]; omega)]
      dsimp only [thBi]; simp only [hmz, if_true, mk_mk]
      rw [show mz i hi = x.1.1 from Fin.ext e1.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thBi hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mo i hi).val by rw [hmo]; omega)]
      dsimp only [thBi]; simp only [hmo, if_neg (show i ≠ i - 1 by omega), if_true, mk_mk]
      rw [show mo i hi = x.1.2 from Fin.ext e3.symm, paramMatrix_apply_pair, mk_fin]
    · rw [paramMatrix_of_across (thBi hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (thBi hl i hi p).2.2 (show x.1.1.val < i + 1 ∧ i + 1 ≤ x.1.2.val by omega),
        paramMatrix_of_across (thBi hl i hi p).2.1 (show x.1.1.val < i - 1 ∧ i - 1 ≤ (mo i hi).val by rw [hmo]; omega),
        paramMatrix_of_across (thBi hl i hi p).2.2 (show (mo i hi).val < i + 1 ∧ i + 1 ≤ x.1.2.val by rw [hmo]; omega)]
      dsimp only [thBi]
      simp only [hmo, if_neg (show i ≠ i - 1 by omega), if_true, if_neg e1, if_neg e3,
        if_neg (show x.1.2.val ≠ i - 1 by omega), if_neg (show x.1.1.val ≠ i by omega), mk_val]
      rw [Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.2 _ _), Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl p.1 _ _), dig, sq,
        Nat.mod_mod_of_dvd _ (dvd_refl _)]
      exact Fin.ext (by rw [mk_val, ← sq, (carry2 (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _) (pa_lt_of_ne_zero hl _ _ _)
        (pa_lt_of_ne_zero hl _ _ _)).2, paramMatrix_apply_pair])

omit hi1 hi in
theorem bijB (τ : Ixh → Fin 3) (i : ℕ) (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r) (hB : AtB τ i 0 2) :
    (∀ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ iR τ i, thB hl i hi p.1 p.2 ∈ iS τ i ×ˢ iU τ i) ∧
    (∀ p ∈ iS τ i ×ˢ iU τ i, thBi hl i hi p ∈ (Finset.univ : Finset (Fin l)) ×ˢ iR τ i) ∧
    (∀ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ iR τ i, thBi hl i hi (thB hl i hi p.1 p.2) = p) ∧
    (∀ p ∈ iS τ i ×ˢ iU τ i, thB hl i hi (thBi hl i hi p).1 (thBi hl i hi p).2 = p) :=
  ⟨fun p hp => secondIndexMap_mem hl hi1 hi τ hB p.1 p.2 (Finset.mem_product.1 hp).2, fun p hp => thBi_mem hl hi1 hi τ hB p hp,
    fun p _ => thBi_thB hl hi1 hi p.1 p.2, fun p hp => thB_thBi_of_mem hl hi1 hi τ p hp⟩

end SecondIndexBijection
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace FirstCaseAssembly
open IwahoriModel (Rank LocalGL₃ DegOne)
open OrdinaryParameterMatrix FirstIndexBijection
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem pa_eq_zero_of_not_across_cut {j : ℕ} (N : PairAcrossCut j → Fin l) {a b : Ixh} (h : ¬ (a.val < j ∧ j ≤ b.val)) : pa N a b = 0 := by
  unfold pa; rw [dif_neg h]

theorem cutM_natCast_apply_eq_pa {j : ℕ} (N : PairAcrossCut j → Fin l) (a b : Ixh) :
    cutMatrix j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) a b = (pa N a b : DefiniteUnitaryGroup.Ew E u) := by
  unfold cutMatrix pa; simp only [Matrix.of_apply]; split_ifs <;> simp

theorem upR_val_apply_eq_pa (j : ℕ) (N : PairAcrossCut j → Fin l) (a b : Ixh) :
    (upR u l hl j N).val a b = ((if a = b then 1 else 0) + (pa N a b : DefiniteUnitaryGroup.Ew E u)) *
      (if b.val < j then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [LeviRepresentativeEntries.upperRep_val_apply, cutM_natCast_apply_eq_pa]

theorem mul_ent (A B : LocalGL₃ u) (P Y : Ixh → Ixh → DefiniteUnitaryGroup.Ew E u) (d1 d2 : Ixh → DefiniteUnitaryGroup.Ew E u)
    (hA : ∀ a b, A.val a b = ((if a = b then 1 else 0) + P a b) * d1 b)
    (hB : ∀ a b, B.val a b = ((if a = b then 1 else 0) + Y a b) * d2 b) (a b : Ixh) :
    (A * B).val a b = ((if a = b then d1 a else 0) + d1 a * Y a b + P a b * d1 b +
      ∑ c, P a c * d1 c * Y c b) * d2 b := by
  rw [Units.val_mul, Matrix.mul_apply]
  have e : ∀ c, A.val a c * B.val c b = ((if c = a then d1 a * ((if a = b then 1 else 0) + Y a b) else 0) +
      (if c = b then P a b * d1 b else 0) + P a c * d1 c * Y c b) * d2 b := by
    intro c; rw [hA, hB]
    by_cases h1 : c = a <;> by_cases h2 : c = b
    · subst h1; subst h2; simp; ring
    · subst h1; simp [h2]; ring
    · subst h2; simp [h1, Ne.symm h1]; ring
    · simp [h1, h2, Ne.symm h1]; ring
  rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem adjacentTransposition_apply_apply₂ (i : ℕ) (b : Ixh) : adjacentTransposition i (adjacentTransposition i b) = b := by
  unfold adjacentTransposition; split_ifs <;> simp [Equiv.swap_apply_self]

theorem adjacentTransposition_symm_apply (i : ℕ) (a : Ixh) : (adjacentTransposition i).symm a = adjacentTransposition i a := (Equiv.symm_apply_eq _).2 (adjacentTransposition_apply_apply₂ i a).symm

theorem conj_pa (i : ℕ) (M : PairAcrossCut i → Fin l) (c b : Ixh) :
    (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i M * localPermutationMatrix₂ u (adjacentTransposition i)).val c b = ((if c = b then 1 else 0) +
      (pa M (adjacentTransposition i c) (adjacentTransposition i b) : DefiniteUnitaryGroup.Ew E u)) * (if (adjacentTransposition i b).val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [LeviRepresentativeEntries.permMatrix_mul_mul_permMatrix_val, adjacentTransposition_symm_apply, upR_val_apply_eq_pa]
  simp only [(adjacentTransposition i).injective.eq_iff]

theorem valued_natCast_le_one_local (n : ℕ) : Valued.v ((n : DefiniteUnitaryGroup.Ew E u)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact Valuation.map_add_le _ ih (by simp)

variable {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r)

theorem index_val_eq_pred : (mz i hi).val = i - 1 := rfl
theorem index_val_eq_self : (mo i hi).val = i := rfl

include hi1 in
theorem upR_pred_mul_upR_succ_val_apply (N' : PairAcrossCut (i - 1) → Fin l) (M' : PairAcrossCut (i + 1) → Fin l) (a b : Ixh) :
    (upR u l hl (i - 1) N' * upR u l hl (i + 1) M').val a b =
      ((if a = b then (if a.val < i - 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) else 0) +
        (if a.val < i - 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) * (pa M' a b : DefiniteUnitaryGroup.Ew E u) +
        (pa N' a b : DefiniteUnitaryGroup.Ew E u) * (if b.val < i - 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) +
        ((pa N' a (mz i hi) : DefiniteUnitaryGroup.Ew E u) * pa M' (mz i hi) b + (pa N' a (mo i hi) : DefiniteUnitaryGroup.Ew E u) * pa M' (mo i hi) b)) *
      (if b.val < i + 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [mul_ent _ _ (fun a b => (pa N' a b : DefiniteUnitaryGroup.Ew E u)) (fun a b => (pa M' a b : DefiniteUnitaryGroup.Ew E u)) _ _
    (upR_val_apply_eq_pa hl _ N') (upR_val_apply_eq_pa hl _ M')]
  have hmz := index_val_eq_pred hi; have hmo := index_val_eq_self hi
  have h0 : ∀ c ∈ (Finset.univ : Finset Ixh), c ≠ mz i hi ∧ c ≠ mo i hi →
      (pa N' a c : DefiniteUnitaryGroup.Ew E u) * (if c.val < i - 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) * (pa M' c b : DefiniteUnitaryGroup.Ew E u) = 0 := by
    intro c _ hc
    have h1 : c.val ≠ i - 1 := fun e => hc.1 (Fin.ext e)
    have h2 : c.val ≠ i := fun e => hc.2 (Fin.ext e)
    by_cases h : c.val < i - 1
    · rw [pa_eq_zero_of_not_across_cut N' (show ¬ (a.val < i - 1 ∧ i - 1 ≤ c.val) by omega)]; simp
    · rw [pa_eq_zero_of_not_across_cut M' (show ¬ (c.val < i + 1 ∧ i + 1 ≤ b.val) by omega)]; simp
  rw [Finset.sum_eq_add (mz i hi) (mo i hi) (fun e => by have := congrArg Fin.val e; omega) h0 (by simp) (by simp)]
  have e1 : ¬ ((mz i hi).val < i - 1) := by omega
  have e2 : ¬ ((mo i hi).val < i - 1) := by omega
  simp only [e1, e2, if_false, mul_one]

include hi1 hi in
theorem upR_mul_upR_eq_zero_of_lt (N' : PairAcrossCut (i - 1) → Fin l) (M' : PairAcrossCut (i + 1) → Fin l) {a b : Ixh} (h : b.val < a.val) :
    (upR u l hl (i - 1) N' * upR u l hl (i + 1) M').val a b = 0 := by
  have hmz := index_val_eq_pred hi; have hmo := index_val_eq_self hi
  rw [upR_pred_mul_upR_succ_val_apply hl hi1 hi, if_neg (fun e => by rw [e] at h; omega), pa_eq_zero_of_not_across_cut M' (by omega), pa_eq_zero_of_not_across_cut N' (by omega)]
  by_cases ha : a.val < i - 1
  · rw [pa_eq_zero_of_not_across_cut M' (a := mz i hi) (by omega), pa_eq_zero_of_not_across_cut M' (a := mo i hi) (by omega)]; simp
  · rw [pa_eq_zero_of_not_across_cut N' (b := mz i hi) (by omega), pa_eq_zero_of_not_across_cut N' (b := mo i hi) (by omega)]; simp

include hi1 hi in
theorem upR_mul_upR_apply_of_col_lt (N' : PairAcrossCut (i - 1) → Fin l) (M' : PairAcrossCut (i + 1) → Fin l) {a c : Ixh} (hc : c.val < i - 1) :
    (upR u l hl (i - 1) N' * upR u l hl (i + 1) M').val a c = if a = c then (l : DefiniteUnitaryGroup.Ew E u) ^ 2 else 0 := by
  have hmz := index_val_eq_pred hi; have hmo := index_val_eq_self hi
  rw [upR_pred_mul_upR_succ_val_apply hl hi1 hi, pa_eq_zero_of_not_across_cut M' (by omega), pa_eq_zero_of_not_across_cut N' (by omega), pa_eq_zero_of_not_across_cut M' (a := mz i hi) (by omega),
    pa_eq_zero_of_not_across_cut M' (a := mo i hi) (by omega)]
  have h1 : c.val < i + 1 := by omega
  by_cases e : a = c
  · subst e; simp only [if_true, hc, h1]; simp; ring
  · simp [e, h1]

variable (u) in
def cor (τ : Ixh → Fin 3) (i : ℕ) (y : Ixh → Ixh → ℕ) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) :=
  Matrix.of fun a b => if a.val < i - 1 ∧ i + 1 ≤ b.val ∧ τ a = τ b then -((y a b : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0

omit hi1 hi in
theorem cor_sq (τ : Ixh → Fin 3) (y : Ixh → Ixh → ℕ) : cor u τ i y * cor u τ i y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c.val < i - 1
  · have : ¬ (a.val < i - 1 ∧ i + 1 ≤ c.val ∧ τ a = τ c) := fun h' => by omega
    unfold cor; rw [Matrix.of_apply, if_neg this, zero_mul]
  · have : ¬ (c.val < i - 1 ∧ i + 1 ≤ b.val ∧ τ c = τ b) := fun h' => hc h'.1
    unfold cor; rw [Matrix.of_apply (f := fun a b => _) c b, if_neg this, mul_zero]

omit hi1 hi in
theorem cor_up (τ : Ixh → Fin 3) (y : Ixh → Ixh → ℕ) (a b : Ixh) (h : b ≤ a) : cor u τ i y a b = 0 := by
  have : ¬ (a.val < i - 1 ∧ i + 1 ≤ b.val ∧ τ a = τ b) := fun h' => by rw [Fin.le_def] at h; omega
  unfold cor; rw [Matrix.of_apply, if_neg this]

omit hi1 hi in
theorem cor_int (τ : Ixh → Fin 3) (y : Ixh → Ixh → ℕ) (a b : Ixh) : Valued.v (cor u τ i y a b) ≤ 1 := by
  unfold cor; rw [Matrix.of_apply]; split_ifs
  · rw [Valuation.map_neg]; exact valued_natCast_le_one_local _
  · simp

include hi1 hi in
theorem val_cor_eq_upR_mul_upR_add (τ : Ixh → Fin 3) (y : Ixh → Ixh → ℕ) (N' : PairAcrossCut (i - 1) → Fin l) (M' : PairAcrossCut (i + 1) → Fin l)
    (a b : Ixh) :
    (upR u l hl (i - 1) N' * upR u l hl (i + 1) M' * LeviRepresentativeEntries.sqU u (cor u τ i y) (cor_sq τ y)).val a b =
      (upR u l hl (i - 1) N' * upR u l hl (i + 1) M').val a b + (l : DefiniteUnitaryGroup.Ew E u) ^ 2 * cor u τ i y a b := by
  rw [Units.val_mul (upR u l hl (i - 1) N' * upR u l hl (i + 1) M')]
  show ((upR u l hl (i - 1) N' * upR u l hl (i + 1) M').val * (1 + cor u τ i y)) a b = _
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single a]
  · by_cases ha : a.val < i - 1
    · rw [upR_mul_upR_apply_of_col_lt hl hi1 hi N' M' ha, if_pos rfl]
    · have : cor u τ i y a b = 0 := by unfold cor; rw [Matrix.of_apply, if_neg (fun h' => ha h'.1)]
      rw [this, mul_zero, mul_zero]
  · intro c _ hc
    by_cases h : c.val < i - 1
    · rw [upR_mul_upR_apply_of_col_lt hl hi1 hi N' M' h, if_neg (Ne.symm hc), zero_mul]
    · have : cor u τ i y c b = 0 := by unfold cor; rw [Matrix.of_apply, if_neg (fun h' => h h'.1)]
      rw [this, mul_zero]
  · simp

include hi1 hi in
theorem assemble (h : LevelDoubleCosetDecomposition) (hJ : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) (hd : DegOne u l) {τ : Ixh → Fin 3} {A : Type}
    [AddCommGroup A] {F : LocalGL₃ u → A} (hF : LevInv τ F) (hK : IsRightInvariantUnder (ParahoricSubgroup u l hl sAll) F) {g : LocalGL₃ u}
    (hg : InPar τ g) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) (hq : q ∈ iR τ i) (X : LocalGL₃ u)
    (hX : InPar τ X) (y : Ixh → Ixh → ℕ)
    (he : ∀ a b, (τ a = τ b ∨ b ≤ a) → X.val a b =
      (upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2).val a b + (l : DefiniteUnitaryGroup.Ew E u) ^ 2 * cor u τ i y a b) :
    F (g * X) = F (g * upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2) := by
  simp only [iR, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hk : LeviRepresentativeEntries.sqU u (cor u τ i y) (cor_sq τ y) ∈ ParahoricSubgroup u l hl sAll :=
    LeviRepresentativeEntries.squareZero_unipotent_mem_iwahori hl h hd _ _ (cor_up τ y) (cor_int τ y)
  have hR : InPar τ (upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2) :=
    LeviRepresentativeEntries.inPar_mul u l hl hJ hd ((hO E u l hl hd τ _ q.1).1 hq.1) ((hO E u l hl hd τ _ q.2).1 hq.2)
  have hS : InPar τ (LeviRepresentativeEntries.sqU u (cor u τ i y) (cor_sq τ y)) := fun a b hab => by
    show (1 + cor u τ i y) a b = 0
    have hne : a ≠ b := fun e => by rw [e] at hab; exact lt_irrefl _ hab
    have : ¬ (a.val < i - 1 ∧ i + 1 ≤ b.val ∧ τ a = τ b) := fun h' => ne_of_lt hab h'.2.2.symm
    rw [Matrix.add_apply, Matrix.one_apply_ne hne]; unfold cor; rw [Matrix.of_apply, if_neg this, add_zero]
  have hX' := LeviRepresentativeEntries.inPar_mul u l hl hJ hd hR hS
  have e2 : ∀ a b, (τ a = τ b ∨ b ≤ a) → X.val a b =
      (upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2 * LeviRepresentativeEntries.sqU u (cor u τ i y) (cor_sq τ y)).val a b :=
    fun a b hab => by rw [he a b hab, val_cor_eq_upR_mul_upR_add hl hi1 hi]
  have low : ∀ a b : Ixh, b < a →
      (upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2 * LeviRepresentativeEntries.sqU u (cor u τ i y) (cor_sq τ y)).val a b = 0 :=
    fun a b hab => by rw [val_cor_eq_upR_mul_upR_add hl hi1 hi, upR_mul_upR_eq_zero_of_lt hl hi1 hi _ _ hab, cor_up τ y a b hab.le]; simp
  have hdet : X.val.det =
      (upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2 * LeviRepresentativeEntries.sqU u (cor u τ i y) (cor_sq τ y)).val.det := by
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => (e2 a b (Or.inr (le_of_lt hab))).trans (low a b hab)),
      Matrix.det_of_isUpperTriangular (fun a b hab => low a b hab)]
    exact Finset.prod_congr rfl fun a _ => e2 a a (Or.inr le_rfl)
  rw [LeviRepresentativeEntries.lev_eq hl hJ hd hF hg hX hX' (fun a b hab => e2 a b (Or.inl hab)) (by rw [hdet]), ← mul_assoc,
    ← mul_assoc]
  exact hK _ _ hk

end FirstCaseAssembly
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace FirstCaseEntries
open IwahoriModel (Rank LocalGL₃ DegOne)
open OrdinaryParameterMatrix FirstIndexBijection FirstCaseAssembly
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)
variable {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r)

omit hl in
theorem lt_pred_or_eq_mz_or_eq_mo_or_gt (x : Ixh) : x.val < i - 1 ∨ x = mz i hi ∨ x = mo i hi ∨ i < x.val := by
  rcases (show x.val < i - 1 ∨ x.val = i - 1 ∨ x.val = i ∨ i < x.val by omega) with h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl (Fin.ext h)), Or.inr (Or.inr (Or.inl (Fin.ext h))), Or.inr (Or.inr (Or.inr h))]

include hi1 in
theorem upR_swap_upR_swap_entries (N M : PairAcrossCut i → Fin l) (a b : Ixh) :
    (upR u l hl i N * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i M * localPermutationMatrix₂ u (adjacentTransposition i))).val a b =
      ((if a = b then (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) else 0) +
        (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) * (pa M (adjacentTransposition i a) (adjacentTransposition i b) : DefiniteUnitaryGroup.Ew E u) +
        (pa N a b : DefiniteUnitaryGroup.Ew E u) * (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) +
        (pa N a (mo i hi) : DefiniteUnitaryGroup.Ew E u) * pa M (mz i hi) (adjacentTransposition i b)) *
      (if (adjacentTransposition i b).val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [mul_ent _ _ (fun a b => (pa N a b : DefiniteUnitaryGroup.Ew E u)) (fun c b => (pa M (adjacentTransposition i c) (adjacentTransposition i b) : DefiniteUnitaryGroup.Ew E u)) _
    (fun b => if (adjacentTransposition i b).val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) (upR_val_apply_eq_pa hl _ N) (conj_pa hl i M)]
  have hmo := index_val_eq_self hi
  have hmo' : ¬ (mo i hi).val < i := by omega
  rw [Finset.sum_eq_single (mo i hi)]
  · rw [adjacentTransposition_of_eq hi1 hi hmo]; simp [hmo']
  · intro c _ hc
    have h2 : c.val ≠ i := fun e => hc (Fin.ext e)
    by_cases h : c.val < i
    · rw [pa_eq_zero_of_not_across_cut N (show ¬ (a.val < i ∧ i ≤ c.val) by omega)]; simp
    · rw [adjacentTransposition_of_ne_of_ne hi1 hi (show c.val ≠ i - 1 by omega) h2, pa_eq_zero_of_not_across_cut M (show ¬ (c.val < i ∧ i ≤ (adjacentTransposition i b).val) by omega)]
      simp
  · simp

variable (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l))
include hi1

theorem tA1 : pa (thA hl i hi ν q).1 (mz i hi) (mo i hi) = ν.val := by
  rw [paramMatrix_of_across _ (show (mz i hi).val < i ∧ i ≤ (mo i hi).val by simp [mz, mo]; omega)]
  simp only [thA, mz, mo, if_true]

theorem tB1 : pa (thA hl i hi ν q).2 (mz i hi) (mo i hi) = 0 := by
  rw [paramMatrix_of_across _ (show (mz i hi).val < i ∧ i ≤ (mo i hi).val by simp [mz, mo]; omega)]
  simp only [thA, mz, mo, if_true]; exact mk_zero hl

theorem tA2 {b : Ixh} (hb : i < b.val) : pa (thA hl i hi ν q).1 (mz i hi) b = pa q.2 (mz i hi) b := by
  rw [paramMatrix_of_across _ (show (mz i hi).val < i ∧ i ≤ b.val by simp [mz]; omega)]
  simp only [thA, mz, if_true, if_neg (show b.val ≠ i by omega), mk_val]
  exact Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)

theorem tB2 {b : Ixh} (hb : i < b.val) : pa (thA hl i hi ν q).2 (mz i hi) b = pa q.2 (mo i hi) b := by
  rw [paramMatrix_of_across _ (show (mz i hi).val < i ∧ i ≤ b.val by simp [mz]; omega)]
  simp only [thA, mz, if_true, if_neg (show b.val ≠ i by omega), mk_val]
  exact Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)

theorem tA3 {a : Ixh} (ha : a.val < i - 1) : pa (thA hl i hi ν q).1 a (mo i hi) = pa q.1 a (mo i hi) := by
  rw [paramMatrix_of_across _ (show a.val < i ∧ i ≤ (mo i hi).val by simp [mo]; omega)]
  simp only [thA, mo, if_true, if_neg (show a.val ≠ i - 1 by omega), mk_val]
  exact Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)

theorem tB3 {a : Ixh} (ha : a.val < i - 1) : pa (thA hl i hi ν q).2 a (mo i hi) = pa q.1 a (mz i hi) := by
  rw [paramMatrix_of_across _ (show a.val < i ∧ i ≤ (mo i hi).val by simp [mo]; omega)]
  simp only [thA, mo, if_true, if_neg (show a.val ≠ i - 1 by omega), mk_val]
  exact Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)

theorem tA4 {a b : Ixh} (ha : a.val < i - 1) (hb : i < b.val) : pa (thA hl i hi ν q).1 a b =
    (pa q.1 a b + l * pa q.2 a b + pa q.1 a (mz i hi) * pa q.2 (mz i hi) b) % l := by
  rw [paramMatrix_of_across _ (show a.val < i ∧ i ≤ b.val by omega)]
  simp only [thA, if_neg (show a.val ≠ i - 1 by omega), if_neg (show b.val ≠ i by omega), mk_val]

theorem tB4 {a b : Ixh} (ha : a.val < i - 1) (hb : i < b.val) : pa (thA hl i hi ν q).2 a b =
    (pa q.1 a b + l * pa q.2 a b + pa q.1 a (mz i hi) * pa q.2 (mz i hi) b) / l % l := by
  rw [paramMatrix_of_across _ (show a.val < i ∧ i ≤ b.val by omega)]
  simp only [thA, if_neg (show a.val ≠ i - 1 by omega), if_neg (show b.val ≠ i by omega), mk_val]

variable (l) in
def yA (hi : i < 2 * Rank.r) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) (a b : Ixh) : ℕ :=
  (pa q.1 a b + l * pa q.2 a b + pa q.1 a (mz i hi) * pa q.2 (mz i hi) b) / l ^ 2

theorem val_apply_eq_upR_mul_upR_add_sq_mul_cor (τ : Ixh → Fin 3) (hB : AtB τ i 0 2) (hq : q ∈ iR τ i) (a b : Ixh) (hab : τ a = τ b ∨ b ≤ a) :
    (upR u l hl i (thA hl i hi ν q).1 * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i (thA hl i hi ν q).2 * localPermutationMatrix₂ u (adjacentTransposition i))).val a b =
      (upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2).val a b + (l : DefiniteUnitaryGroup.Ew E u) ^ 2 * cor u τ i (yA l hi q) a b := by
  rw [upR_swap_upR_swap_entries hl hi1 hi, upR_pred_mul_upR_succ_val_apply hl hi1 hi]
  have hmz := index_val_eq_pred hi; have hmo := index_val_eq_self hi
  simp only [iR, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have h0 : τ (mz i hi) = 0 := (hB _).1 (by rw [hmz]; omega)
  have h2 : τ (mo i hi) = 2 := (hB _).2 rfl
  rcases hab.imp id Fin.le_def.mp with hab | hab <;>
  rcases lt_pred_or_eq_mz_or_eq_mo_or_gt hi a with ha | rfl | rfl | ha <;> rcases lt_pred_or_eq_mz_or_eq_mo_or_gt hi b with hb | rfl | rfl | hb <;>
  simp (disch := omega) only [hab, and_true, adjacentTransposition_of_eq_pred hi1 hi, adjacentTransposition_of_eq hi1 hi, adjacentTransposition_of_ne_of_ne hi1 hi, tA1 hl hi1 hi, tB1 hl hi1 hi, tA2 hl hi1 hi,
    tB2 hl hi1 hi, tA3 hl hi1 hi, tB3 hl hi1 hi, tA4 hl hi1 hi, tB4 hl hi1 hi, pa_eq_zero_of_not_across_cut, Fin.ext_iff, if_pos, if_neg,
    cor, Matrix.of_apply] <;>
  all_goals first
    | (exfalso; omega)
    | (simp; done)
    | (simp; ring1)
    | (exfalso; rw [h0, h2] at hab; exact absurd hab (by decide))
    | (rw [pa_eq_zero_of_admU hq.2 (show τ b < τ (mo i hi) by rw [← hab, h0, h2]; decide)]; simp; done)
    | (unfold yA
       have key := Nat.mod_add_div (pa q.1 a b + l * pa q.2 a b + pa q.1 a (mz i hi) * pa q.2 (mz i hi) b) (l * l)
       rw [Nat.mod_mul, ← sq] at key
       have := congrArg (Nat.cast (R := DefiniteUnitaryGroup.Ew E u)) key
       push_cast at this
       linear_combination this)

end FirstCaseEntries
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace FirstCasePointwise
open IwahoriModel (Rank LocalGL₃ DegOne)
open OrdinaryParameterMatrix FirstIndexBijection FirstCaseAssembly FirstCaseEntries
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem ptA (h : LevelDoubleCosetDecomposition) (hJ : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) (hd : DegOne u l) (τ : Ixh → Fin 3) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i < 2 * Rank.r) (hB : AtB τ i 0 2) {A : Type} [AddCommGroup A] (F : LocalGL₃ u → A) (hF : LevInv τ F)
    (hK : IsRightInvariantUnder (ParahoricSubgroup u l hl sAll) F) (g : LocalGL₃ u) (hg : InPar τ g) (ν : Fin l) (q) (hq : q ∈ iR τ i) :
    F (g * upR u l hl i (thA hl i hi ν q).1 * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i (thA hl i hi ν q).2 * localPermutationMatrix₂ u (adjacentTransposition i))) =
      F (g * upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2) := by
  have hm := firstIndexMap_mem hl hi1 hi τ hB ν q hq
  simp only [iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hX1 : InPar τ (upR u l hl i (thA hl i hi ν q).1) := (hO E u l hl hd τ i _).1 hm.1
  have hX2' : InPar (τ ∘ adjacentTransposition i) (upR u l hl i (thA hl i hi ν q).2) := (hO E u l hl hd (τ ∘ adjacentTransposition i) i _).1 hm.2.1
  have hX2 : InPar τ (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i (thA hl i hi ν q).2 * localPermutationMatrix₂ u (adjacentTransposition i)) := fun a b hab => by
    rw [LeviRepresentativeEntries.permMatrix_mul_mul_permMatrix_val, adjacentTransposition_symm_apply]
    exact hX2' _ _ (by simp only [Function.comp_apply, adjacentTransposition_apply_apply₂]; exact hab)
  rw [mul_assoc]
  exact assemble hl hi1 hi h hJ hO hd hF hK hg q hq _ (LeviRepresentativeEntries.inPar_mul u l hl hJ hd hX1 hX2) (yA l hi q)
    (val_apply_eq_upR_mul_upR_add_sq_mul_cor hl hi1 hi ν q τ hB hq)

end FirstCasePointwise
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace SecondCasePatching
open IwahoriModel (Rank LocalGL₃ DegOne)
open OrdinaryParameterMatrix FirstIndexBijection
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem pa_eq_zero_of_not_across_cut₂ {j : ℕ} (N : PairAcrossCut j → Fin l) {a b : Ixh} (h : ¬ (a.val < j ∧ j ≤ b.val)) : pa N a b = 0 := by
  unfold pa; rw [dif_neg h]

theorem cutM_natCast_apply_eq_pa₂ {j : ℕ} (N : PairAcrossCut j → Fin l) (a b : Ixh) :
    cutMatrix j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) a b = (pa N a b : DefiniteUnitaryGroup.Ew E u) := by
  unfold cutMatrix pa; simp only [Matrix.of_apply]; split_ifs <;> simp

theorem upR_val_apply_eq_pa₂ (j : ℕ) (N : PairAcrossCut j → Fin l) (a b : Ixh) :
    (upR u l hl j N).val a b = ((if a = b then 1 else 0) + (pa N a b : DefiniteUnitaryGroup.Ew E u)) *
      (if b.val < j then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [LeviRepresentativeEntries.upperRep_val_apply, cutM_natCast_apply_eq_pa₂]

theorem mul_ent (A B : LocalGL₃ u) (P Y : Ixh → Ixh → DefiniteUnitaryGroup.Ew E u) (d1 d2 : Ixh → DefiniteUnitaryGroup.Ew E u)
    (hA : ∀ a b, A.val a b = ((if a = b then 1 else 0) + P a b) * d1 b)
    (hB : ∀ a b, B.val a b = ((if a = b then 1 else 0) + Y a b) * d2 b) (a b : Ixh) :
    (A * B).val a b = ((if a = b then d1 a else 0) + d1 a * Y a b + P a b * d1 b +
      ∑ c, P a c * d1 c * Y c b) * d2 b := by
  rw [Units.val_mul, Matrix.mul_apply]
  have e : ∀ c, A.val a c * B.val c b = ((if c = a then d1 a * ((if a = b then 1 else 0) + Y a b) else 0) +
      (if c = b then P a b * d1 b else 0) + P a c * d1 c * Y c b) * d2 b := by
    intro c; rw [hA, hB]
    by_cases h1 : c = a <;> by_cases h2 : c = b
    · subst h1; subst h2; simp; ring
    · subst h1; simp [h2]; ring
    · subst h2; simp [h1, Ne.symm h1]; ring
    · simp [h1, h2, Ne.symm h1]; ring
  rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem adjacentTransposition_apply_apply₃ (i : ℕ) (b : Ixh) : adjacentTransposition i (adjacentTransposition i b) = b := by
  unfold adjacentTransposition; split_ifs <;> simp [Equiv.swap_apply_self]

theorem adjacentTransposition_symm_apply₂ (i : ℕ) (a : Ixh) : (adjacentTransposition i).symm a = adjacentTransposition i a := (Equiv.symm_apply_eq _).2 (adjacentTransposition_apply_apply₃ i a).symm

theorem conj_pa (i : ℕ) (M : PairAcrossCut i → Fin l) (c b : Ixh) :
    (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i M * localPermutationMatrix₂ u (adjacentTransposition i)).val c b = ((if c = b then 1 else 0) +
      (pa M (adjacentTransposition i c) (adjacentTransposition i b) : DefiniteUnitaryGroup.Ew E u)) * (if (adjacentTransposition i b).val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [LeviRepresentativeEntries.permMatrix_mul_mul_permMatrix_val, adjacentTransposition_symm_apply₂, upR_val_apply_eq_pa₂]
  simp only [(adjacentTransposition i).injective.eq_iff]

theorem v_nat (k : ℕ) : Valued.v ((k : ℕ) : DefiniteUnitaryGroup.Ew E u) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact Valuation.map_add_le _ ih (by simp)

include hl in
theorem patch (h : LevelDoubleCosetDecomposition) (hJ : JumpNormalFormRotation) (hd : DegOne u l) {τ : Ixh → Fin 3} {A : Type} [AddCommGroup A]
    {F : LocalGL₃ u → A} (hF : LevInv τ F) (hK : IsRightInvariantUnder (ParahoricSubgroup u l hl sAll) F) {g X X' : LocalGL₃ u} (hg : InPar τ g)
    (hX : InPar τ X) (hX' : InPar τ X') (i : ℕ)
    (e1 : ∀ a b : Ixh, ¬ (a.val + 1 < i ∧ i < b.val) → (τ a = τ b ∨ b < a) → X.val a b = X'.val a b)
    (e2 : ∀ a b : Ixh, a.val + 1 < i → i < b.val → ∃ k : ℕ, X'.val a b = X.val a b + (l : DefiniteUnitaryGroup.Ew E u) ^ 2 * k)
    (e3 : ∀ a c : Ixh, c.val + 1 < i → X'.val a c = if a = c then (l : DefiniteUnitaryGroup.Ew E u) ^ 2 else 0)
    (e4 : ∀ a b : Ixh, b < a → X'.val a b = 0) :
    F (g * X) = F (g * X') := by
  choose k hk using e2
  let C : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) := Matrix.of fun a b =>
    if hab : a.val + 1 < i ∧ i < b.val then -((k a b hab.1 hab.2 : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0
  have hC0 : ∀ a b : Ixh, ¬ (a.val + 1 < i ∧ i < b.val) → C a b = 0 := fun a b hab => by
    simp only [C, Matrix.of_apply, dif_neg hab]
  have hCC : C * C = 0 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : a.val + 1 < i ∧ i < c.val
    · rw [hC0 c b (fun h2 => by omega), mul_zero]
    · rw [hC0 a c h1, zero_mul]
  have hup : ∀ a b : Ixh, b ≤ a → C a b = 0 := fun a b hab =>
    hC0 a b (fun h' => by rw [Fin.le_def] at hab; omega)
  have hint : ∀ a b : Ixh, Valued.v (C a b) ≤ 1 := by
    intro a b
    by_cases hab : a.val + 1 < i ∧ i < b.val
    · simp only [C, Matrix.of_apply, dif_pos hab, Valuation.map_neg]; exact v_nat _
    · rw [hC0 a b hab]; simp
  have hKm := LeviRepresentativeEntries.squareZero_unipotent_mem_iwahori hl h hd C hCC hup hint
  have hXK : ∀ a b : Ixh, (X' * LeviRepresentativeEntries.sqU u C hCC).val a b =
      if a.val + 1 < i ∧ i < b.val then X.val a b else X'.val a b := by
    intro a b
    rw [Units.val_mul]
    show (X'.val * (1 + C)) a b = _
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single a]
    · split_ifs with hab
      · rw [e3 a a hab.1, if_pos rfl]
        simp only [C, Matrix.of_apply, dif_pos hab]
        rw [hk a b hab.1 hab.2]; ring
      · rw [hC0 a b hab, mul_zero, add_zero]
    · intro c _ hca
      by_cases hc : c.val + 1 < i
      · rw [e3 a c hc, if_neg (Ne.symm hca), zero_mul]
      · rw [hC0 c b (fun h' => hc h'.1), mul_zero]
    · simp
  have hIn : InPar τ (X' * LeviRepresentativeEntries.sqU u C hCC) := fun a b hab => by
    rw [hXK]; split_ifs
    · exact hX a b hab
    · exact hX' a b hab
  have hut : ∀ Y : LocalGL₃ u, (∀ a b : Ixh, b < a → Y.val a b = 0) → Y.val.det = ∏ a, Y.val a a :=
    fun Y hY => Matrix.det_of_isUpperTriangular (fun a b hab => hY a b hab)
  have hXu : ∀ a b : Ixh, b < a → X.val a b = 0 := fun a b hab => by
    rw [e1 a b (fun h' => by rw [Fin.lt_def] at hab; omega) (Or.inr hab)]; exact e4 a b hab
  have hKu : ∀ a b : Ixh, b < a → (X' * LeviRepresentativeEntries.sqU u C hCC).val a b = 0 := fun a b hab => by
    rw [hXK, if_neg (fun h' => by rw [Fin.lt_def] at hab; omega)]; exact e4 a b hab
  have hdg : ∀ a : Ixh, (X' * LeviRepresentativeEntries.sqU u C hCC).val a a = X.val a a := fun a => by
    rw [hXK, if_neg (fun h' => by omega)]; exact (e1 a a (fun h' => by omega) (Or.inl rfl)).symm
  calc F (g * X) = F (g * (X' * LeviRepresentativeEntries.sqU u C hCC)) := by
        refine LeviRepresentativeEntries.lev_eq hl hJ hd hF hg hX hIn (fun a b hab => ?_) ?_
        · rw [hXK]; split_ifs with h'
          · rfl
          · exact e1 a b h' (Or.inl hab)
        · rw [hut X hXu, hut _ hKu, Finset.prod_congr rfl fun a _ => hdg a]
    _ = F (g * X') := by rw [← mul_assoc]; exact hK _ _ hKm

end SecondCasePatching
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace SecondCaseEntries
open IwahoriModel (Rank LocalGL₃ DegOne)
open OrdinaryParameterMatrix FirstIndexBijection SecondCasePatching
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)
variable {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r)

include hi1 in
theorem xE (M N : PairAcrossCut i → Fin l) (a b : Ixh) :
    ((localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i M * localPermutationMatrix₂ u (adjacentTransposition i)) * upR u l hl i N).val a b =
      ((if a = b then (if (adjacentTransposition i a).val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) else 0) +
        (if (adjacentTransposition i a).val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) * (pa N a b : DefiniteUnitaryGroup.Ew E u) +
        (pa M (adjacentTransposition i a) (adjacentTransposition i b) : DefiniteUnitaryGroup.Ew E u) * (if (adjacentTransposition i b).val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) +
        (pa M (adjacentTransposition i a) (mo i hi) : DefiniteUnitaryGroup.Ew E u) * (pa N (mz i hi) b : DefiniteUnitaryGroup.Ew E u)) *
      (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [mul_ent _ _ (fun a b => (pa M (adjacentTransposition i a) (adjacentTransposition i b) : DefiniteUnitaryGroup.Ew E u)) (fun a b => (pa N a b : DefiniteUnitaryGroup.Ew E u)) _ _
    (conj_pa hl i M) (upR_val_apply_eq_pa₂ hl i N), Fintype.sum_eq_single (mz i hi)]
  · have e0 : ¬ (mo i hi).val < i := by simp only [mo]; omega
    rw [adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl]; simp only [e0, if_false, mul_one]
  · intro c hc
    by_cases h1 : c.val < i
    · rw [adjacentTransposition_of_ne_of_ne hi1 hi (fun e => hc (Fin.ext e)) (by omega), pa_eq_zero_of_not_across_cut₂ M (fun h => by omega)]; simp
    · rw [pa_eq_zero_of_not_across_cut₂ N (fun h => h1 h.1)]; simp

include hi1 in
theorem xE' (N' : PairAcrossCut (i - 1) → Fin l) (M' : PairAcrossCut (i + 1) → Fin l) (a b : Ixh) :
    (upR u l hl (i - 1) N' * upR u l hl (i + 1) M').val a b =
      ((if a = b then (if a.val < i - 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) else 0) +
        (if a.val < i - 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) * (pa M' a b : DefiniteUnitaryGroup.Ew E u) +
        (pa N' a b : DefiniteUnitaryGroup.Ew E u) * (if b.val < i - 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) +
        ((pa N' a (mz i hi) : DefiniteUnitaryGroup.Ew E u) * (pa M' (mz i hi) b : DefiniteUnitaryGroup.Ew E u) +
          (pa N' a (mo i hi) : DefiniteUnitaryGroup.Ew E u) * (pa M' (mo i hi) b : DefiniteUnitaryGroup.Ew E u))) *
      (if b.val < i + 1 then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [mul_ent _ _ (fun a b => (pa N' a b : DefiniteUnitaryGroup.Ew E u)) (fun a b => (pa M' a b : DefiniteUnitaryGroup.Ew E u)) _ _
    (upR_val_apply_eq_pa₂ hl (i - 1) N') (upR_val_apply_eq_pa₂ hl (i + 1) M'),
    Fintype.sum_eq_add (mz i hi) (mo i hi) (fun e => by have := congrArg Fin.val e; simp [mz, mo] at this; omega)]
  · have e0 : ¬ (mz i hi).val < i - 1 := by simp [mz]
    have e1 : ¬ (mo i hi).val < i - 1 := by simp only [mo]; omega
    simp only [e0, e1, if_false, mul_one]
  · intro c hc
    have h1 : c.val ≠ i - 1 := fun e => hc.1 (Fin.ext e)
    have h2 : c.val ≠ i := fun e => hc.2 (Fin.ext e)
    by_cases h3 : c.val < i
    · rw [pa_eq_zero_of_not_across_cut₂ N' (fun h => by omega)]; simp
    · rw [pa_eq_zero_of_not_across_cut₂ M' (fun h => by omega)]; simp

section thb
variable (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l))
include hi1

theorem cz : (mz i hi).val < i ∧ i ≤ (mo i hi).val := by simp only [mz, mo]; omega

theorem pa_thB_fst_eq_zero : pa (thB hl i hi ν q).1 (mz i hi) (mo i hi) = 0 := by
  rw [paramMatrix_of_across _ (cz hi1 hi)]; simp [thB, mz, mo, mk_val]

theorem pa_thB_snd_eq : pa (thB hl i hi ν q).2 (mz i hi) (mo i hi) = ν.val := by
  rw [paramMatrix_of_across _ (cz hi1 hi)]; simp [thB, mz, mo]

theorem pa_thB_fst_mz_of_lt {b : Ixh} (hb : i < b.val) : pa (thB hl i hi ν q).1 (mz i hi) b = pa q.2 (mo i hi) b := by
  have h : (mz i hi).val < i ∧ i ≤ b.val := by simp only [mz]; omega
  have hb' : b.val ≠ i := by omega
  rw [paramMatrix_of_across _ h]; simp [thB, mz, hb', mk_val, Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)]

theorem pa_thB_snd_mz_of_lt {b : Ixh} (hb : i < b.val) : pa (thB hl i hi ν q).2 (mz i hi) b = pa q.2 (mz i hi) b := by
  have h : (mz i hi).val < i ∧ i ≤ b.val := by simp only [mz]; omega
  have hb' : b.val ≠ i := by omega
  rw [paramMatrix_of_across _ h]; simp [thB, mz, hb', mk_val, Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)]

theorem pa_thB_fst_mo_of_succ_lt {a : Ixh} (ha : a.val + 1 < i) : pa (thB hl i hi ν q).1 a (mo i hi) = pa q.1 a (mz i hi) := by
  have h : a.val < i ∧ i ≤ (mo i hi).val := by simp only [mo]; omega
  have ha' : a.val ≠ i - 1 := by omega
  rw [paramMatrix_of_across _ h]; simp [thB, mo, ha', mk_val, Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)]

theorem pa_thB_snd_mo_of_succ_lt {a : Ixh} (ha : a.val + 1 < i) : pa (thB hl i hi ν q).2 a (mo i hi) = pa q.1 a (mo i hi) := by
  have h : a.val < i ∧ i ≤ (mo i hi).val := by simp only [mo]; omega
  have ha' : a.val ≠ i - 1 := by omega
  rw [paramMatrix_of_across _ h]; simp [thB, mo, ha', mk_val, Nat.mod_eq_of_lt (pa_lt_of_ne_zero hl _ _ _)]

theorem pa_thB_fst_eq_mod {a b : Ixh} (ha : a.val + 1 < i) (hb : i < b.val) : pa (thB hl i hi ν q).1 a b =
    (pa q.1 a b + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b) % l := by
  have h : a.val < i ∧ i ≤ b.val := by omega
  have ha' : a.val ≠ i - 1 := by omega
  have hb' : b.val ≠ i := by omega
  rw [paramMatrix_of_across _ h]; simp [thB, ha', hb', mk_val]

theorem pa_thB_snd_eq_div_mod {a b : Ixh} (ha : a.val + 1 < i) (hb : i < b.val) : pa (thB hl i hi ν q).2 a b =
    (pa q.1 a b + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b) / l % l := by
  have h : a.val < i ∧ i ≤ b.val := by omega
  have ha' : a.val ≠ i - 1 := by omega
  have hb' : b.val ≠ i := by omega
  rw [paramMatrix_of_across _ h]; simp [thB, ha', hb', mk_val]

end thb

end SecondCaseEntries
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace SecondCaseDigits
open IwahoriModel (Rank LocalGL₃ DegOne)
open OrdinaryParameterMatrix FirstIndexBijection SecondCasePatching SecondCaseEntries
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)
variable {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r)

theorem pz {j : ℕ} (N : PairAcrossCut j → Fin l) {a b : Ixh} (h : ¬ (a.val < j ∧ j ≤ b.val)) :
    ((pa N a b : ℕ) : DefiniteUnitaryGroup.Ew E u) = 0 := by
  rw [pa_eq_zero_of_not_across_cut₂ N h]; simp

theorem dig (l x : ℕ) : x % l + l * (x / l % l) + l ^ 2 * (x / l ^ 2) = x := by
  rw [sq, ← Nat.div_div_eq_div_mul]
  have h1 := Nat.mod_add_div x l
  have h2 := Nat.mod_add_div (x / l) l
  calc x % l + l * (x / l % l) + l * l * (x / l / l) = x % l + l * (x / l % l + l * (x / l / l)) := by ring
    _ = x := by rw [h2, h1]

variable (u) in
def LeftCosetProduct (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) : LocalGL₃ u :=
  (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i (thB hl i hi ν q).1 * localPermutationMatrix₂ u (adjacentTransposition i)) * upR u l hl i (thB hl i hi ν q).2

variable (u) in
def RightCosetProduct (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l)) : LocalGL₃ u :=
  upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2

section ents
variable (ν : Fin l) (q : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l))
include hi1 hi

theorem e3 (a c : Ixh) (hc : c.val + 1 < i) :
    (RightCosetProduct u hl q).val a c = if a = c then (l : DefiniteUnitaryGroup.Ew E u) ^ 2 else 0 := by
  rw [RightCosetProduct, xE' hl hi1 hi, pz q.2 (a := a) (b := c) (by omega), pz q.1 (a := a) (b := c) (by omega),
    pz q.2 (a := mz i hi) (b := c) (by omega), pz q.2 (a := mo i hi) (b := c) (by omega),
    if_pos (show c.val < i + 1 by omega)]
  by_cases hac : a = c
  · subst hac; rw [if_pos (show a.val < i - 1 by omega)]; simp; ring
  · simp [hac]

theorem e4 (a b : Ixh) (hab : b < a) : (RightCosetProduct u hl q).val a b = 0 := by
  have h := Fin.lt_def.1 hab
  have hne : a ≠ b := fun e => by subst e; omega
  rw [RightCosetProduct, xE' hl hi1 hi, if_neg hne, pz q.2 (a := a) (b := b) (by omega), pz q.1 (a := a) (b := b) (by omega)]
  rcases Nat.lt_or_ge a.val (i - 1) with h1 | h1
  · rw [pz q.2 (a := mz i hi) (b := b) (by simp only [mz]; omega), pz q.2 (a := mo i hi) (b := b) (by simp only [mo]; omega)]
    simp
  · rw [pz q.1 (a := a) (b := mz i hi) (by omega), pz q.1 (a := a) (b := mo i hi) (by omega)]
    simp

theorem e2 (a b : Ixh) (ha : a.val + 1 < i) (hb : i < b.val) :
    ∃ k : ℕ, (RightCosetProduct u hl q).val a b = (LeftCosetProduct u hl hi ν q).val a b + (l : DefiniteUnitaryGroup.Ew E u) ^ 2 * k := by
  refine ⟨(pa q.1 a b + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b) / l ^ 2, ?_⟩
  have hne : a ≠ b := fun e => by subst e; omega
  rw [RightCosetProduct, LeftCosetProduct, xE hl hi1 hi, xE' hl hi1 hi, adjacentTransposition_of_ne_of_ne hi1 hi (a := a) (by omega) (by omega),
    adjacentTransposition_of_ne_of_ne hi1 hi (a := b) (by omega) (by omega), if_neg hne, if_neg hne, pa_thB_fst_mo_of_succ_lt hl hi1 hi ν q ha,
    pa_thB_snd_mz_of_lt hl hi1 hi ν q hb, pa_thB_fst_eq_mod hl hi1 hi ν q ha hb, pa_thB_snd_eq_div_mod hl hi1 hi ν q ha hb,
    if_pos (show a.val < i by omega), if_neg (show ¬ b.val < i by omega), if_pos (show a.val < i - 1 by omega),
    if_neg (show ¬ b.val < i - 1 by omega), if_neg (show ¬ b.val < i + 1 by omega)]
  have h := dig l (pa q.1 a b + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b)
  have h' : (((pa q.1 a b + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b) % l : ℕ) : DefiniteUnitaryGroup.Ew E u) +
      l * (((pa q.1 a b + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b) / l % l : ℕ) : DefiniteUnitaryGroup.Ew E u) +
      l ^ 2 * (((pa q.1 a b + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b) / l ^ 2 : ℕ) : DefiniteUnitaryGroup.Ew E u) =
      (pa q.1 a b : DefiniteUnitaryGroup.Ew E u) + l * pa q.2 a b + pa q.1 a (mo i hi) * pa q.2 (mo i hi) b := by
    exact_mod_cast h
  linear_combination -h'

theorem cls (a : Ixh) : a.val + 1 < i ∨ a = mz i hi ∨ a = mo i hi ∨ i < a.val := by
  rcases (show a.val + 1 < i ∨ a.val = i - 1 ∨ a.val = i ∨ i < a.val by omega) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr h))

theorem vz : (mz i hi).val = i - 1 := rfl
theorem vo : (mo i hi).val = i := rfl

theorem c0 (a b : Ixh) (hb : b.val + 1 < i) : (LeftCosetProduct u hl hi ν q).val a b = (RightCosetProduct u hl q).val a b := by
  rw [LeftCosetProduct, RightCosetProduct, xE hl hi1 hi, xE' hl hi1 hi, adjacentTransposition_of_ne_of_ne hi1 hi (a := b) (by omega) (by omega),
    pz (thB hl i hi ν q).2 (a := a) (b := b) (by omega), pz (thB hl i hi ν q).1 (a := adjacentTransposition i a) (b := b) (by omega),
    pz (thB hl i hi ν q).2 (a := mz i hi) (b := b) (by omega), pz q.2 (a := a) (b := b) (by omega),
    pz q.1 (a := a) (b := b) (by omega), pz q.2 (a := mz i hi) (b := b) (by omega),
    pz q.2 (a := mo i hi) (b := b) (by omega), if_pos (show b.val < i by omega), if_pos (show b.val < i + 1 by omega)]
  by_cases hab : a = b
  · subst hab
    rw [adjacentTransposition_of_ne_of_ne hi1 hi (a := a) (by omega) (by omega), if_pos (show a.val < i by omega),
      if_pos (show a.val < i - 1 by omega)]
    simp
  · simp [hab]

theorem c1 (a : Ixh) : (LeftCosetProduct u hl hi ν q).val a (mz i hi) = (RightCosetProduct u hl q).val a (mz i hi) := by
  have n0 : ¬ (mo i hi).val < i := by simp only [mo]; omega
  have n1 : ¬ (mz i hi).val < i - 1 := by simp only [mz]; omega
  rw [LeftCosetProduct, RightCosetProduct, xE hl hi1 hi, xE' hl hi1 hi, adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl,
    pz (thB hl i hi ν q).2 (a := a) (b := mz i hi) (by simp only [mz]; omega),
    pz (thB hl i hi ν q).2 (a := mz i hi) (b := mz i hi) (by simp only [mz]; omega),
    pz q.2 (a := a) (b := mz i hi) (by simp only [mz]; omega),
    pz q.2 (a := mz i hi) (b := mz i hi) (by simp only [mz]; omega),
    pz q.2 (a := mo i hi) (b := mz i hi) (by simp only [mz]; omega),
    if_pos (show (mz i hi).val < i by simp only [mz]; omega), if_pos (show (mz i hi).val < i + 1 by simp only [mz]; omega),
    if_neg n0, if_neg n1]
  simp only [mul_zero, add_zero, mul_one]
  rcases cls hi1 hi a with ha | rfl | rfl | ha
  · have hne : a ≠ mz i hi := fun e => by rw [e, vz hi1 hi] at ha; omega
    rw [adjacentTransposition_of_ne_of_ne hi1 hi (a := a) (by omega) (by omega), pa_thB_fst_mo_of_succ_lt hl hi1 hi ν q ha, if_neg hne, if_neg hne]
  · rw [adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl, pz (thB hl i hi ν q).1 (a := mo i hi) (b := mo i hi) (by simp only [mo]; omega),
      pz q.1 (a := mz i hi) (b := mz i hi) (by simp only [mz]; omega), if_pos rfl, if_pos rfl, if_neg n0, if_neg n1]
  · have hne : mo i hi ≠ mz i hi := fun e => by have := congrArg Fin.val e; rw [vz hi1 hi, vo hi1 hi] at this; omega
    rw [adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl, pa_thB_fst_eq_zero hl hi1 hi ν q,
      pz q.1 (a := mo i hi) (b := mz i hi) (by simp only [mo, mz]; omega), if_neg hne, if_neg hne]
    simp
  · have hne : a ≠ mz i hi := fun e => by rw [e, vz hi1 hi] at ha; omega
    rw [adjacentTransposition_of_ne_of_ne hi1 hi (a := a) (by omega) (by omega), pz (thB hl i hi ν q).1 (a := a) (b := mo i hi) (by omega),
      pz q.1 (a := a) (b := mz i hi) (by omega), if_neg hne, if_neg hne]

theorem c2 (a : Ixh) (τ : Ixh → Fin 3) (hB : AtB τ i 0 2) (hq1 : IsUpperAdmissible τ q.1) (ht : τ a = τ (mo i hi) ∨ mo i hi < a) :
    (LeftCosetProduct u hl hi ν q).val a (mo i hi) = (RightCosetProduct u hl q).val a (mo i hi) := by
  have h0 : τ (mz i hi) = 0 := (hB _).1 (by simp only [mz]; omega)
  have h2 : τ (mo i hi) = 2 := (hB _).2 rfl
  have n0 : ¬ (mo i hi).val < i := by simp only [mo]; omega
  have n1 : ¬ (mo i hi).val < i - 1 := by simp only [mo]; omega
  have p0 : (mz i hi).val < i := by simp only [mz]; omega
  rw [LeftCosetProduct, RightCosetProduct, xE hl hi1 hi, xE' hl hi1 hi, adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl,
    pz (thB hl i hi ν q).1 (a := adjacentTransposition i a) (b := mz i hi) (by simp only [mz]; omega), pa_thB_snd_eq hl hi1 hi ν q,
    pz q.2 (a := a) (b := mo i hi) (by simp only [mo]; omega), pz q.2 (a := mz i hi) (b := mo i hi) (by simp only [mo]; omega),
    pz q.2 (a := mo i hi) (b := mo i hi) (by simp only [mo]; omega), if_pos p0, if_neg n0, if_neg n1,
    if_pos (show (mo i hi).val < i + 1 by simp only [mo]; omega)]
  simp only [mul_zero, add_zero, zero_mul, mul_one]
  rcases cls hi1 hi a with ha | rfl | rfl | ha
  · have hne : a ≠ mo i hi := fun e => by rw [e, vo hi1 hi] at ha; omega
    have hta : τ a = 2 := by
      rcases ht with e | e
      · rw [e, h2]
      · rw [Fin.lt_def, vo hi1 hi] at e; omega
    rw [adjacentTransposition_of_ne_of_ne hi1 hi (a := a) (by omega) (by omega), pa_thB_snd_mo_of_succ_lt hl hi1 hi ν q ha, pa_thB_fst_mo_of_succ_lt hl hi1 hi ν q ha,
      pa_eq_zero_of_admU hq1 (a := a) (b := mz i hi) (by rw [h0, hta]; decide), if_neg hne, if_neg hne,
      if_pos (show a.val < i by omega)]
    push_cast; ring
  · exfalso
    rcases ht with e | e
    · rw [h0, h2] at e; exact absurd e (by decide)
    · rw [Fin.lt_def, vo hi1 hi, vz hi1 hi] at e; omega
  · rw [adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl, pa_thB_fst_eq_zero hl hi1 hi ν q,
      pz (thB hl i hi ν q).2 (a := mo i hi) (b := mo i hi) (by simp only [mo]; omega),
      pz q.1 (a := mo i hi) (b := mo i hi) (by simp only [mo]; omega)]
    simp [p0, n1]
  · have hne : a ≠ mo i hi := fun e => by rw [e, vo hi1 hi] at ha; omega
    rw [adjacentTransposition_of_ne_of_ne hi1 hi (a := a) (by omega) (by omega), pz (thB hl i hi ν q).2 (a := a) (b := mo i hi) (by omega),
      pz (thB hl i hi ν q).1 (a := a) (b := mo i hi) (by omega), pz q.1 (a := a) (b := mo i hi) (by omega),
      if_neg hne, if_neg hne]
    simp

theorem c3 (a b : Ixh) (ha : ¬ a.val + 1 < i) (hb : i < b.val) :
    (LeftCosetProduct u hl hi ν q).val a b = (RightCosetProduct u hl q).val a b := by
  rw [LeftCosetProduct, RightCosetProduct, xE hl hi1 hi, xE' hl hi1 hi, adjacentTransposition_of_ne_of_ne hi1 hi (a := b) (by omega) (by omega),
    if_neg (show ¬ b.val < i by omega), if_neg (show ¬ b.val < i - 1 by omega), if_neg (show ¬ b.val < i + 1 by omega)]
  rcases cls hi1 hi a with ha' | rfl | rfl | ha'
  · exact absurd ha' ha
  · have hne : mz i hi ≠ b := fun e => by rw [← e, vz hi1 hi] at hb; omega
    rw [adjacentTransposition_of_eq_pred hi1 hi (a := mz i hi) rfl, pz (thB hl i hi ν q).1 (a := mo i hi) (b := b) (by simp only [mo]; omega),
      pz (thB hl i hi ν q).1 (a := mo i hi) (b := mo i hi) (by simp only [mo]; omega), pa_thB_snd_mz_of_lt hl hi1 hi ν q hb,
      pz q.1 (a := mz i hi) (b := b) (by simp only [mz]; omega), pz q.1 (a := mz i hi) (b := mz i hi) (by simp only [mz]; omega),
      pz q.1 (a := mz i hi) (b := mo i hi) (by simp only [mz]; omega), if_neg hne, if_neg hne,
      if_neg (show ¬ (mo i hi).val < i by simp only [mo]; omega), if_neg (show ¬ (mz i hi).val < i - 1 by simp only [mz]; omega)]
    simp
  · have hne : mo i hi ≠ b := fun e => by rw [← e, vo hi1 hi] at hb; omega
    rw [adjacentTransposition_of_eq hi1 hi (a := mo i hi) rfl, pa_thB_fst_mz_of_lt hl hi1 hi ν q hb, pa_thB_fst_eq_zero hl hi1 hi ν q,
      pz (thB hl i hi ν q).2 (a := mo i hi) (b := b) (by simp only [mo]; omega),
      pz q.1 (a := mo i hi) (b := b) (by simp only [mo]; omega), pz q.1 (a := mo i hi) (b := mz i hi) (by simp only [mo]; omega),
      pz q.1 (a := mo i hi) (b := mo i hi) (by simp only [mo]; omega), if_neg hne, if_neg hne,
      if_neg (show ¬ (mo i hi).val < i - 1 by simp only [mo]; omega)]
    simp
  · rw [adjacentTransposition_of_ne_of_ne hi1 hi (a := a) (by omega) (by omega), pz (thB hl i hi ν q).2 (a := a) (b := b) (by omega),
      pz (thB hl i hi ν q).1 (a := a) (b := b) (by omega), pz (thB hl i hi ν q).1 (a := a) (b := mo i hi) (by omega),
      pz q.2 (a := a) (b := b) (by omega), pz q.1 (a := a) (b := b) (by omega),
      pz q.1 (a := a) (b := mz i hi) (by omega), pz q.1 (a := a) (b := mo i hi) (by omega),
      if_neg (show ¬ a.val < i by omega), if_neg (show ¬ a.val < i - 1 by omega)]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

end ents

end SecondCaseDigits
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace SecondCasePointwise
open IwahoriModel (Rank LocalGL₃ DegOne)
open OrdinaryParameterMatrix FirstIndexBijection SecondCasePatching SecondCaseEntries SecondCaseDigits

section mem
variable [Rank] {l : ℕ} (hl : l ≠ 0)
variable {i : ℕ} (hi1 : 1 ≤ i) (hi : i < 2 * Rank.r)
include hi1 hi

theorem thB_mem_prod_of_mem_iR (τ : Ixh → Fin 3) (hB : AtB τ i 0 2) (ν : Fin l) (q) (hq : q ∈ iR τ i) :
    thB hl i hi ν q ∈ iS τ i ×ˢ iU τ i := by
  have h0 : τ (mz i hi) = 0 := (hB _).1 (by simp [mz]; omega)
  have h2 : τ (mo i hi) = 2 := (hB _).2 rfl
  simp only [iR, iU, iS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · simp only [thB]
    have hb : x.1.2.val ≠ i - 1 := by have := x.2; omega
    split_ifs with e1 e2 e3
    · exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_eq_pred hi1 hi e1, adjacentTransposition_of_ne_of_ne hi1 hi hb e2] at hx
      rw [pa_eq_zero_of_admU hq2 hx]; exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_eq hi1 hi e3, adjacentTransposition_of_ne_of_ne hi1 hi e1 (by have := x.2; omega)] at hx
      rw [pa_eq_zero_of_admU hq1 hx]; exact mk_zero hl
    · simp only [Function.comp, adjacentTransposition_of_ne_of_ne hi1 hi e1 (by have := x.2; omega), adjacentTransposition_of_ne_of_ne hi1 hi hb e3] at hx
      have hz : τ x.1.2 < τ (mo i hi) := by rw [h2]; exact lt_of_lt_of_le hx (not_lt.1 (le2 _))
      rw [pa_eq_zero_of_admU hq1 hx, pa_eq_zero_of_admU hq2 hx, pa_eq_zero_of_admU hq2 hz]; simp [mk_val]
  · simp only [thB]
    rw [if_pos (by have := hx.1; omega), if_pos hx.2]; exact mk_zero hl
  · simp only [thB]
    split_ifs with e1 e2 e3
    · rw [show x.1.2 = mo i hi from Fin.ext e2, h2] at hx; exact absurd hx (le2 _)
    · rw [show x.1.1 = mz i hi from Fin.ext e1, h0] at hx; exact absurd hx (fin_three_not_lt_zero _)
    · rw [show x.1.2 = mo i hi from Fin.ext e3, h2] at hx; exact absurd hx (le2 _)
    · have hz : τ x.1.2 < τ (mo i hi) := by rw [h2]; exact lt_of_lt_of_le hx (not_lt.1 (le2 _))
      rw [pa_eq_zero_of_admU hq1 hx, pa_eq_zero_of_admU hq2 hx, pa_eq_zero_of_admU hq2 hz]; simp [mk_val]


end mem

variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem ptB (h : LevelDoubleCosetDecomposition) (hJ : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) (hd : DegOne u l) (τ : Ixh → Fin 3) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i < 2 * Rank.r) (hB : AtB τ i 0 2) {A : Type} [AddCommGroup A] (F : LocalGL₃ u → A) (hF : LevInv τ F)
    (hK : IsRightInvariantUnder (ParahoricSubgroup u l hl sAll) F) (g : LocalGL₃ u) (hg : InPar τ g) (ν : Fin l) (q) (hq : q ∈ iR τ i) :
    F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i (thB hl i hi ν q).1 * localPermutationMatrix₂ u (adjacentTransposition i)) * upR u l hl i (thB hl i hi ν q).2) =
      F (g * upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2) := by
  have hm := thB_mem_prod_of_mem_iR hl hi1 hi τ hB ν q hq
  simp only [iS, iU, iR, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hm hq
  have hY : InPar τ (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i (thB hl i hi ν q).1 * localPermutationMatrix₂ u (adjacentTransposition i)) := by
    intro a b hab
    rw [LeviRepresentativeEntries.permMatrix_mul_mul_permMatrix_val, adjacentTransposition_symm_apply₂]
    refine (hO E u l hl hd (τ ∘ adjacentTransposition i) i _).1 hm.1.1 _ _ ?_
    show τ (adjacentTransposition i (adjacentTransposition i b)) < τ (adjacentTransposition i (adjacentTransposition i a))
    rw [adjacentTransposition_apply_apply₃, adjacentTransposition_apply_apply₃]; exact hab
  have hZ : InPar τ (upR u l hl i (thB hl i hi ν q).2) := (hO E u l hl hd τ i _).1 hm.2
  have hX : InPar τ (LeftCosetProduct u hl hi ν q) := LeviRepresentativeEntries.inPar_mul u l hl hJ hd hY hZ
  have hX' : InPar τ (RightCosetProduct u hl q) :=
    LeviRepresentativeEntries.inPar_mul u l hl hJ hd ((hO E u l hl hd τ (i - 1) _).1 hq.1) ((hO E u l hl hd τ (i + 1) _).1 hq.2)
  rw [mul_assoc g _ (upR u l hl i _), mul_assoc g (upR u l hl (i - 1) q.1)]
  show F (g * LeftCosetProduct u hl hi ν q) = F (g * RightCosetProduct u hl q)
  refine patch hl h hJ hd hF hK hg hX hX' i (fun a b hn ht => ?_) (fun a b ha hb => e2 hl hi1 hi ν q a b ha hb)
    (fun a c hc => e3 hl hi1 hi q a c hc) (fun a b hab => e4 hl hi1 hi q a b hab)
  rcases cls hi1 hi b with hb | rfl | rfl | hb
  · exact c0 hl hi1 hi ν q a b hb
  · exact c1 hl hi1 hi ν q a
  · exact c2 hl hi1 hi ν q a τ hB hq.1 ht
  · exact c3 hl hi1 hi ν q a b (fun ha => hn ⟨ha, hb⟩) hb

end SecondCasePointwise
end UnitaryVanishing
end
end
