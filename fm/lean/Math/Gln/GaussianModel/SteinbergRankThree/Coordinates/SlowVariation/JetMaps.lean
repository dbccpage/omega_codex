import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.Substitution
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.DiscMatrices
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Kernels
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.JetCount

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half Maass Filter Topology Matrix
open Fintype (card)
open scoped NNReal

variable [Datum] {σ : Scale} {P J : Type} [Leaf P] {η : ℝ}

structure System (P J : Type) [Leaf P] where
  degree : ℝ
  degree_pos : 0 < degree
  thick : J → Addr → ℝ
  isThickness (j) : IsThickness (thick j)
  coef : Coef
  point : P → Hs
  isFn_point : IsFn coef point
  shift : J → P → Fin 3 → Cl
  isFn_shift (j) : IsFn coef (shift j)

namespace System
variable (S : System P J)

instance (m N j) : Fintype (jetsOf m N (S.thick j)) := ((S.isThickness j).finite_jets m N).fintype

instance (m N j) : DecidableEq (jetsOf m N (S.thick j)) := Classical.decEq _

abbrev Source (i : σ) : Type := Idx (stdLevel σ) S.degree i

abbrev Target (i : σ) : Type := Σ j, jetsOf (stdLevel σ i) (σ.N i) (S.thick j)

abbrev Basis (i : σ) : Type := S.Source i ⊕ S.Target i

def jets (x : P) (i : σ) : Matrix (S.Target i) (S.Source i) Cl :=
  .of fun p k => jetsAt (S.point x).vec (S.shift p.1 x) (stdLevel σ i) (matL p.2.1.1) p.2.1.2 (k ·)

@[simps] def shrink (p : 0 ≤ η) (l : η < S.degree) : System P J :=
  { S with degree := S.degree - η, degree_pos := sub_pos.2 l, thick j u := S.thick j u - η, isThickness j := (S.isThickness j).sub_const p }

def embed (p : 0 ≤ η) (l : η < S.degree) (i : σ) : (S.shrink p l).Basis i ↪ S.Basis i :=
  .sumMap (.arrowCongrRight (Fin.castLEEmb (by gcongr; simpa)))
    (.sigmaMap (.refl J) fun j => Set.embeddingOfSubset _ _ (jetsOf_subset (fun u => by simp [p]) _ _))

variable [Fintype J]

def total : ℝ := S.degree ^ 3 + ∑ j, mass (S.thick j)

def loss (η : ℝ) : ℝ := 2 * (1 - ((S.degree - η) ^ 3 + ∑ j, mass fun u => S.thick j u - η) / S.total)

theorem total_pos : 0 < S.total := add_pos_of_pos_of_nonneg (pow_pos S.degree_pos 3) (Finset.sum_nonneg fun _ _ => mass_nonneg _)

theorem tendsto_loss : Tendsto S.loss (𝓝[>] 0) (𝓝 0) := by
  have this (j) : Continuous fun η : ℝ => mass fun u => S.thick j u - |η| := ((S.isThickness j).family.sub continuous_abs abs_nonneg).continuous_mass
  have c : Continuous fun η : ℝ => 2 * (1 - ((S.degree - η) ^ 3 + ∑ j, mass fun u => S.thick j u - |η|) / S.total) := by
    have := continuous_finsetSum .univ fun j _ => this j
    exact (continuous_const.sub (((by fun_prop : Continuous fun η => (S.degree - η) ^ 3).add this).div_const _)).const_mul 2
  exact tendsto_nhdsWithin_congr (fun η (p : 0 < η) => by rw [abs_of_pos p, loss])
    ((c.tendsto' 0 0 (by simp [show S.degree ^ 3 + ∑ j, mass (S.thick j) = S.total from rfl, S.total_pos.ne'])).mono_left nhdsWithin_le_nhds)

variable (σ) in
theorem hasSize : HasSize (S.Basis (σ := σ)) (fun i => unitDeg (stdLevel σ) i ^ 3) S.total := by
  have l := isLevel_stdLevel σ
  refine (hasSize_idx l.poly S.degree_pos.le).sum ⟨?_, ?_⟩ <;> simp only [Fintype.card_sigma] <;>
    simp only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.cast_sum, Finset.sum_div, Nat.cast_pow]
  · rw [← Finset.sum_fn]
    exact Finset.sum_induction _ σ.Poly (fun _ _ => .add) (.const 0) fun j _ => (S.isThickness j).poly_ncard_jets l.poly
  · exact tendsto_finsetSum _ fun j _ => (S.isThickness j).tendsto_ncard_jets l

variable [DecidableEq J]

def mat (j : J) (x : P) (i : σ) : Matrix (S.Basis i) (S.Basis i) Cl := fromBlocks 0 0 (.of fun p k => if p.1 = j then S.jets x i p k else 0) 0

omit [Fintype J] [DecidableEq J] in
theorem source_mem {i : σ} (k : S.Source i) : (fun j => (k j : ℕ)) ∈ cube (⌈S.degree⌉₊ * σ.N i * ℓ ^ (3 * stdLevel σ i)) :=
  mem_cube.2 fun j => (k j).2.trans_le (Nat.ceil_le.2 (by rw [mul_assoc, Nat.cast_mul ⌈_⌉₊, unitDeg]; gcongr; exact Nat.le_ceil _))

theorem exp_level_le {C : ℝ} (p : 0 ≤ C) (d : ℕ) (i : σ) : Real.exp (C * (stdLevel σ i + (d * σ.N i : ℕ))) ≤ Real.exp (C * (1 + d) * σ.N i) := by
  grw [stdLevel, Nat.log_le_self]; exact le_of_eq (by push_cast; ring_nf)

omit [DecidableEq J] in
theorem isAnalytic_jets : IsAnalytic (σ := σ) S.jets := by
  refine ⟨⟨_, fun i p k => isFn_jetsAt S.isFn_point (S.isFn_shift _) _ _ _ _⟩, fun ρ => ?_⟩
  choose C n h using fun j => exists_jetsAt_le S.isFn_point (S.isFn_shift j) ρ
  refine ⟨(∑ j, C j) * (1 + ⌈S.degree⌉₊), .of_forall fun i x m p k => (h p.1 x m _ _ _ _ p.2.2.1 _ (S.source_mem k)).trans ?_⟩
  grw [exp_level_le (n _), Finset.single_le_sum (fun j _ => n j) (Finset.mem_univ p.1)]

theorem isAnalytic (j) : IsAnalytic (σ := σ) (S.mat j) := S.isAnalytic_jets.of_entries <| by
  rintro i (u | u) (v | v)
  exacts [.inl fun _ => rfl, .inl fun _ => rfl,
    (em' (u.1 = j)).imp (fun e _ => by simp [mat, e]) fun e => ⟨u, v, by simp [mat, e]⟩, .inl fun _ => rfl]

section
variable {S} {𝕜 : Coef} {y : P} {r : ℝ≥0} {C : ℝ} {i : σ} (U : Substitution 𝕜 y r C (stdLevel σ i) S.point (fun _ => S.point y) S.shift fun j _ => S.shift j y)

def onSource (x : P) : Matrix (S.Source i) (S.Source i) Cl := .of fun l k => U.map x (l ·) (k ·)

open Classical in
def onTarget (x : P) : Matrix (S.Target i) (S.Target i) Cl :=
  .of fun p q => if q.1 = p.1 ∧ q.2.1.1 = p.2.1.1 then U.change p.1 (matL p.2.1.1) x p.2.1.2 q.2.1.2 else 0

theorem sum_cube (d : ℕ) (f : (Fin 3 → ℕ) → Cl) : ∑ k ∈ cube d, f k = ∑ k : Fin 3 → Fin d, f (k ·) :=
  .symm (Finset.sum_nbij (fun l j => (l j).1) (fun l _ => mem_cube.2 fun j => (l j).2) (fun _ _ _ _ h => funext fun j => Fin.ext (congrFun h j))
    (fun l h => ⟨fun j => ⟨l j, mem_cube.1 h j⟩, by simp⟩) fun _ _ => rfl)

omit [Fintype J] [DecidableEq J] in
theorem exists_cube {k : S.Source i} (p : 0 ≤ η) (h : ∀ j, (k j : ℝ) < (S.degree - η) * unitDeg (stdLevel σ) i) :
    ∃ d, (fun j => (k j : ℕ)) ∈ cube d ∧ d + ⌊η * σ.N i⌋₊ * ℓ ^ (3 * stdLevel σ i) ≤ ⌈S.degree * unitDeg (stdLevel σ) i⌉₊ := by
  have this (j) : k j + ⌊η * σ.N i⌋₊ * ℓ ^ (3 * stdLevel σ i) < ⌈S.degree * unitDeg (stdLevel σ) i⌉₊ := by
    have e : (unitDeg (stdLevel σ) i : ℝ) = σ.N i * ℓ ^ (3 * stdLevel σ i) := by simp [unitDeg]
    rw [Nat.lt_ceil]; push_cast
    grw [Nat.floor_le (by positivity), mul_assoc, ← e]; linarith [h j]
  exact ⟨_, mem_cube.2 fun j => Nat.lt_sub_of_add_lt (this j), by have := this 0; omega⟩

theorem zeroJet_comm (n : 0 ≤ η) {p : S.Target i} (l : p.2.1.2.degree < (S.thick p.1 (addr p.2.1.1) - η) * σ.N i) {k : S.Source i}
    (h : ∀ j, (k j : ℝ) < (S.degree - η) * unitDeg (stdLevel σ) i) :
    ZeroJet 𝕜 y ⌊η * σ.N i⌋₊ fun x => (onTarget U x * S.jets x i - S.jets y i * onSource U x) p k := by
  obtain ⟨d, c, e⟩ := exists_cube n h
  obtain ⟨j, ⟨a, α⟩, m⟩ := p
  refine (U.comm j (matL a) e (α := α) (s := (jetsOf (stdLevel σ i) (σ.N i) (S.thick j)).toFinset.preimage _ (Prod.mk_right_injective a).injOn)
    (fun β b => ?_) _ c).neg.congr fun x => ?_
  · rify at b
    exact Finset.mem_preimage.2 (Set.mem_toFinset.2 ⟨m.1, by linarith [Nat.floor_le (by positivity : 0 ≤ η * σ.N i)]⟩)
  rw [neg_sub, sum_cube, ← Finset.sum_coe_sort]
  refine congrArg₂ _ (Fintype.sum_of_injective (fun β => ⟨j, (a, β.1), Set.mem_toFinset.1 (Finset.mem_preimage.1 β.2)⟩)
    (fun _ _ h => Subtype.ext (congrArg (·.2.1.2) h)) _ _ ?_ (by simp [onTarget, jets])) rfl
  rintro ⟨j', ⟨a', β⟩, m'⟩ o
  refine mul_eq_zero_of_left (ite_eq_right ?_) _
  rintro ⟨rfl, rfl⟩
  exact o ⟨⟨β, by simpa⟩, rfl⟩

include U in
theorem exists_blocks (c : 0 ≤ C) (p : 0 ≤ η) (l : η < S.degree) : ∃ T L : P → Matrix (S.Basis i) (S.Basis i) Cl,
    (∀ M ∈ ({T, L} : Set _), ∀ u v, IsFn 𝕜 (M · u v) ∧ ∀ x ∈ disc y r, ‖M x u v‖ ≤ Real.exp (C * (1 + ⌈S.degree⌉₊) * σ.N i)) ∧
    ∀ u v, (ZeroJet 𝕜 y ⌊η * σ.N i⌋₊ fun x => (L x * T x - 1) (S.embed p l i u) (S.embed p l i v)) ∧
      ∀ j, ZeroJet 𝕜 y ⌊η * σ.N i⌋₊ fun x => (T x * S.mat j x i - S.mat j y i * T x) (S.embed p l i u) (S.embed p l i v) := by
  have f (u v) : IsFn 𝕜 (onTarget U · u v) := by simp only [onTarget, of_apply]; split_ifs; exacts [U.isFn_change _ _ _ _, isFn_zero]
  have b (x) (m : x ∈ disc y r) (u v) : ‖onTarget U x u v‖ ≤ 1 := by
    rw [onTarget, of_apply]; split_ifs; exacts [U.change_le _ _ _ _ u.2.2.1 x m, by simp]
  obtain ⟨V, f', b', -, e⟩ := exists_jet_inverse (y := y) f b (by
    ext ⟨j, ⟨a, α⟩, m⟩ ⟨j', ⟨a', β⟩, m'⟩
    obtain rfl | h := eq_or_ne j j'
    · by_cases h : a = a' <;> simp [onTarget, U.change_self, one_apply, eq_comm (a := a'), h]
    · simp [onTarget, h, h.symm]) ⌊η * σ.N i⌋₊
  have o : 1 ≤ Real.exp (C * (1 + ⌈S.degree⌉₊) * σ.N i) := Real.one_le_exp (by positivity)
  have z := And.intro (isFn_zero (𝕜 := 𝕜) (P := P)) fun x (_ : x ∈ disc y r) => (norm_zero (E := Cl)).trans_le (zero_le_one.trans o)
  refine ⟨fun x => fromBlocks (onSource U x) 0 0 (onTarget U x), fun x => fromBlocks (.of fun k l => U.inv ⌊η * σ.N i⌋₊ x (k ·) (l ·)) 0 0 (V x),
    ?_, fun u v => ⟨?_, fun j => ?_⟩⟩
  · rintro _ (rfl | rfl) (u | u) (v | v)
    exacts [⟨U.isFn_map _ _, fun x m => (U.map_le _ x m _ (S.source_mem u) _ (S.source_mem v)).trans (exp_level_le c _ i)⟩, z, z,
      ⟨f u v, fun x m => (b x m u v).trans o⟩,
      ⟨U.isFn_inv _ _ _, fun x m => (U.inv_le _ _ x m _ (S.source_mem u) _ (S.source_mem v)).trans (exp_level_le c _ i)⟩, z, z,
      ⟨f' u v, fun x m => (b' x m u v).trans o⟩]
  · simp only [fromBlocks_multiply, ← fromBlocks_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rcases u with u | u <;> rcases v with v | v
    · obtain ⟨d, m, h⟩ := exists_cube (S := S) (k := fun j => (v j).castLE (by gcongr; simpa)) p fun j => Nat.lt_ceil.1 (v j).2
      refine (U.inv_map h (u ·) _ m).congr fun x => ?_
      rw [sum_cube]
      exact congrArg₂ _ rfl (by simp [embed, one_apply, funext_iff, Fin.ext_iff])
    exacts [by simp [embed], by simp [embed], e _ _]
  · simp only [mat, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rcases u with u | u; · rcases v with v | v <;> simp [embed]
    rcases v with v | v; swap; · simp [embed]
    obtain ⟨q, a, s⟩ : ∃ q, S.embed p l i (.inr u) = .inr q ∧ q.2.1.2.degree < (S.thick q.1 (addr q.2.1.1) - η) * σ.N i := ⟨_, rfl, u.2.2.2⟩
    obtain ⟨k, a', t⟩ : ∃ k, S.embed p l i (.inl v) = .inl k ∧ ∀ j, (k j : ℝ) < (S.degree - η) * unitDeg (stdLevel σ) i :=
      ⟨_, rfl, fun j => Nat.lt_ceil.1 (v j).2⟩
    have w (x q') (c : Cl) : onTarget U x q q' * (if q'.1 = j then c else 0) = if q.1 = j then onTarget U x q q' * c else 0 := by
      by_cases h : q'.1 = q.1 <;> simp [onTarget, h]
    simp only [a, a', Matrix.sub_apply, fromBlocks_apply₂₁, mul_apply, of_apply, w]
    split_ifs
    exacts [zeroJet_comm U p s t, by simp]

end

theorem exists_changeOfBasis (p : 0 < η) (l : η < S.degree) (y : P) : ∃ T : P → ∀ i : σ, Matrix (S.Basis i) (S.Basis i) Cl, IsFnMat T ∧
    Ordinary (onJets η y T) ∧ 1 - S.loss η ≤ ordRank (onJets η y T) ∧
      ∀ j, ordRank (onJets η y fun x i => T x i * S.mat j x i - S.mat j y i * T x i) ≤ S.loss η := by
  obtain ⟨ρ, m⟩ := exists_region y
  obtain ⟨𝕜, k, le⟩ := ((Coef.eventually_has y).and (eventually_ge_atTop S.coef)).exists
  obtain ⟨r, pos, lt, C, c, h⟩ := exists_substitution S.isFn_point S.isFn_shift ρ
  choose T L b z using fun i : σ => exists_blocks (h y m 𝕜 le k (stdLevel σ i)).1.some c p.le l
  replace lt : r * height y < 1 := by grw [mem_region_iff_height.1 m, lt]
  have f (i) := b i _ (.inl rfl)
  have g (i) := b i _ (.inr rfl)
  have oT := ordinary_onJets_of_disc (m := fun x i => T i x) (f · · · |>.1) k pos lt (.of_forall fun i x m u v => (f i u v).2 x m) η
  have oL := ordinary_onJets_of_disc (m := fun x i => L i x) (g · · · |>.1) k pos lt (.of_forall fun i x m u v => (g i u v).2 x m) η
  have t := ((S.shrink p.le l).hasSize σ).tendsto.div (S.hasSize σ).tendsto S.total_pos.ne'
  have R (M) := ordRank_onJets_le (𝕜 := 𝕜) (y := y) (m := M) p ((S.hasSize σ).nonempty S.total_pos) (S.embed p.le l)
    (t.congr fun i => div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 (pow_pos (unitDeg_pos _ i) 3).ne') _ _)
  refine ⟨fun x i => T i x, ⟨𝕜, (f · · · |>.1)⟩, oT, ?_, fun j => R _ fun i u v => (z i u v).2 j⟩
  have e : _ ≤ S.loss η := R (fun x i => L i x * T i x - 1) fun i u v => (z i u v).1
  have q (i) : onJets η y (fun x i => L i x * T i x - 1) i = onJets η y (fun x i => L i x) i * onJets η y (fun x i => T i x) i - 1 := by
    rw [onJets, actOn_jets_sub (m := fun x i => L i x * T i x) ⟨𝕜, fun i u v => .sum fun w _ => (g i u w).1.mul (f i w v).1⟩ IsAnalytic.one.isFn,
      actOn_jets_mul ⟨𝕜, (g · · · |>.1)⟩ ⟨𝕜, (f · · · |>.1)⟩, actOn_jets_const, one_kronecker_one]; rfl
  have := ordRank_sub_le (oL.mul oT) ((oL.mul oT).sub .one)
  simp only [sub_sub_cancel, ordRank_one] at this
  rw [funext q] at e
  linarith [ordRank_mul_le_right (b := onJets η y fun x i => T i x) oL]

theorem isSlowFamily : IsSlowFamily (σ := σ) S.mat := fun _ ε p => by
  filter_upwards [S.tendsto_loss.eventually_le_const p, Ioo_mem_nhdsGT S.degree_pos] with η l m y _
  obtain ⟨T, f, o, r, h⟩ := S.exists_changeOfBasis (σ := σ) m.1 m.2 y
  exact ⟨T, f, o, by linarith, fun j => (h j).trans l⟩

abbrev problem (R : Chart (S.Basis (σ := σ))) : Problem σ P := ⟨S.Basis, R, J, S.mat, S.isAnalytic, S.isSlowFamily⟩

end System
end SteinbergRankThree.Coordinates
