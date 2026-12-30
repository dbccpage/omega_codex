import Gln.GaussianModel.Varieties.Relation.OmegaAction
import Gln.GaussianModel.Varieties.MarkedSpace.ToricMatrices
import Gln.GaussianModel.Varieties.Jets.TwoOutOfThree

noncomputable section
namespace GaussianVarieties.Omega
open GaussianCohomology GaussianFoundations.Laurent Marked TensorProduct Finset
open Heart (Stage Toric toric)
open Jets (kos kos_apply Cx Axial)
open Fintype (card)
variable {S : Blocks} {R α ι κ μ : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype ι] [Fintype κ] (z : Stage R S.width) (n : ℕ)
  (X : Submodule R (α → R ⊗[Qbar] S.Ring)) {d e : ℤ}

variable (ι) in
abbrev free (d : ℤ) := cross (rows S R (ι × z.μ) (S.degree n d)) X

variable (α) in
abbrev turned (f : Matrix ι μ (Toric R S.width)) := (pulled z n f).compLeft α

omit [Fintype α] in
theorem turned_mul (f : Matrix ι κ _) (g : Matrix κ μ _) (v) : turned α z n g (turned α z n f v) = turned α z n (f * g) v := funext₂ fun a l => by
  simp only [LinearMap.compLeft_apply, Function.comp, pulled_apply, sum_mul, mul_assoc]; rw [sum_comm]
  exact sum_congr rfl fun k _ => by simp only [← mul_sum, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype α] in
theorem turned_add (f g : Matrix ι μ _) (v) : turned α z n f v + turned α z n g v = turned α z n (f + g) v := funext₂ fun a l => by
  simp only [LinearMap.compLeft_apply, Function.comp, Pi.add_apply, pulled_apply, Matrix.add_apply, map_add, mul_add, sum_add_distrib]

omit [Fintype α] in
theorem turned_zero (v) : turned α z n (0 : Matrix ι μ _) v = 0 := add_eq_left.1 ((turned_add z n 0 0 v).trans (by rw [add_zero]))

variable {z n X} (closed : ∀ c f, ∀ v ∈ X, (v · * z.κ c ⊗ₜ f) ∈ X)
include closed

omit [Fintype α] in
theorem turned_mem {f : Matrix ι μ _} (h : (toric R S.width).Maps d e f) {v} (m : v ∈ free ι z n X d) : turned α z n f v ∈ free μ z n X e := by
  obtain ⟨deg, mem⟩ := mem_cross.1 m
  have key (k : ι × z.μ) (l : μ × z.μ) : (v · k * z.pull n (f k.1 l.1) k.2 l.2) ∈ rows S R α (S.degree n e) ⊓ X := by
    refine toric_induction (h k.1 l.1) (by simp [← Pi.zero_def]) (fun _ _ a b => by simp only [map_add, Matrix.add_apply, mul_add]; exact add_mem a b) fun c ν w => ?_
    simp only [pull_monomial, Matrix.map_apply, mul_smul_comm]
    exact (rows S R α (S.degree n e) ⊓ X).smul_of_tower_mem (x := (v · k * z.κ c ⊗ₜ S.toric (S.units n) ν)) (_ : Qbar)
      ⟨fun a t => Blocks.mul_mem_values _ (deg a k t) Blocks.toric_mem fun _ => by rw [w]; ring, closed _ _ _ (mem k)⟩
  have (l : _) : (turned α z n f v · l) ∈ rows S R α (S.degree n e) ⊓ X := by convert sum_mem (t := univ) fun k _ => key k l; rw [Finset.sum_apply]; rfl
  exact mem_cross.2 ⟨fun a l t => (this l).1 a t, fun l => (this l).2⟩

variable (ι n) [DecidableEq ι] in
def axial (d : ℤ) : Axial (Fin (S.width + 1)) R (α → ι × z.μ → R ⊗[Qbar] S.Ring) :=
  ⟨fun q => free ι z n X (d + q), fun j => turned α z n ((toric R _).pow ι j 1), fun j _ _ => turned_mem closed ((toric R _).maps_pow j (by simp [add_assoc])),
    fun i j => LinearMap.ext fun v => by rw [Module.End.mul_apply, Module.End.mul_apply, turned_mul, turned_mul, Jets.Scale.pow_comm]⟩

theorem defect_axial [DecidableEq ι] (q) :
    (axial ι n closed d).defect q ≤ card (ι × z.μ) * hom (mul R α <| axis S n ·) (terms n X (S.degree n (d + q))) := by
  let P := axial ι n closed d
  have (T : Finset (Fin (S.width + 1))) : FinDim R (P.deg (q + #T)) := inferInstanceAs (FinDim R (free ι z n X _))
  have : FinDim R (P.chains q) := finDim_pi _
  let L (l : ι × z.μ) := ((LinearMap.proj (R := R) (φ := fun _ => R ⊗[Qbar] S.Ring) l).compLeft α).compLeft (Finset (Fin (S.width + 1)))
  have comm (l v) (h : ∀ k, z.height k.2 < z.height l.2 → L k v = 0) : kos (mul R α <| axis S n ·) (L l v) = L l (kos P.axis v) := by
    suffices ∀ j T a, P.axis j (v T) a l = v T a l * 1 ⊗ₜ axis S n j by ext; simp [L, kos_apply, this]
    intro j T a
    have e (b c) : z.pull n (1 ⊗ₜ .X j) b c = 1 ⊗ₜ (z.t (.X j) b c • axis S n j) := congrFun₂ ((z.exists_pull n).choose_spec.2 j) b c
    refine .trans (sum_congr rfl fun k _ => ?_) (Fintype.sum_ite_eq' l fun k => v T a k * 1 ⊗ₜ axis S n j)
    show v T a k * z.pull n (Matrix.diagonal _ k.1 l.1) k.2 l.2 = _
    by_cases lt : z.height k.2 < z.height l.2
    · simp [show v T a k = 0 from congrFun₂ (h k lt) T a]
    by_cases x : k.1 = l.1 <;> by_cases y : k.2 = l.2 <;> simp [Prod.ext_iff, x, e, sub_eq_zero.1 (not_not.1 (mt (z.lt j _ _) lt))] <;> simp [y, Matrix.one_apply]
  have mem (v) : v ∈ P.chains q ↔ ∀ l, L l v ∈ Submodule.pi .univ (terms n X (S.degree n (d + q))) := by
    have (T : Finset (Fin (S.width + 1))) : (fun k => S.degree n (d + q) k + #T * (S.units n k : ℕ)) = S.degree n (d + (q + #T)) := funext fun _ => by ring
    simp only [Submodule.mem_pi, terms, this]
    exact ⟨fun h l T t => ⟨fun a _ => (mem_cross.1 (h T t)).1 a l t, (mem_cross.1 (h T t)).2 l⟩, fun h T t => mem_cross.2 ⟨fun a l _ => (h l T t).1 a t, fun l => (h l T t).2⟩⟩
  have stable {v} (m : v ∈ P.chains q) : kos P.axis v ∈ P.chains q := fun T t => (kos_apply P.axis v T).symm ▸ sum_mem fun j k =>
    zsmul_mem (by simpa only [← card_erase_add_one k, Nat.cast_succ, add_assoc] using P.axis_mem j (m (T.erase j) t)) _
  suffices ∀ s : Finset (ι × z.μ), (∀ k ∈ s, ∀ l, z.height k.2 < z.height l.2 → l ∈ s) →
      homology (kos P.axis) (P.chains q ⊓ ⨅ l ∉ s, (L l).ker) ≤ #s * hom (mul R α <| axis S n ·) (terms n X (S.degree n (d + q))) from
    le_of_eq_of_le (congrArg (homology (kos P.axis)) (by simp [P])) (this univ (by simp))
  intro s
  induction s using Finset.induction_on_min_value (fun k : ι × z.μ => z.height k.2) with
  | empty =>
    rw [(Submodule.eq_bot_iff (⨅ l ∉ (∅ : Finset _), (L l).ker)).2 fun v m => funext₃ fun T a l => congrFun₂ (show L l v = 0 by simp at m; exact m ..) T a, inf_bot_eq, homology,
      Submodule.map_bot]; simp
  | insert l s new min ih =>
    intro up
    have low {v} (m : v ∈ ⨅ k ∉ insert l s, (L k).ker) (k) (h : k ∉ s) := comm k v fun k' lt => by
      refine (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m k') fun m => ?_
      have := up k' m k lt; grind
    have := (abs_le.1 (homology_three (g := L l) (B := P.chains q ⊓ ⨅ k ∉ insert l s, (L k).ker) (fun v m => low m.2 l new) (Jets.kos_kos P.comm)
      (Submodule.map_le_iff_le_comap.2 fun v m => ⟨stable m.1, (Submodule.mem_iInf _).2 fun k => (Submodule.mem_iInf _).2 fun h =>
        (low m.2 k (by grind)).symm.trans (by rw [(Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 k) h, map_zero])⟩)).1).2
    rw [inf_assoc, show (⨅ k ∉ insert l s, (L k).ker) ⊓ (L l).ker = ⨅ k ∉ s, (L k).ker by ext; simp only [Submodule.mem_inf, Submodule.mem_iInf]; grind,
      show Submodule.map (L l) _ = .pi .univ (terms n X (S.degree n (d + q))) from le_antisymm (by rintro _ ⟨v, m, rfl⟩; exact (mem v).1 m.1 l) fun w m => ?_] at this
    · rw [card_insert_of_notMem new]; unfold hom at *; push_cast; linarith [ih fun k m j lt => (mem_insert.1 (up k (mem_insert_of_mem m) j lt)).resolve_left fun e => (min k m).not_gt (e ▸ lt)]
    have e (k) : L k (fun T a k => if k = l then w T a else 0) = if k = l then w else 0 := by ext; by_cases h : k = l <;> simp [L, h]
    exact ⟨_, ⟨(mem _).2 fun k => by rw [e]; split_ifs; exacts [m, zero_mem _], by simp +contextual [e, -Prod.forall]⟩, (e l).trans (by simp)⟩

omit closed in
theorem exists_exact {tw} {L : Cx (toric R S.width) tw} {c} (split : ∀ n, L.Split c n) : ∃ (m : ℕ) (C : ℝ), ∀ (z : Stage R S.width) n (X : Submodule R (α → _)) a, ∀ ε ≥ 0,
    (∀ c f, ∀ v ∈ X, (v · * z.κ c ⊗ₜ f) ∈ X) → (∀ p ≤ m, ∀ q ≤ m, hom (mul R α <| axis S n ·) (terms n X (S.degree n (tw p + (a + q)))) ≤ ε) →
      exc (free (L.V 1) z n X (tw 1 + a) ⊓ (turned α z n (L.d 0)).ker) ((free (L.V 2) z n X (tw 2 + a)).map (turned α z n (L.d 1))) ≤ C * (card z.μ * ε) := by
  let m := (S.width + 1) * c + S.width + 3
  refine ⟨m, Jets.loss (Fin (S.width + 1)) c * ∑ p ∈ Iic m, card (L.V p), fun z n X a ε pos closed small => ?_⟩
  let P (p) := axial (L.V p) n closed (tw p)
  have hom {p q e f} (h : (toric R _).Maps (tw p) (tw q + e) f) : (P p).Hom (P q) e (turned α z n f) :=
    ⟨turned_mem closed h.cast, fun j v => (turned_mul ..).trans (.trans (by rw [Jets.Scale.pow_comm]) (turned_mul ..).symm)⟩
  have pow (p j) (c : ℕ) (v) : ((P p).axis j ^ c) v = turned α z n ((toric R _).pow _ j c) v := by
    induction c with
    | zero => exact funext₂ fun a l => by simp [Jets.Scale.pow, Matrix.comp_one]
    | succ c ih => rw [pow_succ', Module.End.mul_apply, ih, Jets.Scale.pow_add]; exact turned_mul ..
  have key := Axial.homology_le (c := c) (g := a) (ε := (∑ p ∈ Iic m, card (L.V p) : ℕ) * (card z.μ * ε)) P (fun p q => (finDim_inf : FinDim R (free (L.V p) z n X (tw p + q))).ne_top)
    (turned α z n <| L.d ·) (fun p => hom (L.maps p).cast) (fun p v => by rw [turned_mul, L.d_d, turned_zero])
    (fun j => let ⟨h, maps, e⟩ := split (S.width + 2) j; ⟨(turned α z n <| h ·), fun p => hom (maps p), fun p l v => by
      rw [turned_mul, turned_mul, turned_add, e p (by simp at l; omega), pow]⟩) fun p l q k => by
    rw [Fintype.card_fin] at l k
    grw [defect_axial, small (p + 1) (by omega) q (by omega), ← single_le_sum (a := p + 1) (by simp) (mem_Iic.2 (by omega))]; simp [mul_assoc]
  have : FinDim R (free (L.V 1) z n X (tw 1 + a)) := finDim_inf
  rw [excess_of_ge₃ (by rintro _ ⟨v, m, rfl⟩; exact ⟨turned_mem closed (L.maps 1).cast m, (turned_mul ..).trans (by rw [L.d_d 0, turned_zero])⟩),
    eq_sub_of_add_eq (realModuleDim_inf_ker_add_map ..), sub_sub, sub_le_iff_le_add', mul_assoc]
  exact key

end GaussianVarieties.Omega
