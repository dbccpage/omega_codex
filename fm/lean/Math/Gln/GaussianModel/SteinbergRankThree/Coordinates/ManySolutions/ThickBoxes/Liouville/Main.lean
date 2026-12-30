import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Liouville.ConstantSequences
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps

namespace SteinbergRankThree.Coordinates.Many.Thick
open Filter GaussianFoundations GaussianFoundations.Ideles Maass Half NumberField Real
open Fintype (card)

namespace Liouville
open Matrix Finset

variable {R S ι κ γ : Type} [CommRing R] [Fintype S] [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq S] [DecidableEq ι] [DecidableEq κ]

def square (A : S → Matrix κ ι R) : Matrix (ι ⊕ S × κ) (ι ⊕ S × κ) R := fromBlocks 0 0 (.of fun r => A r.1 r.2) 0

variable (ι κ) in
def rowsOf (s : S) : Finset (ι ⊕ S × κ) := disjSum ∅ ({s} ×ˢ univ)

theorem exists_square {A : S → Matrix κ ι R} {cl : S → γ} {I M} (h : Splits A cl I M) (l : M ≤ Fintype.card ι) :
    ∃ (Q : γ → Finset (ι ⊕ S × κ)) (N : Finset (ι ⊕ S × κ)) (g e b : Matrix (ι ⊕ S × κ) (ι ⊕ S × κ) R), ∑ a, #(Q a) = Fintype.card ι ∧ #N ≤ M ∧
      ∀ u u', square A u u' - (g * ((diagonal fun u => if u ∈ N then 1 else 0) * e) +
        ∑ s, (diagonal fun u => if u ∈ rowsOf ι κ s then 1 else 0) * (b * diagonal fun u => if u ∈ Q (cl s) then 1 else 0) : Matrix _ _ R) u u' ∈ I := by
  classical
  obtain ⟨cl', μ, _, g, e, c, h⟩ := h
  obtain ⟨k⟩ : Nonempty (μ ↪ ι ⊕ S × κ) := Function.Embedding.nonempty_of_card_le ((Nat.cast_le.1 (c.trans l)).trans (by simp))
  let G : Matrix (ι ⊕ S × κ) (ι ⊕ S × κ) R := .of (Sum.elim 0 fun r => Function.extend k (g r.1 r.2) 0)
  let E : Matrix (ι ⊕ S × κ) (ι ⊕ S × κ) R := .of fun x => Sum.elim (Function.extend k (fun a u => e a u) 0 x) 0
  have p : G * ((diagonal fun u => if u ∈ univ.map k then 1 else 0) * E) = square fun s => g s * e := by
    ext u u'
    rw [Matrix.mul_apply]; simp only [diagonal_mul, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Fintype.sum_ite_mem, sum_map]
    obtain _ | _ := u <;> obtain _ | _ := u' <;> simp [G, E, square, k.injective.extend_apply, Matrix.mul_apply]
  refine ⟨fun a => disjSum {u | cl' u = a} ∅, univ.map k, G, E, square fun s => A s - g s * e, ?_, by simpa, fun u u' => ?_⟩
  · simpa using (card_eq_sum_card_fiberwise (f := cl') (s := univ) (t := univ) (by simp)).symm
  rw [p]; simp only [Matrix.add_apply, Matrix.sum_apply, diagonal_mul, mul_diagonal]
  obtain _ | ⟨s, r⟩ := u <;> obtain u | _ := u'
  any_goals simp [square]; done
  rw [Fintype.sum_eq_single s fun _ n => by simp [rowsOf, n]]
  by_cases q : cl' u = cl s
  · simp [square, rowsOf, q]
  · simpa [square, q] using h s r u (.symm q)

end Liouville

open Thick.Liouville Maass.Adic Topology

variable [Datum] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝒱 : Ultrafilter ℕ} {K : Lin} [Tensor K] [Complete K] [AdicAction (τ.outer 𝒱) K]
  {F S : Type} [Field F] [NumberField F] [Fintype S] {ι κ : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]

omit [NumberField F] [Fintype S] [∀ i, Fintype (κ i)] in
theorem Liouville.passing_map_eq {𝕜 : Coef} (g : 𝓞 F →+* 𝕜.field) (A : S → ∀ i, Matrix (κ i) (ι i) (𝓞 F)) (Y : S → K.Sub Unit) :
    (passing 𝕜 Y fun s (i : τ.outer 𝒱) => (A s i.2).map fun x => g x) = portion (adic K 𝕜) (fun s => Kills fun i : τ.outer 𝒱 => (A s i.2).map g) Y .univ := by
  unfold passing
  refine portion_congr (adic K 𝕜) fun s _ x _ => ?_
  have k (y : 𝕜.field) : ‖y‖ = ‖(y : Cl)‖ := rfl
  simp only [Kills, Adic.Null, k, Matrix.mulVec, dotProduct, Matrix.map_apply]; push_cast; rfl

omit [NumberField F] in
theorem Liouville.portion_square_le [DecidableEq S] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)] {𝕜 : Coef} (g : 𝓞 F →+* 𝕜.field)
    (A : S → ∀ i, Matrix (κ i) (ι i) (𝓞 F)) (Y : S → K.Sub Unit) (poly : τ.Poly fun i => card (ι i)) (poly' : τ.Poly fun i => card (ι i ⊕ S × κ i))
    (ne : ∀ i, Nonempty (ι i)) {p : ℝ} (t : Tendsto (fun i => (card (ι i) / card (ι i ⊕ S × κ i) : ℝ)) τ.𝒰 (𝓝 p)) :
    portion (adic K 𝕜) (fun s => Kills fun i : τ.outer 𝒱 => ((proj F (fun i => rowsOf (ι i) (κ i) s) * fun i => square (A · i)) i.2).map g) Y .univ - (1 - p) ≤
      p * passing 𝕜 Y fun s (i : τ.outer 𝒱) => (A s i.2).map fun x => g x := by
  have h : HasSize (fun i : τ.outer 𝒱 => ι i.2) (fun i => card (ι i.2 ⊕ S × κ i.2)) p :=
    ⟨poly.imp fun _ => eventually_lift, fun _ h => eventually_lift (t h)⟩
  have h' := HasSize.self (ι := fun i : τ.outer 𝒱 => ι i.2 ⊕ S × κ i.2) (poly'.imp fun _ => eventually_lift) (.of_forall fun _ => inferInstance)
  have last := portion_le_of_reflects (adic K 𝕜) (Y := Y) (P := fun s => Kills fun i : τ.outer 𝒱 => (A s i.2).map g)
    (Q := fun s => Kills fun i : τ.outer 𝒱 => ((proj F (fun i => rowsOf (ι i) (κ i) s) * fun i => square (A · i)) i.2).map g) h h'
    Set.finite_univ (fun s _ => isCond_kills (bounded_map ..)) (fun s _ => isCond_kills (bounded_map ..)) (fun _ => .pi (Sum.elim .proj 0))
    (fun x m => moderate_sum.2 ⟨m, .of_le_one (by simp)⟩) fun s _ x _ h => (Null.comp h fun _ r => .inr (s, r)).congr (.of_forall fun i => funext fun r => by
      simp [Matrix.mulVec, dotProduct, proj, rowsOf, square, -Matrix.map_mul])
  rw [one_mul, ← sub_le_iff_le_add] at last
  rwa [passing_map_eq]

theorem le_passing (𝔇 : Deep W 𝒱 K) (f : F →+* Cl) {𝕜 : Coef} (mem : ∀ x, f x ∈ 𝕜) (A : S → ∀ i, Matrix (κ i) (ι i) (𝓞 F))
    {Y : S → L.Sub Unit} (hY : ∀ s, Neutral (Y s)) (poly : τ.Poly fun i => card (ι i)) (ne : ∀ i, Nonempty (ι i)) {q Z c η θ : ℝ}
    (hZ : 0 < Z) (hη : 0 ≤ η) (hθ : θ ∈ Set.Ioc 0 1) (rows : ∀ i, (card S * card (κ i) : ℝ) ≤ q * card (ι i))
    (size : ∀ᶠ i in τ.𝒰, ∀ s r u, house (A s i r u : F) ≤ exp (Z * τ.N i)) (Q : Finset (Place F)) (δ : Place F → ℝ) (hδ : ∀ v ∈ Q, 0 < δ v)
    (splits : ∀ v ∈ Q, ∃ (γ : Type) (_ : Finite γ) (cl : S → γ) (X : γ → L.Sub Unit), (∀ a, rk (X a) = c) ∧ (∀ s, exc (X (cl s)) (Y s) ≤ η) ∧
      ∀ᶠ i in τ.𝒰, Splits (A · i) cl (v.asIdeal ^ ⌈δ v * τ.N i⌉₊) (θ * card (ι i)))
    (many : (1 + q) * Module.finrank ℚ F * Z ≤ θ * ∑ v ∈ Q, δ v * log (pnorm v)) :
    c - 2 * θ - q * η ≤ passing 𝕜 (fun s => 𝔇.hat (udiag 𝒱 L (Y s))) fun s (i : τ.outer 𝒱) => (A s i.2).map (f.comp (algebraMap (𝓞 F) F)) := by
  classical
  obtain ⟨j, hj⟩ := exists_num_comp 𝔇 f
  let g : 𝓞 F →+* 𝕜.field := (f.comp (algebraMap _ F)).codRestrict 𝕜.field fun _ => mem _
  have e (x : 𝓞 F) : 𝔇.num (j x) = g x := hj x
  have pos i : (0 : ℝ) < card (ι i) := mod_cast Fintype.card_pos
  have all i : (card (ι i ⊕ S × κ i) : ℝ) = card (ι i) + card S * card (κ i) := by simp
  have hq : 0 ≤ q := let ⟨i⟩ := τ.𝒰.1.nonempty_of_neBot; nonneg_of_mul_nonneg_left ((rows i).trans' (by positivity)) (pos i)
  have poly' : τ.Poly fun i => card (ι i ⊕ S × κ i) := (poly.add ((Scale.Poly.const ⌈q⌉₊).mul poly)).mono (.of_forall fun i => by
    rw [← Nat.cast_le (α := ℝ), all]; push_cast; grw [rows, ← Nat.le_ceil q])
  obtain ⟨p, ⟨hp, -⟩, t : Tendsto (fun i => (card (ι i) / card (ι i ⊕ S × κ i) : ℝ)) τ.𝒰 (𝓝 p)⟩ := (isCompact_Icc (a := 1 / (1 + q)) (b := 1)).ultrafilter_le_nhds'
    (τ.𝒰.map fun i => (card (ι i) / card (ι i ⊕ S × κ i) : ℝ)) (mem_map.2 (univ_mem' fun i => by
      have := pos i
      rw [Set.mem_preimage, all, Set.mem_Icc, div_le_div_iff₀ (by positivity) (by positivity), div_le_one (by positivity)]
      exact ⟨by linarith [rows i], le_add_of_nonneg_right (by positivity)⟩))
  have p₀ : 0 < p := hp.trans_lt' (by positivity)
  rw [div_le_iff₀ (by positivity)] at hp
  choose γ fin cl X rkX near splits using fun v : Q => splits v v.2
  obtain ⟨T, count, on⟩ := exists_on_family (Sum.elim Y fun a : Σ v, γ v => X a.1 a.2)
  obtain ⟨R, dis, top⟩ := (constants (adic K 𝕜)).exists_chart poly' (.of_forall fun _ => inferInstance) count
  replace on a := On.mono (on a) dis.subset_compl_right
  let a i := square (A · i)
  let P (s : S) i := rowsOf (ι i) (κ i) s
  have below := below_of_house (a := a) (C := Z) (size.mono fun i h u u' => by
    have z : house (0 : F) ≤ exp (Z * τ.N i) := by simp [house, exp_nonneg]
    obtain _ | _ := u <;> obtain _ | _ := u' <;> first | exact z | exact h ..)
  have small : Small a := below.admissible
  have lg (v : Place F) : 0 < log (pnorm v) := log_pos (mod_cast HeightOneSpectrum.one_lt_absNorm v)
  have key := liouville (f := oper (W.wide j) R a) (Z := .inter fun s => (oper (W.wide j) R (proj F (P s))).preimage (Y s)) (s := Q)
    (V := fun v => (δ v * log (pnorm v)) • (W.wide j).div v) (r := 1 - θ * p - p * (1 - c) - q * p * η)
    (fun v m => .smul ⟨(W.wide j).div_nonneg _, (W.wide j).divisorDegree_div _ ▸ (W.wide j).unit_pos⟩ (mul_pos (hδ v m) (lg v)))
    (fun v m w n d => smul_div_inf _ (by simpa) (mul_pos (hδ v m) (lg v)).le (mul_pos (hδ w n) (lg w)).le) ((W.wide j).bdl_graph R small)
    (Class.inter _ fun s => ((W.wide j).neutral R (Small.proj _) (below_proj _).sizeLe).preimage (hY s)) fun v m => by
      lift v to Q using m
      let _ := Fintype.ofFinite (γ v)
      have c₁ : c ≤ 1 := let ⟨i, k, _⟩ := (splits v).exists; rkX v (k (ne i).some) ▸ rk_le_one _
      choose! C N G E B hC hN same using fun i (h : Splits (A · i) (cl v) (v.1.asIdeal ^ ⌈δ v * τ.N i⌉₊) (θ * card (ι i))) =>
        exists_square h (mul_le_of_le_one_left (pos i).le hθ.2)
      obtain ⟨φ, agree, l⟩ := exists_agree (W.wide j) R poly' (hδ v v.2).le small (P := P)
        (fun i s t n => by simp +contextual [P, rowsOf, Finset.disjoint_left, n.symm]) (fun k i => C i k) N (cl v) G E B
        ((splits v).mono fun i h => residue_eq_iff.2 (same i h)) (X := X v) (Y := Y) (fun k => on (.inr ⟨v, k⟩)) fun s => on (.inl s)
      refine ⟨φ, agree, le_trans ?_ l⟩
      have h₁ := sum_rk_proj_le e top (fun _ : Unit => N) (by simpa only [mul_div] using t.const_mul θ) ((splits v).mono fun i h => by simpa using hN i h)
      have h₂ := sum_rk_proj_le e top (fun k i => C i k) t ((splits v).mono fun i h => by rw [hC i h])
      have h₃ := sum_rk_proj_le e top P (by simpa only [mul_div] using t.const_mul q) (.of_forall fun i => by simpa [P, rowsOf] using rows i)
      gcongr 1 - ?_ - ?_ - ?_
      · simpa using h₁
      · simp only [rkX, ← Finset.sum_mul]; gcongr
      · grw [← h₃, Finset.sum_mul]; exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (near v s) (rk_nonneg _)
  have d : (0 : ℝ) < Module.finrank ℚ F * Z := mul_pos (mod_cast Module.finrank_pos) hZ
  replace key := key.trans ((W.wide j).ht_graph_le R small below.sizeLe (Finsupp.single_nonneg.2 d.le))
  simp only [map_smul, Wide.divisorDegree_div, smul_eq_mul, ← Finset.sum_mul] at key
  rw [Finsupp.sum_single_index rfl, ← mul_assoc, mul_le_mul_iff_left₀ (W.wide j).unit_pos] at key
  rw [mul_assoc] at many
  replace key := le_of_mul_le_mul_right (c := θ * p) (key.trans (by nlinarith)) (pos_of_mul_pos_right (many.trans_lt' (by positivity)) hθ.1.le)
  grw [rk_le_portion e top (a := fun s => proj F (P s) * a) (fun s => .mul poly' (.proj _) small) (Y := Y) (fun s => on (.inl s))
    (X := (oper (W.wide j) R a).preimage (.inter fun s => (oper (W.wide j) R (proj F (P s))).preimage (Y s)))
    fun s x => by simp +contextual [oper_mul _ R (.proj _) small]] at key
  exact le_of_mul_le_mul_left (le_trans (by linarith) (portion_square_le g A (fun s => place 𝔇 (Y s)) poly poly' ne t)) p₀

end SteinbergRankThree.Coordinates.Many.Thick
