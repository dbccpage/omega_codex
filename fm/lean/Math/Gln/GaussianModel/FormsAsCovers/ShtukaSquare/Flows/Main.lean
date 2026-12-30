import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.RealExponents
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.LongProduct
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Lemmas
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Separation

noncomputable section

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur.True
open Grand.Variety (late Consts Serves emb emb_mk)
open scoped Pointwise

section
variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} (X : Tower K F late σ d)

def Scales (γ : F →ₒ F) (c : ℚ) : Prop := ∃ (h : IsAuto K γ) (p : 0 < c), X.Above (X.map h p)

variable {X} {γ : F →ₒ F} {c : ℚ} {D : σ → ℝ} {s : UltraPower F late}

theorem Scales.const (h : Scales X γ c) (a) : ∃ b, UltraPower.map late γ (emb (UltraPower K late) _ a) = emb (UltraPower K late) _ b := by
  obtain ⟨ψ, e⟩ := h.1.const
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late a
  exact ⟨.mk late fun i => ψ (a i), by simp only [emb_mk, UltraPower.map_mk, e]⟩

variable [NeZero d]

theorem degree_nonneg (m : s ∈ X.𝒜 D) (u : IsUnit s) : 0 ≤ D := fun j => le_of_not_gt fun l =>
  (len_pos X (t := fun _ => -D j) fun _ => neg_pos.2 l).not_ge <| (size_single u).ge.trans <|
    (size_le_len (Set.singleton_subset_iff.2 m)).trans_eq (X.len_eq_zero fun p => by simpa using p j)

variable [Serves K F] [Nonempty σ]

theorem Scales.mem (h : Scales X γ c) (m : s ∈ X.𝒜 ((c : ℝ) • D)) : UltraPower.map late γ s ∈ X.𝒜 D :=
  termwise_const γ s ▸ Tower.termwise_mem (fun _ => h.2.2) (by rwa [← Rat.cast_smul_eq_qsmul ℝ])

theorem Scales.size_le (h : Scales X γ c) {M} (g : Graded X M) (t) : (c : ℝ) ^ (d * Fintype.card σ) * size X (UltraPower.map late γ '' M) t ≤ size X M ((c : ℝ) • t) := by
  have p := h.2.1
  have q := X.v_pos
  have g' : Graded X (UltraPower.map late γ '' M) :=
    let ⟨D, sub⟩ := g; ⟨(c : ℝ)⁻¹ • D, Set.image_subset_iff.2 fun _ m => h.mem (by rw [smul_inv_smul₀ (by positivity)]; exact sub m)⟩
  refine (le_div_iff₀' (by positivity)).1 (le_of_forall_lt fun v l => ?_)
  obtain ⟨N, sub, fin, l⟩ := Set.exists_subset_image_finite_and.1 (g'.exists_finite l)
  grw [← g.size_le sub]
  refine l.trans_le ?_
  have := fin.fintype
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (QuaternionForms.Rk_ne_top (X.fg_image ..) _))
    (Tower.Rk_termwise (fun _ => h.2.2) (Subtype.val : N → _) Empty.elim (fun _ => t) 0)
  have e (s : Empty → _) (t) : X.image s t = ⊥ := iSup_of_empty _
  simp only [e, termwise_const, ENNReal.toReal_mul, ← size_range, Subtype.range_coe, ← Rat.cast_smul_eq_qsmul ℝ] at le
  rw [ENNReal.toReal_ofReal (by positivity), ← Set.image_eq_range] at le
  exact le.trans_eq (by field_simp)

end

open Grand GaussianFoundations FormsAsCovers.Blur.Diagonal
open QuaternionForms hiding red ulim len
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n) {K : Type} [OpField K] [Consts K S.F] (X : Tower K S.F late (Fin 2) S.d)

def degrees : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ := ⟨⟨fun D => ![D.1, D.2], by simp⟩, by simp⟩

structure HasFlows : Prop where
  sec {D : ℝ × ℝ} {f : S.R} : f ∈ S.sec D ↔ f ∈ X.𝒜 (degrees D) ∧ f ∈ S.poly
  const (c : UltraPower K late) : emb _ S.R c ∈ S.poly
  size_eq (M D) : S.size M D = size X M (degrees D)
  root {k : ℕ} : k ≠ 0 → Scales X (S.root k) k
  inv {k : ℕ} : k ≠ 0 → ∃ ψ, (∀ s, S.root k (ψ s) = s) ∧ Scales X ψ (k : ℚ)⁻¹ ∧ S.Lifts ψ (Sht.flow _ n (Real.log k)) (Sht.flow _ n (Real.log k))

namespace HasFlows
variable {S X} [NeZero S.d] [Serves K S.F] (h : HasFlows S X) {A : Set (Label n)} {θ : ℝ} {D : ℝ × ℝ} {k : ℕ}

omit [NeZero S.d] in
theorem cancel {ψ : S.F →ₒ S.F} (e : ∀ s, S.root k (ψ s) = s) (s : S.R) : UltraPower.map late (S.root k) (UltraPower.map late ψ s) = s := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; simp only [UltraPower.map_mk, e]

def flow : Flow X where
  root k := UltraPower.map late (S.root k)
  onto ne s := let ⟨_, e, _⟩ := h.inv ne; ⟨_, cancel e s⟩
  const ne c := let ⟨_, e, s, _⟩ := h.inv ne; let ⟨b, k⟩ := s.const c; ⟨b, (congrArg _ k.symm).trans (cancel e _)⟩
  mem {k s D} ne := ⟨fun m => by
    obtain ⟨ψ, e, scale, -⟩ := h.inv ne
    exact OpHom.injective _ (cancel e (UltraPower.map late (S.root k) s)) ▸ scale.mem (by simpa [ne]), fun m => (h.root ne).mem (by simpa)⟩
  size {k M} ne g t := le_antisymm (by
    obtain ⟨ψ, e, scale, -⟩ := h.inv ne
    obtain ⟨D, sub⟩ := g
    have := scale.size_le (M := UltraPower.map late (S.root k) '' M) ⟨(k : ℝ)⁻¹ • D, Set.image_subset_iff.2 fun _ m => (h.root ne).mem (by simpa [ne] using sub m)⟩ ((k : ℝ) • t)
    have back (s) := OpHom.injective _ (cancel e (UltraPower.map late (S.root k) s))
    rw [← inv_mul_le_iff₀ (by positivity)]
    simpa [Set.image_image, back, ne] using this) (by simpa using (h.root ne).size_le g t)

include h

omit [NeZero S.d] [Serves K S.F] in
theorem const_mem (c : UltraPower K late) : emb _ S.R c ∈ S.sec 0 := h.sec.2 ⟨map_zero degrees ▸ X.const_mem c, h.const c⟩

omit [NeZero S.d] [Serves K S.F] in
theorem sub : S.eqns A θ D ⊆ X.𝒜 (degrees D) := fun _ m => (h.sec.1 m.1).1

omit [NeZero S.d] [Serves K S.F] in
theorem ideal (A θ D) : IsIdeal X (S.eqns A θ D) := ⟨⟨_, h.sub⟩, fun g _ m => ⟨S.copy_mem g m.1, m.2.copy g⟩⟩

theorem unit (p : 0 ≤ θ) (ne : ∃ f ∈ S.eqns A θ D, f ≠ 0) {x : ℝ} (pos : 0 ≤ x) : ∃ u ∈ S.eqns A (x * θ) (x • D), IsUnit u := by
  obtain ⟨f, m, ne⟩ := ne
  obtain ⟨u, unit, mem⟩ := Flows.exists_unit (UltraPower K late) (S.sec D ⊓ S.vanishing A θ) (fun a b f m =>
    ⟨by simpa using S.mul_mem (S.mul_mem (h.const_mem a) m.1) (h.const_mem b), (Pair.Nearly.mul_left m.2 (h.const a)).mul_right (h.const b)⟩) m ne
  obtain ⟨sec, near⟩ : u ∈ S.eqns A θ D := one_smul 𝔖 u ▸ mem 1
  have nonneg := degree_nonneg (h.sec.1 sec).1 unit
  let Θ (k : ℕ) := S.theta ((x - ⌊x * k⌋₊ / k) • D)
  have theta (k) : Θ k ∈ S.sec _ := (Square.IsDenom.theta (smul_nonneg (sub_nonneg.2 (div_le_of_le_mul₀ k.cast_nonneg pos (Nat.floor_le (by positivity)))) ⟨nonneg 0, nonneg 1⟩)).mem
  have one (k) : ‖(Θ * S.term frame u x) k‖ = 1 := isUnit_iff_rank.1 <|
    (((S.Θ.val_isUnit _).map S.fst).mul ((S.Θ.val_isUnit _).map S.snd)).mul ((unit.map (UltraPower.map late (S.root k))).map (standardTensorPower frame _))
  have all : ∀ᶠ k in late, (Θ * S.term frame u x) k ∈ S.sec (x • D) := Square.eventually_ne_zero₂.mono fun k ne =>
    (congrArg (_ ∈ S.sec ·) (by module)).mp (S.mul_mem (theta k) (Square.tensorPow_mem_sec (fr := frame) (S.root_mem ne sec) ⌊x * k⌋₊))
  obtain ⟨κ, a, b, c, e, f⟩ := ((Square.along_mem all).and <| (Square.nearly_long near (S.poly_mem sec) p zero_le_one frame x).and <|
    (Pair.along_poly fun k => S.poly_mem (theta k)).and <| (Blur.Model.along_mul Θ (S.term frame u x)).and (Blur.Model.along_norm (Θ * S.term frame u x))).exists
  exact ⟨_, ⟨a, by simpa [e] using b.mul_left c⟩, isUnit_iff_rank.2 (tendsto_nhds_unique (f.congr one) tendsto_const_nhds)⟩

theorem filtration (p : 0 ≤ θ) (ne : ∃ f ∈ S.eqns A θ D, f ≠ 0) : h.flow.IsFiltration (fun x => S.eqns A (x * θ) (x • D)) (degrees D) where
  sec x := map_smul degrees x D ▸ h.sub
  copy _ := (h.ideal ..).copy
  one := ⟨by simpa using S.one_mem, by simpa using Pair.Nearly.of_poly S.poly.one_mem⟩
  mul _ _ := Set.mul_subset_iff.2 fun _ a _ b => ⟨by simpa only [add_smul] using S.mul_mem a.1 b.1, by simpa [add_mul] using a.2.mul b.2⟩
  unit := h.unit p ne
  root {k} ne x := by
    have pos : (0 : ℝ) < k := by positivity
    obtain ⟨ψ, e, scale, lifts⟩ := h.inv ne
    refine le_antisymm (Set.image_subset_iff.2 fun f m => ⟨?_, ?_⟩) fun f m => ⟨_, ⟨h.sec.2 ⟨scale.mem ?_, lifts.poly (S.poly_mem m.1)⟩, ?_⟩, cancel e f⟩
    · simpa [flow, mul_smul, ne] using S.root_mem ne m.1
    · simpa [flow, mul_assoc, ne] using Square.nearly_root m.2 ne
    · simpa [mul_smul, ne] using h.sub m
    · simpa only [Real.exp_log pos, mul_assoc] using m.2.flow lifts

omit [NeZero S.d] [Serves K S.F] in
theorem closure_le (Y : Set S.R) (k) : AddSubgroup.closure (power Y k * .range (emb (UltraPower K late) S.R)) ≤ S.tensorPowerCombinations frame Y k := (AddSubgroup.closure_le _).2 <| by
  induction k with
  | zero => rw [power, one_mul]; exact Set.range_subset_iff.2 h.const_mem
  | succ k i => rw [power, mul_assoc]; exact (Set.mul_subset_mul_left i).trans AddSubgroup.subset_closure

theorem hasVolumes (H : Long.HasVolumes X) (A) : S.HasVolumes A where
  form {D D'} ne le := by
    have ne' : ∃ f ∈ S.eqns A 1 D', f ≠ 0 := by
      obtain ⟨f, m, ne⟩ := ne
      obtain ⟨sec, τ, -, e⟩ := Square.IsDenom.theta (S := S) (sub_nonneg.2 le)
      exact ⟨_, ⟨by simpa using S.mul_mem sec m.1, m.2.mul_left (S.poly_mem sec)⟩, fun z => ne (by simpa [← mul_assoc, e] using congrArg (τ * ·) z)⟩
    obtain ⟨P, deg, e⟩ := exists_polynomial (E := fun j x => S.eqns A (x * 1) (x • ![D, D'] j)) (D := fun j => degrees (![D, D'] j))
      (Fin.forall_fin_two.2 ⟨h.filtration zero_le_one ne, h.filtration zero_le_one ne'⟩) H
    let ι (m : Fin 2 ⊕ Fin 2 →₀ ℕ) := ((m (.inl 0), m (.inl 1), m (.inr 0)), m (.inr 1))
    have inj : ι.Injective := fun a b => by simp +contextual [ι, Finsupp.ext_iff, Fin.forall_fin_two]
    refine ⟨P.support.image ι, ι.extend (P.coeff ·) 0, Finset.forall_mem_image.2 fun m k => ?_, fun θ x δ y a p b q => ?_⟩
    · simpa [ι, Finsupp.weight_apply, Finsupp.sum_fintype, add_assoc, mul_comm] using deg (MvPolynomial.mem_support_iff.1 k)
    · simpa [Finset.sum_image inj.injOn, inj.extend_apply, MvPolynomial.eval_eq', mul_assoc]
        using e ![θ, δ] (Fin.forall_fin_two.2 ⟨x, y⟩) (degrees (a, b)) (Fin.forall_fin_two.2 ⟨p, q⟩) |> (h.size_eq ..).trans |>.trans (congrArg (MvPolynomial.eval · P)
          (rfl : _ = Sum.elim ![θ, δ] ![a, b]))
  self {D θ δ a b} ne x y p q := by
    simpa only [h.size_eq, mul_one] using (h.filtration zero_le_one ne).size_self H x y (t := degrees (a, b)) (Fin.forall_fin_two.2 ⟨p, q⟩)
  bogomolov {D D' θ δ δ' a b F B} pθ pδ le p q gens row apart long := by
    simp only [h.size_eq]
    by_cases! ne : (∀ f ∈ S.eqns A θ D, f = 0) ∨ ∀ f ∈ S.eqns A δ D', f = 0
    · have : size X (S.eqns A θ D * S.eqns A δ D') (degrees (a, b)) = 0 := congrArg ENNReal.toReal <| Rk.eq_zero <| spread_le_iff.2 <| by
        rintro _ ⟨f, x, g, y, rfl⟩ ξ -
        obtain z | z := ne; exacts [by simp [z f x], by simp [z g y]]
      simpa [this] using mul_nonneg size_nonneg size_nonneg
    have full {θ D} (p : 0 ≤ θ) (ne : ∃ f ∈ S.eqns A θ D, f ≠ 0) : h.flow.IsFull (S.eqns A θ D) := by simpa using (h.filtration p ne).full zero_le_one
    have sec : ↑B ∪ S.eqns A δ D' ⊆ S.sec D' := Set.union_subset row fun _ => And.left
    have sec' : ↑B ∪ S.eqns A δ D' ⊆ X.𝒜 (degrees D') := fun _ m => (h.sec.1 (sec m)).1
    have combos (k) : S.tensorPowerCombinations frame (B ∪ S.eqns A δ D') k ≤ S.sec (k • D') := by
      induction k with
      | zero => rw [zero_smul]; rfl
      | succ k i => exact (AddSubgroup.closure_le _).2 (by rintro _ ⟨_, ⟨f, x, rfl⟩, g, y, rfl⟩; rw [succ_nsmul']; exact S.mul_mem (Square.move_mem (sec x) _) (i y))
    have shrinks : h.flow.Shrinks (B ∪ S.eqns A δ D') (S.eqns A δ' D') := fun u m =>
      (Square.shrink_mem fun k => combos k (h.closure_le _ k (m k))).and (long frame u fun k => h.closure_le _ k (m k))
    rw [(h.ideal A θ D).size_comm (h.ideal A δ D'), (h.ideal A θ D).size_comm (h.ideal A δ' D'), size_single isUnit_one, add_comm D, map_add, map_add]
    refine le_trans ?_ (shrinks.bogomolov H sec' (h.ideal ..).1 (full pθ ne.1) h.sub (full (pδ.le.trans le) ne.2) Set.subset_union_right (Fin.forall_fin_two.2 ⟨p, q⟩))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ((h.ideal A θ D).size_union_le (h.ideal A δ D') h.sub sec' Set.subset_union_right
      ((mul_comm_of fun f x g y => (apart f x g y).commute).trans_le (Set.mul_subset_mul Set.subset_union_left gens))) _) size_nonneg

end HasFlows
end FormsAsCovers.Blur.Flows
