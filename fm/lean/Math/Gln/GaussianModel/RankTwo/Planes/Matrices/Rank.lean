import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame
import Gln.GaussianModel.RankTwo.Planes.Matrices.KernelsAndImages
import Gln.GaussianModel.RankTwo.Planes.Matrices.SiegelLemma
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix Topology
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
variable {τ : Scale} {Q : Width τ} {ι ι' : τ → Type} {κ κ' : Type} [Finite κ] [Finite κ']

theorem Entries.diagonal_of {P} [SumClosed P] [∀ i, DecidableEq (ι i)] {α : Type} [Nonempty α] (f : τ → α → Qbar) (p : τ → α → Prop) {d : ∀ i, ι i → α}
    (e : ∀ᶠ i in τ.𝒰, ∀ j, p i (d i j)) (h : ∀ k : τ → α, (∀ᶠ i in τ.𝒰, p i (k i)) → P fun i => f i (k i)) :
    Entries P fun i => Matrix.diagonal fun j => f i (d i j) :=
  (Entries.of_fun (a := fun i => .of fun j (_ : Unit) => f i (d i j)) f p (e.mono fun _ e j _ => ⟨_, e j, rfl⟩) h).of_entries
    (.of_forall fun i u v => (eq_or_ne u v).symm.imp (diagonal_apply_ne _) fun e => ⟨v, (), by simp [e]⟩)

theorem Width.le_of_nearly {k n : τ → ℕ} {s t : ℝ} (m : ℕ) (h : Q.Ratio k s) (h' : Q.Ratio n t) (l : ∀ᶠ i in τ.𝒰, m * k i ≤ (m + 1) * n i) :
    m * s ≤ (m + 1) * t :=
  le_of_tendsto_of_tendsto (h.const_mul _) (h'.const_mul _) (l.mono fun _ l => by simp only [← mul_div_assoc]; gcongr ?_ / _; exact mod_cast l)

namespace Frame
variable [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {L : Lin} [World L] {W : AllFields τ L} (F : Frame W Q) (A : Space Q ι κ) (B : Space Q ι' κ')
  {x : τ → Qbar} {a : ∀ i, Matrix (ι' i) (ι i) Qbar}

theorem range_mod_le_red [Reductions L] {V} (h : Entries (W.Integral V) a) : ((F.mod V).op A B a).range ≤ red V (F.op A B a).range :=
  Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ((F.reduces A B h).mapsTo (X := ⊤) (by simp) x (by simp))

private theorem rk_diagonal [∀ i, DecidableEq (ι i)] {d : ∀ i, ι i → ℕ} {C : ℝ} (h : ∀ᶠ i in τ.𝒰, ∀ j, d i j ≠ 0 ∧ d i j ≤ Real.exp (C * τ.N i)) :
    rk (F.sub A) ≤ rk (F.op A A fun i => diagonal fun j => (d i j : Qbar)).range := by
  obtain ⟨M, big⟩ := exists_nat_ge (Real.exp (C + 1))
  have pos : 0 < M := mod_cast (Real.exp_pos _).trans_le big
  have diag P [SumClosed P] f := Entries.diagonal_of (P := P) f (fun i (k : ℕ) => k ≠ 0 ∧ k ≤ Real.exp (C * τ.N i)) h
  have frac {k : τ → ℕ} (l : ∀ i, k i ≤ M ^ τ.N i) : Adm fun i => (k i / M ^ τ.N i : Qbar) := by
    simpa [div_eq_mul_inv] using (Adm.int (n := fun i => k i) (C := Real.log M) (.of_forall fun i => by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by simpa)]; simpa using (Nat.cast_le (α := ℝ)).2 (l i))).mul (.pow (n := τ.N) (M : Qbar)⁻¹ ⟨1, by simp⟩)
  have hd := diag Adm (fun _ k => k) fun k e => by simpa using Adm.int (n := fun i => k i) (C := C) (by simpa using e.mono fun _ h => h.2)
  have hq := diag Adm (fun i k => (M ^ τ.N i / k : ℕ) / M ^ τ.N i) fun k _ => frac fun _ => Nat.div_le_self ..
  have hr := diag (W.Vanishes W.infty) (fun i k => (M ^ τ.N i % k : ℕ) / M ^ τ.N i) fun k e => by
    have := AllFields.SizeOn.of_abs (W := W) (Z := Function.support W.infty.1) (Rat.castHom _) (y := fun i => (M ^ τ.N i % k i : ℕ) / M ^ τ.N i)
      (by simpa using frac fun _ => Nat.mod_le ..) (.single none (-1)) fun v ⟨z, m, n⟩ c l => e.mono fun i e => ?_
    · simpa [AllFields.infty] using this
    obtain rfl : v = none := by_contra fun k => (min_eq_iff.1 (congrArg (·.1 z) (W.rat.div_inf k))).elim (n ·.1) (m ·.1)
    have abs (q : ℚ) : Spot.abs none q ≤ |(q : ℝ)| := by simp [Spot.abs, NumberField.house, pi_norm_le_iff_of_nonneg, ← Rat.norm_cast_real]
    refine (abs _).trans ?_
    rw [abs_of_nonneg (by positivity)]; push_cast
    calc _ ≤ Real.exp (C * τ.N i) / Real.exp (C + 1) ^ τ.N i := by gcongr; exact e.2.trans' (mod_cast (Nat.mod_lt _ (by omega)).le)
      _ = Real.exp (-1 * τ.N i) := by rw [← Real.exp_nat_mul, ← Real.exp_sub]; ring_nf
      _ ≤ _ := by gcongr; simpa using l.le
  replace hr : Entries (W.Vanishes W.infty) fun i => 1 - (diagonal fun j => (d i j : Qbar)) * diagonal fun j => ((M ^ τ.N i / d i j : ℕ) / M ^ τ.N i : Qbar) :=
    hr.congr <| .of_forall fun i => by
      rw [diagonal_mul_diagonal, eq_sub_iff_add_eq, diagonal_add, ← diagonal_one]; congr 1; ext j
      rw [← mul_div_assoc, ← add_div, div_eq_one_iff_eq (by simp [pos.ne'])]; exact mod_cast Nat.mod_add_div ..
  have k := F.range_mod_le_red A A (Entries.one.sub (hr.mono fun _ h => h.mono (neg_nonpos.2 W.infty_nonneg)))
  simp only [sub_sub_cancel] at k
  rw [← F.mod_congr A A ⟨W.infty_nonneg, by simp⟩ .one hr, ← F.op_comp A A A hd hq] at k
  rw [← (red W.infty).rk_eq, F.red_sub]
  refine (rk_mono (le_trans (fun x m => Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, (Acts.mem_sub _ A).1 m⟩) k)).trans ?_
  rw [Spec.rk_eq, Lin.Map.range, Lin.Map.image_comp]; exact rk_mono (Lin.Map.image_mono _ le_top)

private theorem le_of_all {s t : ℝ} (h : ∀ m : ℕ, m * s ≤ (m + 1) * t) : s ≤ t := not_lt.1 fun l =>
  let ⟨m, k⟩ := exists_lt_nsmul (sub_pos.2 l) t; by rw [nsmul_eq_mul] at k; linarith [h m]

private theorem rk_injective (h : Entries Adm a) (inj : ∀ i x, a i *ᵥ x = 0 → x = 0) : rk (F.sub A) ≤ rk (F.op A B a).range := le_of_all fun m => by
  classical
  obtain ⟨P, b, d, C, hb, e⟩ := Siegel.exists_diagonal (ι' := fun _ => Empty) .zero h A.poly (fun i x _ => inj i x) m
  let E := B.comap (fun i => ((↑) : P i → _)) (.of_forall fun _ => Subtype.val_injective)
  refine (Q.le_of_nearly m (F.ratio_sub A) (F.ratio_sub E) (e.mono fun _ h => by simpa using h.1)).trans ?_
  gcongr ?_ * ?_
  have hp : Entries Adm fun i => (1 : Matrix (ι' i) (ι' i) Qbar).submatrix ((↑) : P i → _) id := Entries.one.submatrix ..
  refine (rk_diagonal F E (e.mono fun _ h => h.2.1)).trans ?_
  rw [← F.op_congr E E ((hp.mul h B.poly).mul hb A.poly) (e.mono fun i h => by rw [← h.2.2.2]; congr 1; ext; simp [mul_apply, one_apply]),
    ← F.op_comp E A E (hp.mul h B.poly) hb, ← F.op_comp A B E hp h]
  simp only [Lin.Map.image_comp]
  exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _ le_top))

instance faithful : F.Faithful where
  ratio_rank {ι ι' _ _ κ κ' _ _} A B a h := by
    classical
    choose f li _ using fun i => Siegel.exists_rows (a i)ᵀ
    choose g _ ker using fun i => Siegel.exists_rows (a i)
    let D := A.comap f (.of_forall fun i => .of_comp (f := (a i)ᵀ) (li i).injective)
    have r : Q.Ratio (fun i => (a i).rank) (rk (F.sub D)) := by simpa using F.ratio_sub D
    convert r using 1
    refine le_antisymm ?_ ((rk_injective F D B (h.submatrix (fun _ => id) f) fun i x z => mulVec_injective_iff.2 (li i) (z.trans (mulVec_zero _).symm)).trans ?_)
    · suffices rk (F.sub A) ≤ rk (F.sub D) + rk (F.sub A ⊓ (F.op A B a).ker) by linarith [F.image_sub A B h ▸ (F.op A B a).rk_exact (F.sub A)]
      refine le_of_all fun m => ?_
      obtain ⟨P, b, d, C, hb, e⟩ := Siegel.exists_diagonal (h.submatrix g fun _ => id) .one A.poly (by simp +contextual) m
      let E := A.comap (fun i => ((↑) : P i → _)) (.of_forall fun _ => Subtype.val_injective)
      refine (Q.le_of_nearly m (F.ratio_sub A) (Q.ratio_add r (F.ratio_sub E)) (e.mono fun _ h => by simpa using h.1)).trans ?_
      gcongr _ * (_ + ?_)
      have hp : Entries Adm fun i => (1 : Matrix (ι i) (ι i) Qbar).submatrix ((↑) : P i → _) id := Entries.one.submatrix ..
      refine (rk_diagonal F E (e.mono fun _ h => h.2.1)).trans ?_
      rw [← F.op_congr E E (hp.mul hb A.poly) (e.mono fun _ h => h.2.2.2), ← F.op_comp E A E hp hb, Lin.Map.range, Lin.Map.image_comp]
      have z : ∀ᶠ i in τ.𝒰, a i * b i = 0 := e.mono fun i h => Matrix.ext fun u j => congrFun (ker i (b i · j) (funext fun k => congrFun₂ h.2.2.1 k j)) u
      exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_le_iff.2 fun x _ => by
        simp [F.op_mem E A hb, F.op_op E A B h hb, F.op_congr E B (h.mul hb A.poly) z]))
    · rw [show (fun i => (a i).submatrix id (f i)) = fun i => a i * (1 : Matrix (ι i) (ι i) Qbar).submatrix id (f i) by ext; simp [mul_apply, one_apply],
        ← F.op_comp D A B h (Entries.one.submatrix ..), Lin.Map.range, Lin.Map.image_comp]
      exact rk_mono (Lin.Map.image_mono _ le_top)

theorem injective_scalar (h : Adm x) (n : ∀ᶠ i in τ.𝒰, x i ≠ 0) : Function.Injective (F.act fun i => x i • 1) := by
  refine (injective_iff_map_eq_zero _).2 fun v z => F.eq_zero_of_op (.block Q) (.block Q) (.scalar h) (n.mono fun i n u v => by simp [smul_mulVec, n])
    ((F.mem_sub _).2 (by simp [F.op_block, F.act_one])) (by rwa [F.op_block])

theorem act_scalar {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {b : ∀ _ : τ, Matrix Unit Unit K} (h : Adic.Admissible b)
    (eq : ∀ᶠ i in τ.𝒰, x i = e (b i () ())) : (F.act fun i => x i • 1) = (W.wide e).act ((Chart.unit τ).kernel b) := by
  have a : Adic.Admissible fun i => b i () () • (1 : Matrix (Fin (Q i)) (Fin (Q i)) K) := Adic.Admissible.smul h .one
  have one : (W.wide e).act (F.chart.kernel fun _ => 1) = 1 := by simpa [F.act_one] using (F.act_eq e .one).symm
  rw [← F.act_congr (.of_admissible e a) (eq.mono fun i eq => by ext; simp [eq, one_apply, apply_ite e]), F.act_eq e a,
    ← mul_one ((W.wide e).act ((Chart.unit τ).kernel b)), ← one, ← (W.wide e).act_tens _ _ (by simp) h .one]
  refine congrArg _ (Chart.kernel_eq (fun _ u => ((), u)) (fun i u v x y => ?_) (by simp) (by simp))
  rw [Chart.links_tens]; simp [Chart.Links, Chart.unit]

private theorem exists_scalar (h : Adm x) : ∃ f : L.Map Unit Unit, On ∅ f.graph ∧ ∀ {Q} (F : Frame W Q), (F.act fun i => x i • 1) = f := by
  obtain ⟨K, _, _, e, b, h, eq⟩ := (Entries.of_eq (a := fun i => .of fun _ _ : Unit => x i) h (by simp)).exists_admissible
  exact ⟨_, by simpa using! (W.wide e).on_act (Chart.unit τ) h, fun F => F.act_scalar e h (eq.mono fun _ h => congrFun₂ h () ())⟩

theorem on_scalar (h : Adm x) : On ∅ (F.act fun i => x i • 1).graph := let ⟨_, o, e⟩ := exists_scalar (W := W) h; e F ▸ o

theorem scalar_eq {Q'} (F' : Frame W Q') (h : Adm x) : (F.act fun i => x i • 1) = F'.act fun i => x i • 1 :=
  let ⟨_, _, e⟩ := exists_scalar (W := W) h; (e F).trans (e F').symm

end Frame
end RankTwoForms.Planes
