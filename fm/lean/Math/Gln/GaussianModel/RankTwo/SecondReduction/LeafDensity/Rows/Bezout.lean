import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.UniformRows
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.Moebius
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.BezoutForProducts

noncomputable section
namespace RankTwoForms.Integers.Dense.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Points.Rows Filter Topology Finset ValuedField Lin.Sub
open Lattices hiding move
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Q : Width τ} {σ Θ : ℝ} {T : Set Site}

abbrev onRow (b : F.I → G) (k : Int F) : F.Pt := fun i => (b i, -(intEmb (F.p i).gen * k.val i))

theorem onRow_val (k : Int F) (i) : OnRow (F.p i) (-(intEmb (F.p i).gen * k.val i)) := by
  obtain ⟨m, u, n, e⟩ := (k i).exists_fraction
  have : k.val i * intEmb u = intEmb m := by simpa using congrArg (Grid.LocalRingAtPrime.toQbar _) e
  exact ⟨-m, u, n, eq_div_of_mul_eq (intEmb_ne (by rintro rfl; simp at n)) (by simp [mul_assoc, this])⟩

section
variable (Φ : Frame W Q) (κ : Type) [Finite κ] (ε : ℝ) (A : F.Pt → F.K.Sub Unit)

def condition (b : F.I → G) (k : Int F) : F.K.Sub κ := F.explicit Φ κ ε (fun i => -(intEmb (F.p i).gen * k.val i)) ⊔ (A (onRow b k)).pow κ

def collision (Θ : ℝ) (b : F.I → G) (S : Finset (Int F)) : F.K.Mod κ := S.inf fun k => ball Θ ⊔ sub (condition Φ κ ε A b k)

def gaussLen (Y Z : F.K.Mod Unit) (b : F.I → G) : ℝ := F.index fun n => len Y (Z ⊔ sub (A (F.gaussPt b n)))

theorem collision_move [Q.Linear] {g} (h : ∀ z, perm g (A z) = A z) (b S) : collision (Φ.move g) κ ε A Θ b S = move g (collision Φ κ ε A Θ b S) := by
  have e (c) : F.explicit (Φ.move g) κ ε c = perm g (F.explicit Φ κ ε c) := by
    rw [Far.explicit, Far.explicit, ← F.limit.lim_perm]; simp only [Acts.jet, Acts.oper, Frame.op_move, Hom.map_preimage, Lax.map_bot]
  simp [collision, condition, e, h]

end

variable {A : F.Pt → F.K.Sub Unit} {κ : Type} [Finite κ]

theorem len_collision_mem {Φ : Frame W Q} {ε b S} {Y Z : F.K.Mod κ} (y : Y ≤ ball 0) (p : 0 ≤ Θ) :
    len Y (Z ⊔ collision Φ κ ε A Θ b S) ∈ Set.Icc 0 (Θ * Nat.card κ) :=
  ⟨len_nonneg .., len_le_mul_card p (le_sup_of_le_right (Finset.le_inf fun _ _ => le_sup_of_le_left (by simpa using (twist Θ).mono y)))⟩

theorem len_sup_mem {k} {Y Z : F.K.Mod κ} (p : 0 ≤ k) (h : twist k Y ≤ Z) (X) : len Y (Z ⊔ X) ∈ Set.Icc 0 (k * Nat.card κ) :=
  ⟨len_nonneg .., len_le_mul_card p (le_sup_of_le_left h)⟩

theorem gaussLen_mem {k} {Y Z} (p : 0 ≤ k) (h : twist k Y ≤ Z) (b) : gaussLen A Y Z b ∈ Set.Icc 0 k := F.index.mem_Icc fun _ => by simpa using len_sup_mem p h _

variable (A κ) in
def Bezout (Φ : Frame W Q) (ε Θ d : ℝ) (n : ℕ) : Prop := ∀ k > 0, ∀ Y ≤ ball 0, ∀ Z ≤ ball 0, twist k Y ≤ Z → Lies Φ.sitesᶜ Y → Lies Φ.sitesᶜ Z →
  ∀ w, IsLaw w → ∀ S : _ → Finset (Int F), (∀ b, #(S b) ≤ n) →
    (w fun b => (Q.scale * len (Y.pow κ) (Z.pow κ ⊔ collision Φ κ ε A Θ b (S b)) - (Θ + 1) * gaussLen A Y Z b)⁺) ≤ k * d

theorem _root_.RankTwoForms.Integers.Dense.IsPlain.bezout (h : IsPlain T A σ) : ∃ d ≥ 0, ∀ Θ > 0, ∀ M, ∀ᶠ e in 𝓝[>] 0, ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), Φ.sites = T →
    ∀ (κ : Type) [Finite κ], Θ + 1 ≤ Nat.card κ * Q.scale → ∀ ε, ε * Q.scale = e → ∀ n : ℕ, n * e ≤ M → Bezout A κ Φ ε Θ d n := by
  obtain ⟨X, U, cU, dis, a, r, formula, rfl⟩ := h.formula
  obtain ⟨d, hd, good⟩ := exists_good formula r
  refine ⟨d + 1, by positivity, fun Θ hΘ M => ?_⟩
  obtain ⟨e, he, good⟩ := good (|M| + (Θ + 1)) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT he, Ioc_mem_nhdsGT one_half_pos]
  rintro _ ⟨hε, thin⟩ ⟨-, half⟩ Q _ Φ rfl κ _ card ε rfl n mass k hk Y y Z z kill oy oz w law S count
  obtain ⟨D⟩ := F.nonempty_atDepth hΘ
  obtain ⟨Y', Z', V, cV, ty, tz, pair⟩ := D.exists_pair y z hk.le kill
  have := formula.hasLim
  clear h
  wlog off : Disjoint Φ.sites V generalizing Φ with H
  · obtain ⟨⟨T, t, c, u⟩, T', t', c', v⟩ := And.intro oy oz
    obtain ⟨g, fix, off⟩ := exists_perm_disjoint ((c.union c').union cU) cV Φ.finite.countable
      (((Set.subset_compl_iff_disjoint_left.1 t).union_right (Set.subset_compl_iff_disjoint_left.1 t')).union_right dis)
    have fix (s m) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm
    have u := u _ fun s m => fix s (.inl (.inl m)); have v := v _ fun s m => fix s (.inl (.inr m))
    refine le_of_eq_of_le (w.congr fun b => ?_) (H (Φ.move g⁻¹) ?_ (by simpa only [u, Planes.Frame.sites_move, Equiv.image_compl] using Lies.image oy g⁻¹)
      (by simpa only [v, Planes.Frame.sites_move, Equiv.image_compl] using Lies.image oz g⁻¹) ?_)
    · rw [collision_move _ _ _ (F.valueOf X) fun _ => On.fixed (F.limit.on_lim (.of_forall fun _ => a ..)) fun s m => fix s (.inr m), ← len_move g⁻¹]; simp [u, v]
    · rw [Frame.sites_move, ← Site.image_of_fix fun s m => fix s (.inr m)]; exact Set.disjoint_image_of_injective (Equiv.injective _) dis
    · simpa using Set.disjoint_image_of_injective g.symm.injective off
  have q : 0 < Q.scale := pos_of_mul_pos_right (by linarith : 0 < Nat.card κ * Q.scale) (by simp)
  have hε := pos_of_mul_pos_left hε q.le
  have a (i B z) := On.compl (a i B z) dis
  have cancel (x) := div_mul_cancel₀ x q.ne'
  have fits : ε + Θ / Q.scale ≤ Nat.card κ := by field_simp; linarith
  have fits' : ε ≤ Nat.card κ := le_trans (le_add_of_nonneg_right (by positivity)) fits
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, ε + Θ / Q.scale ≤ m * ε ∧ m * ε ≤ (Θ + 1) / Q.scale + 0 :=
    ⟨⌈(ε + Θ / Q.scale) / ε⌉₊, (div_le_iff₀ hε).1 (Nat.le_ceil _), by grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; linarith⟩
  let ψ (i) (φ : _ → ℝ) (x : Lattices.Lat × Lattices.Lat) (j : ℕ) :=
    (Q.scale * φ x - (Θ + 1) * exc (Y' i) (Z' i ⊔ (D.D i).red (X i (basis x.1) (gaussRoot (F.p i) ^ j))))⁺
  have main : ∀ᶠ i in F.𝒰, ∃ φ, (D.D i).IsBound Φ (X i) (Y' i) (Z' i) ε (ε + Θ / Q.scale) n φ ∧
      ∀ l, ∑ j, slopes (F.p i) (ψ i φ (l, neighbourLattice₂ (F.p i) l j)) ≤ k / Θ * (d + 1) * (F.p i : ℕ) := by
    filter_upwards [good, D.eq, ((tendsto_natCast_atTop_atTop.comp F.tendsto).const_mul_atTop (div_pos hk hΘ)).eventually_ge_atTop
      (Q.scale * (ε + Θ / Q.scale) * (1 + m))] with i good e big
    rw [Function.comp] at big
    obtain ⟨φ, bound, sum⟩ := (D.D i).exists_error (n := n) (b := 0) (E := d * ((F.p i : ℕ) / Q.scale)) (a i) (On.compl (pair i).1 off) (On.compl (pair i).2.1 off)
      hε.le (by positivity) (formula.continuous i) m₁ m₂ (by positivity) le_rfl (by positivity) ((pair i).2.2 Φ q) (by positivity)
    refine ⟨φ, bound, fun l => ?_⟩
    specialize sum l (by
      rw [e.1]; exact good _ Φ q (a i _) ε hε thin (n + m) (by push_cast; linear_combination mass + Q.scale * m₂ + cancel (Θ + 1) + le_abs_self M))
    have sum := mul_le_mul_of_nonneg_left sum q.le
    simp only [mul_sum, ← Weight.const_mul, posPart_def, mul_max_of_nonneg _ _ q.le, mul_zero, mul_sub, ← mul_assoc Q.scale (_ / _), mul_div_cancel₀ _ q.ne',
      cancel, e.2.2] at sum
    simp only [ψ, posPart_def]
    generalize F.p i = p at e big sum; cases e.1
    have few : ((0 + (D.D i).p * m : ℕ) : ℝ) / ((D.D i).p.1 ^ (D.D i).p.1 : ℕ) * ((D.D i).p : ℕ) ≤ m := by
      have := (D.D i).p.2.pos
      grw [← Nat.pow_le_pow_right this (D.D i).p.2.two_le]; push_cast; field_simp; simp
    exact sum.trans (by linear_combination big + Q.scale * (ε + Θ / Q.scale) * few + k / Θ * d * cancel ((D.D i).p : ℕ))
  obtain ⟨φ, main⟩ := main.choice
  have := law.1
  refine le_of_forall_pos_le_add fun η o => ?_
  suffices (w fun b => ((Q.scale * len (Y.pow κ) (Z.pow κ ⊔ collision Φ κ ε (F.valueOf X) Θ b (S b)) - (Θ + 1) * gaussLen (F.valueOf X) Y Z b)⁺ - η) / Θ) ≤
    k / Θ * (d + 1) by simpa [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hΘ] using this
  refine law.le (f := fun i x => slopes (F.p i) (ψ i (φ i) x)) (C := Q.scale * (ε + Θ / Q.scale)) (by positivity) (main.mono fun i h => ?_) (fun b => ?_) ?_
  · obtain ⟨u, v, s⟩ := h.1.error (Θ := Θ + 1) (z := (gaussRoot (F.p i) ^ ·)) (formula.continuous i) (by positivity) h.2
    exact ⟨Weight.IsFinite.measurable _ u, fun x => Weight.mem_Icc _ fun j => ⟨posPart_nonneg _, le_of_abs_le (v x j)⟩, s⟩
  swap
  · have := Bdd.of_mem fun b => len_collision_mem (A := F.valueOf X) (Φ := Φ) (ε := ε) (b := b) (S := S b) (Y := Y.pow κ) (Z := Z.pow κ) (by grw [y, ball_pow]) hΘ.le
    have := Bdd.of_mem (gaussLen_mem (A := F.valueOf X) hk.le kill)
    fun_prop
  let C (j : Int F) (i) := (Φ.jet κ (onRow b j i).2 ε).ker ⊔ (onFar (F.p i) (X i) (b i) (onRow b j i).2).pow κ
  have t₁ := (ty.pow κ).exc ((tz.pow κ).sup (.finsetInf (X := fun i j => (D.D i).red (C j i)) (S b) fun j => D.tends_red _))
  have t₂ := Weight.tendsto_ultralimit₃ (fun i => slopes (F.p i)) (f := fun i j => exc (Y' i) (Z' i ⊔ (D.D i).red (X i (basis (farLine (F.p i) (b i))) (gaussRoot (F.p i) ^ j))))
    fun j => ty.exc (tz.sup (D.tends_red _))
  have l₁ := length_le_excess (Y := Y.pow κ) (Z := Z.pow κ) hΘ (by grw [y, ball_pow]) (S b) (fun j => F.limit.lim (C j)) (condition Φ κ ε (F.valueOf X) b)
  rw [sum_eq_zero fun j _ => excess_eq_zero₂.2 (F.limit.lim_sup_pow disjoint_compl_right (.of_forall fun _ => Φ.on_jet.preimage (Class.bot _))
    (.of_forall fun _ => a ..)).le, add_zero, Lax.map_pow, Lax.map_pow, ← collision] at l₁
  have l₂ : _ ≤ gaussLen (F.valueOf X) Y Z b := F.index.mono (fun j => excess_le_length hΘ y z ⟨k, kill⟩ (F.valueOf X (F.gaussPt b j)) _) (by fun_prop)
    (.of_mem fun _ => len_sup_mem hk.le kill _)
  simp only [excess_self₃, sub_zero, Weight.const_mul, Far.valueOf_gaussPt] at l₂
  filter_upwards [(((t₁.const_mul Q.scale).sub (t₂.const_mul (Θ + 1))).mul_const Θ).eventually_const_le (sub_lt_self _ o), main, D.eq, formula.basis] with i t h e inv
  have row (j : Int F) : OnRow (D.D i).p (onRow b j i).2 := e.1 ▸ onRow_val j i
  have l₃ := h.1.zeros_le (a i) (On.compl (pair i).1 off) (On.compl (pair i).2.1 off) hε.le (by positivity) inv (by rw [cancel, e.2.2]) (b i) κ fits (count b) row
  grw [(D.D i).zeros_le hε.le fits' row fun _ => a ..] at l₃
  simp only [e.1] at l₃
  grw [l₃] at t
  rw [div_le_iff₀ hΘ, sub_le_iff_le_add]
  refine sup_le ?_ (add_nonneg (mul_nonneg (Weight.IsFinite.nonneg _ fun _ => posPart_nonneg _) hΘ.le) o.le)
  have l₄ : slopes (F.p i) (fun j => _ - _) ≤ slopes (F.p i) (ψ i (φ i) (farLine (F.p i) (b i), b i)) := Weight.IsFinite.mono _ fun _ => le_posPart _
  grw [← l₄, l₁, ← l₂]
  simp only [Weight.map_sub, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, Far.index]
  linarith

end RankTwoForms.Integers.Dense.Rows
