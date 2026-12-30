import Gln.Motives.AbelianVarieties.BaseExistence.ZonesOfMatrices
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Maass RankTwoForms.Planes ShtukaTheory.ModelOverPrimes
open ShtukaTheory (AlgebraicPrime)
open GaussianFoundations.Large (Same)
variable {τ : Scale} {L L' : Lin} [World L] [World L'] {W : AllFields τ L}

private theorem simple_map₂ {f g : AlgebraicPrime → ℝ} (h : AlgebraicPrime.Simple f) (k : AlgebraicPrime.Simple g) (φ : ℝ → ℝ → ℝ) (z : φ 0 0 = 0) :
    AlgebraicPrime.Simple fun u => φ (f u) (g u) := by
  obtain ⟨S, hS⟩ := h.supp
  obtain ⟨T, hT⟩ := k.supp
  refine ⟨h.loc.map₂ k.loc φ, S ∪ T, fun v n => ?_⟩
  rw [Finset.notMem_union] at n
  rw [hS v n.1, hT v n.2, z]

theorem Stages.map_abs {Δ} (h : Stages W Δ) (n) {f} (s : AlgebraicPrime.Simple f) : Δ n |f| = |Δ n f| := by
  have neg {g} (k : AlgebraicPrime.Simple g) : Δ n (-g) = -Δ n g := by simpa using h.smul n (-1) k
  have s' : AlgebraicPrime.Simple (-f) := simple_map₂ s s (fun x _ => -x) neg_zero
  have i : AlgebraicPrime.Simple (-f ⊓ f) := simple_map₂ s' s (· ⊓ ·) (inf_idem 0)
  rw [show |f| = -(-f ⊓ f) by rw [neg_inf, neg_neg, abs], neg i, h.inf n s' s, neg s, neg_inf, neg_neg, abs]

section
variable (Λ : Limit (hyperfilter ℕ) (fun _ => L) (fun _ => 1) L')

theorem divisorDegree_eq_of_eventually_eq {D : L'.Div} {c : ℝ} (e : ∀ᶠ n in atTop, ddeg (Λ.term n D) = c) : ddeg D = c :=
  tendsto_nhds_unique (Λ.tendsto_divisorDegree D)
    (tendsto_const_nhds.congr' ((e.filter_mono Nat.hyperfilter_le_atTop).mono fun n e => by simp [e]))

theorem mor_lim (φ : Ext L L') {u : L.Map Unit Unit} {D : L'.Div} (t : Λ.To (fun _ => u.graph) (φ u.graph))
    (m : ∀ᶠ n in atTop, u.Mor 0 fun _ => Λ.term n D) : (φ.onMap u).Mor 0 fun _ => D := by
  have b : Bdl u.graph := m.exists.choose_spec.bundle_graph₃
  have g : (φ.onMap u).graph = φ u.graph := (φ.map_graph ..).symm
  rw [Lin.Map.mor_iff, g]
  refine ⟨φ.bdl_iff.2 b, ?_⟩
  have l : ht u.graph ≤ vol (Sum.elim 0 fun _ => D) (φ u.graph) := by
    refine ge_of_tendsto (t.tendsto_vol _) ((m.filter_mono Nat.hyperfilter_le_atTop).mono fun n m => ?_)
    have e : (fun i : Unit ⊕ Unit => Λ.term n (Sum.elim (0 : Unit → L'.Div) (fun _ => D) i)) =
        Sum.elim (0 : Unit → L.Div) fun _ => Λ.term n D := by
      ext1 (_ | _) <;> simp
    have := (Lin.Map.mor_iff.1 m).2
    rw [deg_zero, deg] at this
    rw [e, div_one]
    simpa using this
  rw [deg_zero, deg, φ.ht_eq b]
  simpa using l

theorem Stages.exists_zones {Δ} (h : Stages W Δ) : ∃ Zn : Zones L', ∀ f, AlgebraicPrime.Simple f → ∀ n, Λ.term n (Zn.div f) = Δ n f := by
  have ex (f) (s : AlgebraicPrime.Simple f) : ∃ D, ∀ n, Λ.term n D = Δ n f := by
    have a : AlgebraicPrime.Simple |f| := simple_map₂ s s (fun x _ => |x|) abs_zero
    exact Λ.exists_div (fun n => Δ n f) (((h.degree_eq₂ a).filter_mono Nat.hyperfilter_le_atTop).mono fun n e => by
      rw [div_one, ← h.map_abs n s, e])
  choose! d e using ex
  refine ⟨⟨d, fun {f g} s k => Λ.div_ext fun n => ?_, fun c f s => Λ.div_ext fun n => ?_, fun {f g} s k => Λ.div_ext fun n => ?_,
    fun {f} s => divisorDegree_eq_of_eventually_eq Λ ?_⟩, e⟩
  · rw [map_add, e _ s, e _ k, e (f + g) (simple_map₂ s k (· + ·) (add_zero 0)), h.add n s k]
  · rw [map_smul, e _ s, e (c • f) (simple_map₂ s s (fun x _ => c * x) (mul_zero c)), h.smul n c s]
  · rw [Λ.term_inf, e _ s, e _ k, e (f ⊓ g) (simple_map₂ s k (· ⊓ ·) (inf_idem 0)), h.inf n s k]
  · simpa only [e _ s] using h.degree_eq₂ s

theorem Stages.fits {Δ} (h : Stages W Δ) {φ : Ext L L'} (c : ∀ n V, Λ.term n (φ.div V) = V) {Zn : Zones L'}
    (e : ∀ f, AlgebraicPrime.Simple f → ∀ n, Λ.term n (Zn.div f) = Δ n f) : Fits (W.map φ) Zn where
  primes p := Λ.div_ext fun n => (e _ (simple_over p) n).trans ((h.primes n p).trans (c n _).symm)
  part m 𝔭 := by
    have k : (W.map φ).splitting.part m 𝔭 = φ.div (W.splitting.part m 𝔭) := by rw [W.splitting_map]; rfl
    refine divisorDegree_eq_of_eventually_eq Λ ((h.part m 𝔭).mono fun n p => ?_)
    rw [Λ.term_abs, map_sub, k, c, e _ (simple_overIdeal 𝔭), p, sub_self, abs_zero, map_zero]

end

variable (τ) in
theorem tendsto_sqrt : Tendsto (fun i => (τ.N i).sqrt) τ.𝒰 atTop :=
  tendsto_atTop.2 fun b => (τ.tendsto_N.eventually_ge_atTop (b ^ 2)).mono fun _ => Nat.le_sqrt'.2

variable (τ) in
def square : Width τ where
  val i := (τ.N i).sqrt ^ 2
  pos i := pow_pos (Nat.sqrt_pos.2 (τ.N_pos i)) 2
  poly := Scale.Poly.N.mono (.of_forall fun _ => Nat.sqrt_le' _)
  tendsto := (tendsto_pow_atTop two_ne_zero).comp (tendsto_sqrt τ)

variable (τ) in
theorem square_mul_le {s t : ℝ} (l : t < s) : ∀ᶠ i in τ.𝒰, ((τ.N i).sqrt : ℝ) ^ 2 * t ≤ s * τ.N i := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (tendsto_sqrt τ)).eventually_ge_atTop (-2 * s / (s - t))] with i k
  have a : ((τ.N i).sqrt : ℝ) ^ 2 ≤ τ.N i := mod_cast Nat.sqrt_le' _
  have b : (τ.N i : ℝ) + 1 ≤ ((τ.N i).sqrt + 1) ^ 2 := mod_cast Nat.lt_succ_sqrt' _
  have c : -2 * s ≤ (τ.N i).sqrt * (s - t) := (div_le_iff₀ (sub_pos.2 l)).1 k
  have d : (0 : ℝ) ≤ (τ.N i).sqrt := Nat.cast_nonneg _
  generalize ((τ.N i).sqrt : ℝ) = D at *
  obtain z | z := le_total 0 s
  · nlinarith [mul_nonneg z (sub_nonneg.2 a), mul_nonneg (sq_nonneg D) (sub_pos.2 l).le]
  · nlinarith [mul_nonneg (neg_nonneg.2 z) (sub_nonneg.2 b), mul_nonneg d (sub_nonneg.2 c)]

variable (τ) in
theorem bounded_square {a : Big} {f} (h : a.SizeLe f) : Bounded (Q := square τ) (fun i => a (τ.N i).sqrt) f where
  simple := h.simple
  field := h.field.imp fun _ k => ⟨k.1, (tendsto_sqrt τ).eventually k.2⟩
  integral := h.integral.imp fun _ k => (tendsto_sqrt τ).eventually k
  le v s l := by
    filter_upwards [(tendsto_sqrt τ).eventually (h.le v _ (half_pos (sub_pos.2 l))),
      square_mul_le τ (show f v + (s - f v) / 2 < s by linarith)] with i p q x y
    exact (p x y).trans (Real.exp_le_exp.2 q)

theorem ratio_act {Q : Width τ} (F : Frame W Q) {a} (h : Entries Adm a) : Q.Ratio (fun i => (a i).rank) (rk (F.act a).range) := by
  rw [← F.op_block]
  exact F.ratio_rank _ _ h

theorem exists_exact_zones_limit (F : Frame W (square τ)) {Zn : Zones L} (adm : ∀ {a f}, Bounded (Q := square τ) a f → Entries Adm a)
    (mor : ∀ {a f}, Bounded a f → (F.act a).Mor 0 fun _ => Zn.div f) : Nonempty (Mx Zn) := by
  have k {a : Big} (h : a.Admissible) := adm (bounded_square τ h.choose_spec)
  refine ⟨⟨τ.𝒰.map fun i => (τ.N i).sqrt, tendsto_sqrt τ, F.sites, F.finite.countable, fun a => F.act fun i => a (τ.N i).sqrt, F.act_one,
    fun p q => F.act_add (k p) (k q), fun p q => F.act_mul (k p) (k q), fun p e => F.act_congr (k p) ((tendsto_sqrt τ).eventually e),
    fun p => F.on_act (k p), fun p => mor (bounded_square τ p), fun s => ?_⟩⟩
  have z (n : ℕ) (t : Finset (Fin n)) (x y) : (Matrix.diagonal fun x => if x ∈ t then (1 : Qbar) else 0) x y = 0 ∨
      (Matrix.diagonal fun x => if x ∈ t then (1 : Qbar) else 0) x y = 1 := by
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp
  have c (n : ℕ) (t : Finset (Fin n)) : (Matrix.diagonal fun x => if x ∈ t then (1 : Qbar) else 0).rank = t.card := by
    classical simp [Matrix.rank_diagonal]
  let a : Big := fun D => .diagonal fun x => if x ∈ s D then 1 else 0
  have r := ratio_act F (a := fun i => a (τ.N i).sqrt) (.of_zero_one fun i => z _ (s (τ.N i).sqrt))
  rw [Ultrafilter.coe_map, tendsto_map'_iff]
  exact r.congr fun i => congrArg₂ (· / ·) (congrArg Nat.cast (c _ (s (τ.N i).sqrt))) (Nat.cast_pow ..)

theorem Stages.exists_zoned {Δ} (h : Stages W Δ) (s : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), (Neutral : Class L').HasSwaps ∧ Zoned (W.map φ) := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  obtain ⟨φ, -, c, t⟩ := Λ.toEquivariantLimit.exists_ext
  obtain ⟨Zn, e⟩ := h.exists_zones Λ.toLimit
  obtain ⟨F, -⟩ := Frame.exists_fresh (square τ) W Set.countable_empty
  refine ⟨L', _, φ, Λ.hasSwaps_neutral fun _ => s, Zn, exists_exact_zones_limit (F.map φ) h.adm fun b => ?_, h.fits Λ.toLimit c e⟩
  exact mor_lim Λ.toLimit φ (t _) (by simpa only [e _ b.simple] using h.mor F b)

end AbelianMotives.BaseExistence₄
