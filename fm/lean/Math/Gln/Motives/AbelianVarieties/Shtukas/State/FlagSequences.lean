import Gln.Motives.AbelianVarieties.Shtukas.State.Rank
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ShtukaTheory.State
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology
open AbelianMotives.Flags.U (cadd dil size pair len)

section
variable {I : Index} {S : I → System} {φ : Fibre I S} {X X' X₁ X₁' : I → Type} [∀ i, AddCommGroup (X i)]
  [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X₁ i)] [∀ i, AddCommGroup (X₁' i)] [∀ i, Finite (X i)]
  {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {Y₁ : ∀ i, (S i).Flag (X₁ i)} {Y₁' : ∀ i, (S i).Flag (X₁' i)}
  {f : ∀ i, X i →+ X' i} {D : ∀ i, AddSubgroup (X i)}

theorem rk_eq (s : I.Sample X) (h : I.Normed Y) (f : ∀ i, X i →+ X' i) : φ.rk Y f = rank (pt φ Y) fun i => (f i).ker := by
  rw [rank, qt, pair_pt h (tame_quot s _).normed, Fibre.rk]

theorem mor_iff [∀ i, Finite (X' i)] (h : I.Normed Y) (h' : I.Normed Y') : φ.Mor Y Y' f ↔ IsShearInvariantPair (pt φ Y) (pt φ Y') f := by
  rw [Fibre.Mor, same_iff ((h.oplus h').move _) (h.oplus h'), pt_move _ (h.oplus h'), pt_oplus h h', IsShearInvariantPair]

theorem st (h : φ.State Y) : IsStateFlag (pt φ Y) := by
  have n := h.normed
  have w (t) := (tame_whole (S := S) h.sample t).normed
  exact ⟨⟨approximable_pt_of_tame h.tame, (centred_iff n).1 h.mean⟩, h.sample, (mor_iff n n).1 h.self,
    by simpa only [pt_zero] using (mor_iff .zero n).1 h.zero,
    h.whole.imp fun t p => ⟨p.1, (mor_iff n (w _)).1 p.2⟩, by simpa only [wh, pair_pt n (w _)] using h.cancel⟩

theorem IsStateFlag.state {a} (h : IsStateFlag a) (n : I.Normed Y) (e : pt φ Y = a) : φ.State Y := by
  subst e
  have w (t) := (tame_whole (S := S) h.sample t).normed
  exact ⟨‹_›, h.sample, tame_of_normed_of_approximable n h.fl.ok, (centred_iff n).2 h.fl.mean, (mor_iff n n).2 h.self,
    (mor_iff .zero n).2 (by simpa only [pt_zero] using h.zero),
    h.whole.imp fun t p => ⟨p.1, (mor_iff n (w _)).2 p.2⟩, by simpa only [wh, pair_pt n (w _)] using h.cancel⟩

theorem opp_iff (s : I.Sample X) (n : I.Normed Y) : cadd (pt φ Y) (qt φ D) = 0 ↔
    let Λ i := (S i).quot (D i); φ.pairing Y Y + 2 * φ.pairing Y Λ + φ.pairing Λ Λ = 0 := by
  have q := (tame_quot (S := S) s D).normed
  rw [← U.size_eq_zero, ← sq_eq_zero_iff, U.size_sq_coneAdd, ← U.pair_self, ← U.pair_self, qt, pair_pt n n, pair_pt n q, pair_pt q q,
    add_right_comm]

theorem bx (h : φ.Box Y D) : IsFibreBox (pt φ Y) D := ⟨st h.toState, (opp_iff h.sample h.normed).2 h.opp⟩

theorem IsFibreBox.box {a} (h : IsFibreBox a D) (n : I.Normed Y) (e : pt φ Y = a) : φ.Box Y D :=
  ⟨h.st.state n e, (opp_iff h.st.sample n).1 (e ▸ h.opp)⟩

variable [∀ i, Finite (X' i)] [∀ i, Finite (X₁ i)] [∀ i, Finite (X₁' i)]

theorem mor_transport {g : ∀ i, X₁ i →+ X₁' i} (m : φ.Mor Y Y' f)
    (h : ∀ᶠ i in I.𝒰, ∃ (e : X i ≃+ X₁ i) (e' : X' i ≃+ X₁' i), Y₁ i = (S i).move e.toEquiv (Y i) ∧
      Y₁' i = (S i).move e'.toEquiv (Y' i) ∧ ∀ x, g i (e x) = e' (f i x)) : φ.Mor Y₁ Y₁' g := fun ε hε =>
  (m ε hε).mono fun c m => by
    filter_upwards [m, h] with i m ⟨e, e', a, b, k⟩
    rw [a, b, ← System.move_oplus, System.move_move,
      show (e.toEquiv.prodCongr e'.toEquiv).trans (shear (g i)) = (shear (f i)).trans (e.toEquiv.prodCongr e'.toEquiv) by
        ext <;> simp [k], ← System.move_move, System.Hom.flag_move, System.Hom.flag_move _ _ (Equiv.prodCongr ..), System.dist_move]
    exact m

theorem state_transport (h : φ.State Y) (s : I.Sample X₁)
    (e : ∀ᶠ i in I.𝒰, ∃ e : X i ≃+ X₁ i, Y₁ i = (S i).move e.toEquiv (Y i)) : φ.State Y₁ := by
  have p (t) : φ.pairing Y₁ (fun i => (S i).whole _ t) = φ.pairing Y fun i => (S i).whole _ t := by
    unfold Fibre.pairing
    refine congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun c => Index.lim_congr (e.mono fun i ⟨e, a⟩ => ?_))
    beta_reduce
    rw [a, ← (S i).move_whole t e.toEquiv, System.Hom.flag_move, System.Hom.flag_move, System.pair_move]
  refine ⟨‹_›, s, fun ε hε => (h.tame ε hε).imp fun b k => ⟨k.1, ?_⟩,
    h.mean.congr' (e.mono fun i ⟨e, a⟩ => by simp only [a, System.len_move]),
    mor_transport h.self (e.mono fun i ⟨e, a⟩ => ⟨e, e, a, a, fun _ => rfl⟩),
    mor_transport h.zero (e.mono fun i ⟨e, a⟩ => ⟨e, e, by simp, a, fun _ => rfl⟩),
    h.whole.imp fun t k => ⟨k.1, mor_transport k.2 (e.mono fun i ⟨e, a⟩ => ⟨e, e, a, by simp, fun _ => rfl⟩)⟩,
    by rw [p, p, h.cancel]⟩
  filter_upwards [k.2, e] with i k ⟨e, a⟩
  rwa [a, ← System.move_truncate, System.dist_move]

end

theorem pairing_oplus {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z : ∀ i, (S i).Flag (Ω i)} {y' z' : ∀ i, (S i).Flag (Ω' i)}
    (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') (my : I.Centred y) (mz : I.Centred z) :
    φ.pairing (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i)) = φ.pairing y z + φ.pairing y' z' := by
  rw [← pair_pt (hy.normed.oplus hy'.normed) (hz.normed.oplus hz'.normed), pt_oplus hy.normed hy'.normed,
    pt_oplus hz.normed hz'.normed, ← pair_pt hy.normed hz.normed, ← pair_pt hy'.normed hz'.normed]
  exact IsApproximableOfLengthZero.pair_op ⟨approximable_pt_of_tame hy, (centred_iff hy.normed).1 my⟩ (approximable_pt_of_tame hy') ⟨approximable_pt_of_tame hz, (centred_iff hz.normed).1 mz⟩ (approximable_pt_of_tame hz')

theorem same_of_oplus {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z : ∀ i, (S i).Flag (Ω i)} {y' z' : ∀ i, (S i).Flag (Ω' i)}
    (e : φ.Same (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i))) (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') (my : I.Centred y) (mz : I.Centred z) :
    φ.Same y z ∧ φ.Same y' z' := by
  rw [same_iff (hy.normed.oplus hy'.normed) (hz.normed.oplus hz'.normed), pt_oplus hy.normed hy'.normed,
    pt_oplus hz.normed hz'.normed] at e
  rw [same_iff hy.normed hz.normed, same_iff hy'.normed hz'.normed]
  exact (op_inj ⟨approximable_pt_of_tame hy, (centred_iff hy.normed).1 my⟩ (approximable_pt_of_tame hy') ⟨approximable_pt_of_tame hz, (centred_iff hz.normed).1 mz⟩ (approximable_pt_of_tame hz')).1 e

theorem isSum_of_pt {I : Index} {S : I → System} {φ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z w : ∀ i, (S i).Flag (Ω i)} (hy : I.Normed y) (hz : I.Normed z) (hw : I.Normed w)
    (e : cadd (pt φ y) (pt φ z) = pt φ w) : φ.IsSum y z w := fun ε hε => by
  have T := ((((φ.tendsto_curry hy hy).add (φ.tendsto_curry hz hz)).add (φ.tendsto_curry hw hw)).add
    ((((φ.tendsto_curry hy hz).sub (φ.tendsto_curry hw hy)).sub (φ.tendsto_curry hw hz)).const_mul 2))
  replace T := (tendsto_order.1 T).2 (ε ^ 2) ((by
      simp only [← pair_pt, hy, hz, hw, ← e, U.pair_self, U.size_sq_coneAdd, U.pair_coneAdd_left, U.pair_coneAdd_right]
      linarith [pow_pos hε 2]))
  refine (eventually_curry_iff.1 T).mono fun c T => T.mono fun i T => ?_
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, I.sq_sqrt, dist_sq_eq, size_sq_coneAdd]
  simp only [GaussianFoundations.Flag.pair_self, ← add_div, ← sub_div, ← mul_div_assoc, div_lt_iff₀ (I.U_pos i), GaussianFoundations.Flag.pair_comm ((φ.red c i).flag (w i))] at T
  linarith [GaussianFoundations.Flag.le_pair_add_left ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) ((φ.red c i).flag (w i))]

theorem isSum_oplus {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z w : ∀ i, (S i).Flag (Ω i)} {y' z' w' : ∀ i, (S i).Flag (Ω' i)}
    (e : φ.IsSum y z w) (e' : φ.IsSum y' z' w') (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') :
    φ.IsSum (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i)) (fun i => (S i).oplus (w i) (w' i)) := by
  have n := e.normed hy.normed hz.normed
  have n' := e'.normed hy'.normed hz'.normed
  refine isSum_of_pt (hy.normed.oplus hy'.normed) (hz.normed.oplus hz'.normed) (n.oplus n') ?_
  rw [pt_oplus hy.normed hy'.normed, pt_oplus hz.normed hz'.normed, pt_oplus n n', pt_sum e hy.normed hz.normed,
    pt_sum e' hy'.normed hz'.normed, cadd_op_op_comm (approximable_pt_of_tame hy) (approximable_pt_of_tame hy') (approximable_pt_of_tame hz) (approximable_pt_of_tame hz')]

theorem state_zero {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (hX : I.Sample X) :
    φ.State (X := X) fun _ => 0 := by
  exact (st_zero hX).state .zero pt_zero

theorem state_whole {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {b : ℝ}
    (hX : I.Sample X) (hb : 0 ≤ b) :
    φ.State (fun i => (S i).whole (X i) (-b)) := by
  exact (isStateFlag_parameterFlag hX hb).state (tame_whole hX _).normed rfl

theorem state_congr {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : φ.Same Y Z) :
    φ.State Z := by
  have := h.finite
  exact (st h).state (e.normed h.normed) ((same_iff h.normed (e.normed h.normed)).1 e).symm

theorem state_oplus {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.State (fun i => (S i).oplus (Y i) (Y' i)) := by
  have := h.finite; have := h'.finite
  exact ((st h).oplus (st h')).state (h.normed.oplus h'.normed) (pt_oplus h.normed h'.normed)

theorem state_smul {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {c : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) :
    φ.State (fun i => ((c : ℝ) • Y i)) := by
  have := h.finite
  exact ((st h).smul hc).state (h.normed.smul hc) (pt_dil h.normed hc)

theorem state_move {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i) :
    φ.State (fun i => (S i).move (e i).toEquiv (Y i)) := by
  have := h.finite
  have := fun i => Finite.of_equiv _ (e i).toEquiv
  exact ((st h).move e).state (h.normed.move _) (pt_move _ h.normed)

theorem state_sum {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) (hZ : I.Tame Z) :
    φ.State Z := by
  have := h.finite; have := h'.finite
  exact ((st h).add (st h')).state hZ.normed (pt_sum e h.normed h'.normed)

theorem mor_comp {I : Index} {S : I → System} {φ : Fibre I S} {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {Y'' : ∀ i, (S i).Flag (X'' i)} {f : ∀ i, X i →+ X' i} {g : ∀ i, X' i →+ X'' i}
    (mg : φ.Mor Y' Y'' g) (mf : φ.Mor Y Y' f) (h : φ.State Y) (h' : φ.State Y') (h'' : φ.State Y'') :
    φ.Mor Y Y'' fun i => (g i).comp (f i) := by
  have := h.finite; have := h'.finite; have := h''.finite
  exact (mor_iff h.normed h''.normed).2 (((mor_iff h'.normed h''.normed).1 mg).comp ((mor_iff h.normed h'.normed).1 mf)
    (st h).fl (st h').fl (st h'').fl)

theorem mor_sum {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y₁ Y₂ Z : ∀ i, (S i).Flag (X i)} {Y₁' Y₂' Z' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}
    (m₁ : φ.Mor Y₁ Y₁' f) (m₂ : φ.Mor Y₂ Y₂' f) (h₁ : φ.State Y₁) (h₁' : φ.State Y₁') (h₂ : φ.State Y₂) (h₂' : φ.State Y₂') (e : φ.IsSum Y₁ Y₂ Z) (e' : φ.IsSum Y₁' Y₂' Z') :
    φ.Mor Z Z' f := by
  have := h₁.finite; have := h₁'.finite; have := h₂.finite; have := h₂'.finite
  rw [mor_iff (e.normed h₁.normed h₂.normed) (e'.normed h₁'.normed h₂'.normed), pt_sum e h₁.normed h₂.normed,
    pt_sum e' h₁'.normed h₂'.normed]
  exact ((mor_iff h₁.normed h₁'.normed).1 m₁).sum ((mor_iff h₂.normed h₂'.normed).1 m₂) (st h₁).fl (st h₁').fl (st h₂).fl (st h₂').fl

theorem state_mor_inl {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor Y (fun i => (S i).oplus (Y i) (Y' i)) fun _ => .inl _ _ := by
  have := h.finite; have := h'.finite
  rw [mor_iff h.normed (h.normed.oplus h'.normed), pt_oplus h.normed h'.normed]
  exact (st h).self.inl (st h).fl (st h).fl (st h').fl

theorem state_mor_inr {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor Y' (fun i => (S i).oplus (Y i) (Y' i)) fun _ => .inr _ _ := by
  have := h.finite; have := h'.finite
  rw [mor_iff h'.normed (h.normed.oplus h'.normed), pt_oplus h.normed h'.normed]
  exact (st h').self.inr (st h').fl (st h').fl (st h).fl

theorem state_mor_fst {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor (fun i => (S i).oplus (Y i) (Y' i)) Y fun _ => .fst _ _ := by
  have := h.finite; have := h'.finite
  rw [mor_iff (h.normed.oplus h'.normed) h.normed, pt_oplus h.normed h'.normed]
  exact (fst_iff (st h').fl (st h).fl (st h).fl).2 (st h).self

theorem state_mor_snd {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor (fun i => (S i).oplus (Y i) (Y' i)) Y' fun _ => .snd _ _ := by
  have := h.finite; have := h'.finite
  rw [mor_iff (h.normed.oplus h'.normed) h'.normed, pt_oplus h.normed h'.normed]
  exact (snd_iff (st h).fl (st h').fl (st h').fl).2 (st h').self

theorem state_mor_move {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i) :
    φ.Mor Y (fun i => (S i).move (e i).toEquiv (Y i)) fun i => (e i).toAddMonoidHom := by
  have := h.finite
  have := fun i => Finite.of_equiv _ (e i).toEquiv
  exact mor_transport h.self (.of_forall fun i => ⟨.refl _, e i, ((S i).move_refl _).symm, rfl, fun _ => rfl⟩)

theorem state_move_mor {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i) :
    φ.Mor (fun i => (S i).move (e i).toEquiv (Y i)) Y fun i => (e i).symm.toAddMonoidHom := by
  have := h.finite
  have := fun i => Finite.of_equiv _ (e i).toEquiv
  exact mor_transport h.self (.of_forall fun i => ⟨e i, .refl _, rfl, ((S i).move_refl _).symm, (e i).symm_apply_apply⟩)

theorem state_zero_mor {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (f : ∀ i, X' i →+ X i) :
    φ.Mor (fun _ => 0) Y f := by
  have := h.finite
  rw [mor_iff .zero h.normed, pt_zero]; exact (st h).isShearInvariantPair_zero_left f

theorem state_along {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {j : ∀ i, X i →+ X' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) :
    φ.State (fun i => (S i).along (j i) (Y i)) := by
  have := h.finite
  have z := state_zero (φ := φ) (X := fun i => X' i ⧸ (j i).range) (hX.of_surjective _ fun _ => QuotientAddGroup.mk_surjective)
  refine state_transport (state_oplus h z) hX (hj.mono fun i ⟨r, p⟩ => ?_)
  exact (exists_along (j i) r p).imp fun e k => k.2 _ _

theorem state_mor_along {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {j : ∀ i, X i →+ X' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) :
    φ.Mor Y (fun i => (S i).along (j i) (Y i)) j := by
  have := h.finite
  have z := state_zero (φ := φ) (X := fun i => X' i ⧸ (j i).range) (hX.of_surjective _ fun _ => QuotientAddGroup.mk_surjective)
  refine mor_transport (state_mor_inl h z) (hj.mono fun i ⟨r, p⟩ => ?_)
  obtain ⟨e, a, b⟩ := exists_along (j i) r p
  exact ⟨.refl _, e, ((S i).move_refl _).symm, b _ _, fun x => (a x).symm⟩

theorem state_along_mor {I : Index} {S : I → System} {φ : Fibre I S} {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y'' : ∀ i, (S i).Flag (X'' i)} {j : ∀ i, X i →+ X' i} {f : ∀ i, X' i →+ X'' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) (h'' : φ.State Y'') (m : φ.Mor Y Y'' fun i => (f i).comp (j i)) :
    φ.Mor (fun i => (S i).along (j i) (Y i)) Y'' f := by
  have := h.finite; have := h''.finite
  classical
  have z := state_zero (φ := φ) (X := fun i => X' i ⧸ (j i).range) (hX.of_surjective _ fun _ => QuotientAddGroup.mk_surjective)
  have o := state_oplus h z
  obtain ⟨g, hg⟩ : ∃ g : ∀ i, X' i ⧸ (j i).range →+ X'' i, ∀ᶠ i in I.𝒰, ∃ e : X i × (X' i ⧸ (j i).range) ≃+ X' i,
      (S i).along (j i) (Y i) = (S i).move e.toEquiv ((S i).oplus (Y i) 0) ∧ ∀ x, f i (e x) = f i (j i x.1) + g i x.2 := by
    refine (Filter.skolem (P := fun i (g : X' i ⧸ (j i).range →+ X'' i) => ∃ e : X i × (X' i ⧸ (j i).range) ≃+ X' i,
      (S i).along (j i) (Y i) = (S i).move e.toEquiv ((S i).oplus (Y i) 0) ∧ ∀ x, f i (e x) = f i (j i x.1) + g x.2)).1
      (hj.mono fun i ⟨r, p⟩ => ?_)
    obtain ⟨e, a, b⟩ := exists_along (j i) r p
    exact ⟨(f i).comp (e.toAddMonoidHom.comp (.inr _ _)), e, b _ _, fun x => by simp [← a, ← map_add]⟩
  exact mor_transport ((mor_comp m (state_mor_fst h z) o h h'').add (mor_comp (state_zero_mor h'' g) (state_mor_snd h z) o z h''))
    (hg.mono fun i ⟨e, a, b⟩ => ⟨e, .refl _, a, ((S i).move_refl _).symm, b⟩)

theorem exists_pi {I : Index} {S : I → System} {φ : Fibre I S} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → I → Type} [∀ k i, AddCommGroup (X k i)] {Y : ∀ k i, (S i).Flag (X k i)}
    (h : ∀ k, φ.State (Y k)) :
    ∃ Z : ∀ i, (S i).Flag (∀ k, X k i), φ.State Z ∧ (∀ k, φ.Mor Z (Y k) fun i => Pi.evalAddMonoidHom (X · i) k) ∧ ∀ k, φ.Mor (Y k) Z fun i => AddMonoidHom.single (X · i) k := by
  have := fun k => (h k).finite
  have key (s : Finset ι) : ∃ (W : I → Type) (_ : ∀ i, AddCommGroup (W i)) (Z : ∀ i, (S i).Flag (W i))
      (p : ∀ k i, W i →+ X k i) (q : ∀ k i, X k i →+ W i), φ.State Z ∧ (∀ k, φ.Mor Z (Y k) (p k)) ∧ (∀ k, φ.Mor (Y k) Z (q k)) ∧
      (∀ i w, (∀ k ∈ s, p k i w = 0) → w = 0) ∧ ∀ i, ∀ k ∈ s, ∀ l ∈ s, ∀ x, p l i (q k i x) = Pi.single (M := (X · i)) k x l := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => Unit, fun _ => inferInstance, _, fun _ _ => 0, fun _ _ => 0, state_zero (.const _), fun _ => .zero, fun _ => .zero, fun _ _ _ => rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨W, _, Z, p, q, z, mp, mq, inj, pq⟩ := ih
      have o := state_oplus (h a) z
      have ne {k} (hk : k ∈ s) : k ≠ a := ne_of_mem_of_not_mem hk ha
      refine ⟨_, _, _, Function.update (β := fun k => ∀ i, X a i × W i →+ X k i) (fun k i => (p k i).comp (.snd _ _)) a fun _ => .fst _ _,
        Function.update (β := fun k => ∀ i, X k i →+ X a i × W i) (fun k i => (AddMonoidHom.inr _ _).comp (q k i)) a fun _ => .inl _ _, o,
        fun k => ?_, fun k => ?_, fun i w e => Prod.ext (by simpa using e a)
          (inj i _ fun k hk => by simpa [hk, ne hk] using e k), fun i k hk l hl x => ?_⟩
      · rcases eq_or_ne k a with rfl | n
        · simpa using state_mor_fst (h k) z
        · simpa [n] using mor_comp (mp k) (state_mor_snd (h a) z) o z (h k)
      · rcases eq_or_ne k a with rfl | n
        · simpa using state_mor_inl (h k) z
        · simpa [n] using mor_comp (state_mor_inr (h a) z) (mq k) (h k) z o
      · rw [Finset.mem_insert] at hk hl
        rcases hk with rfl | hk <;> rcases hl with rfl | hl
        exacts [by simp, by simp [ne hl], by simp [ne hk, (ne hk).symm], by simp [ne hk, ne hl, pq i k hk l hl]]
  obtain ⟨W, _, Z, p, q, z, mp, mq, inj, pq⟩ := key .univ
  let e i : W i ≃+ ∀ k, X k i := .ofBijective (AddMonoidHom.pi fun k => p k i)
    ⟨(injective_iff_map_eq_zero _).2 fun w e => inj i w fun k _ => congrFun e k, fun x => ⟨∑ k, q k i (x k), by ext; simp [pq]⟩⟩
  have o := state_move z e
  exact ⟨_, o, fun k => (mor_comp (mp k) (state_move_mor z e) o z (h k)).ext fun i x => congrFun ((e i).apply_symm_apply x) k,
    fun k => (mor_comp (state_mor_move z e) (mq k) (h k) z o).ext fun i x => funext fun l => pq i k (by simp) l (by simp) x⟩

theorem state_mor_smul {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {c c' : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) (le : c ≤ c') :
    φ.Mor (fun i => ((c : ℝ) • Y i)) (fun i => ((c' : ℝ) • Y i)) fun _ => .id _ := by
  have := h.finite
  rw [mor_iff (h.normed.smul hc) (h.normed.smul (hc.trans le)), pt_dil h.normed hc, pt_dil h.normed (hc.trans le)]
  exact (st h).isShearInvariantPair_dilate_id_of_le hc le

theorem whole_mor {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X i)] [∀ i, Finite (X' i)] {b b' : ℝ}
    (le : b ≤ b') (f : ∀ i, X i →+ X' i) :
    φ.Mor (fun i => (S i).whole (X i) (-b)) (fun i => (S i).whole (X' i) (-b')) f := by
  refine Fibre.Same.of_eq (.of_forall fun i => ?_)
  have p := sub_nonneg.2 le
  have e : (S i).oplus ((S i).whole (X i) (-b)) ((S i).whole (X' i) (-b')) =
      (((S i).whole _ (-b')) + ((b' - b : ℝ) • ((S i).quot (.prod ⊥ ⊤)))) := by
    rw [← System.oplus_quot, ← System.oplus_whole, System.dil_oplus, System.oplus_add_oplus₃ _ _ _ _ _ (φ.base i), System.quot_bot,
      System.quot_top, GaussianFoundations.Flag.smul_zero, FiniteCoverTheory.Flags.coneAdd_zero₂, System.dil_whole _ _ p, System.whole_add_whole₂]
    congr 2; ring
  beta_reduce
  rw [e, System.move_add₃, System.move_dil, System.move_whole]
  refine congrArg _ (congrArg _ (((S i).move_quot _ (shearAdd (f i))).trans (congrArg _ ?_)))
  exact (AddSubgroup.prod ⊥ ⊤).map_comap_eq_self_of_surjective (f := (shearAdd (f i)).toAddMonoidHom) (shearAdd _).surjective

theorem state_rk_nonneg {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (f : ∀ i, X i →+ Z i) :
    0 ≤ φ.rk Y f := by
  have := h.finite
  rw [rk_eq h.sample h.normed]; exact (st h).rank_nonneg _

theorem state_rk_mono {I : Index} {S : I → System} {φ : Fibre I S} {X Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {f : ∀ i, X i →+ Z i} {g : ∀ i, X i →+ Z' i}
    (h : φ.State Y) (le : ∀ᶠ i in I.𝒰, (f i).ker ≤ (g i).ker) :
    φ.rk Y g ≤ φ.rk Y f := by
  have := h.finite
  rw [rk_eq h.sample h.normed, rk_eq h.sample h.normed]
  refine le_of_eq_of_le ?_ ((st h).rank_anti (D := fun i => (f i).ker ⊔ (g i).ker) fun _ => le_sup_left)
  exact congrArg (-U.pair _ ·) ((same_iff (tame_quot h.sample _).normed (tame_quot h.sample _).normed).1
    (.of_eq (le.mono fun i le => by simp only [sup_of_le_right le])))

theorem state_rk_prodMap {I : Index} {S : I → System} {φ : Fibre I S} {X X' Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ Z i) (g : ∀ i, X' i →+ Z' i) :
    φ.rk (fun i => (S i).oplus (Y i) (Y' i)) (fun i => (f i).prodMap (g i)) = φ.rk Y f + φ.rk Y' g := by
  have := h.finite; have := h'.finite
  rw [rk_eq h.sample h.normed, rk_eq h'.sample h'.normed, rk_eq (h.sample.prod h'.sample) (h.normed.oplus h'.normed),
    pt_oplus h.normed h'.normed, (st h).rank_op (st h')]
  exact rank_ext (by simp [AddSubgroup.mem_prod])

theorem state_rk_triangle {I : Index} {S : I → System} {φ : Fibre I S} {X X' Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ Z i) (k : ∀ i, X' i →+ Z i) (g : ∀ i, X' i →+ Z' i) :
    φ.rk Y f + φ.rk Y' g ≤ φ.rk (fun i => (S i).oplus (Y i) (Y' i)) fun i => ((f i).coprod (k i)).prod ((g i).comp (.snd _ _)) := by
  have := h.finite; have := h'.finite
  rw [rk_eq h.sample h.normed, rk_eq h'.sample h'.normed, rk_eq (h.sample.prod h'.sample) (h.normed.oplus h'.normed),
    pt_oplus h.normed h'.normed]
  exact le_trans (add_le_add (rank_ext (by simp)).le ((st h').rank_anti fun i x => by simp)) ((st h).triangle (st h') _)

theorem mor_rk_le {I : Index} {S : I → System} {φ : Fibre I S} {X X' Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}
    (m : φ.Mor Y Y' f) (h : φ.State Y) (h' : φ.State Y') (g : ∀ i, X' i →+ Z i) :
    φ.rk Y (fun i => (g i).comp (f i)) ≤ φ.rk Y' g := by
  have := h.finite; have := h'.finite
  rw [rk_eq h.sample h.normed, rk_eq h'.sample h'.normed]
  exact ((mor_iff h.normed h'.normed).1 m).rank_le (st h) (st h') fun i => (g i).ker

theorem state_mor_iff_rk {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ X' i) :
    φ.Mor Y Y' f ↔ φ.rk (fun i => (S i).oplus (Y i) (Y' i)) (fun i => (f i).coprod (.id _)) ≤ φ.rk Y' fun i => .id (X' i) := by
  have := h.finite; have := h'.finite
  rw [rk_eq h'.sample h'.normed, rk_eq (h.sample.prod h'.sample) (h.normed.oplus h'.normed),
    pt_oplus h.normed h'.normed, mor_iff h.normed h'.normed]
  exact (st h).isShearInvariantPair_iff_rank_le (st h') f

theorem mor_same {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' : ∀ i, (S i).Flag (X i)}
    (m : φ.Mor Y Y' fun _ => .id _) (m' : φ.Mor Y' Y fun _ => .id _) (h : φ.State Y) (h' : φ.State Y') :
    φ.Same Y Y' := by
  have := h.finite; have := h'.finite
  exact (same_iff h.normed h'.normed).2 (((mor_iff h.normed h'.normed).1 m).eq ((mor_iff h'.normed h.normed).1 m') (st h).fl (st h').fl)

theorem state_rk_smul {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {c : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) (f : ∀ i, X i →+ Z i) :
    φ.rk (fun i => ((c : ℝ) • Y i)) f = c * φ.rk Y f := by
  have := h.finite
  rw [rk_eq h.sample h.normed, rk_eq h.sample (h.normed.smul hc), pt_dil h.normed hc, rank_dil hc]

theorem state_rk_congr {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y Y' : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : φ.Same Y Y') (f : ∀ i, X i →+ Z i) :
    φ.rk Y f = φ.rk Y' f := by
  have := h.finite
  rw [Fibre.rk, Fibre.rk, e.pairing_left h.normed (tame_quot h.sample _).normed]

theorem rk_whole {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] [∀ i, Finite (X i)]
    (hX : I.Sample X) (b : ℝ) (f : ∀ i, X i →+ Z i) :
    φ.rk (fun i => (S i).whole (X i) (-b)) f = b * I.lim fun i => Real.log (f i).ker.index / I.U i := by
  rw [rk_eq hX (tame_whole hX _).normed, rank, U.pair_comm, ← wh, pair_quotientFlag_parameterFlag hX, neg_mul, neg_neg, idx]

theorem state_rk_id {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) :
    φ.rk Y (fun i => .id (X i)) = φ.pairing Y (fun i => (S i).whole (X i) (-1)) := by
  have := h.finite
  rw [rk_eq h.sample h.normed, ← pair_pt h.normed (tame_whole h.sample _).normed]; exact (st h).rank_bot

theorem state_rk_sum_le {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) (f : ∀ i, X i →+ X' i) :
    φ.rk Z f ≤ φ.rk Y f + φ.rk Y' f := by
  have := h.finite; have := h'.finite
  rw [rk_eq h.sample h.normed, rk_eq h.sample h'.normed, rk_eq h.sample (e.normed h.normed h'.normed), pt_sum e h.normed h'.normed]
  simp only [rank, ← neg_add, neg_le_neg_iff, U.pair_coneAdd₂]

theorem state_rk_sum_id {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) :
    φ.rk Z (fun i => .id (X i)) = φ.rk Y (fun i => .id (X i)) + φ.rk Y' fun i => .id (X i) := by
  have := h.finite; have := h'.finite
  rw [rk_eq h.sample h.normed, rk_eq h.sample h'.normed, rk_eq h.sample (e.normed h.normed h'.normed), pt_sum e h.normed h'.normed]
  exact (st h).rank_add_bot (st h')

theorem state_sum_whole_cancel {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)} {b : ℝ}
    (h : φ.State Y) (e : φ.IsSum Y (fun i => (S i).whole (X i) (-b)) Z) :
    φ.IsSum Z (fun i => (S i).whole (X i) b) Y := by
  have := h.finite
  have w (t) := (tame_whole (S := S) h.sample t).normed
  refine isSum_of_pt (e.normed h.normed (w _)) (w _) h.normed ?_
  rw [pt_sum e h.normed (w _)]; exact (st h).add_parameterFlag_cancel b

theorem state_rk_sum_whole {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Z : ∀ i, (S i).Flag (X i)} {b : ℝ}
    (h : φ.State Y) (e : φ.IsSum Y (fun i => (S i).whole (X i) (-b)) Z) (f : ∀ i, X i →+ X' i) :
    φ.rk Z f = φ.rk Y f + b * I.lim fun i => Real.log (f i).ker.index / I.U i := by
  have := h.finite
  have w (t) := (tame_whole (S := S) h.sample t).normed
  rw [rk_eq h.sample h.normed, rk_eq h.sample (e.normed h.normed (w _)), pt_sum e h.normed (w _)]
  exact (st h).rank_add_parameterFlag b _

theorem box_rk_id {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.rk Y (fun i => .id (X i)) = I.lim fun i => Real.log (D i).index / I.U i := by
  have := h.finite
  rw [rk_eq h.sample h.normed]; exact (bx h).rank_bot

theorem box_rk_quot {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.rk Y (fun i => QuotientAddGroup.mk' (D i)) = I.lim fun i => Real.log (D i).index / I.U i := by
  have := h.finite
  simp only [rk_eq h.sample h.normed, QuotientAddGroup.ker_mk']; exact (bx h).rank_eq

theorem box_pairing_self {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.pairing Y Y = I.lim fun i => Real.log (D i).index / I.U i := by
  have := h.finite
  rw [← pair_pt h.normed h.normed, U.pair_self]; exact (bx h).size_eq

theorem box_isSum {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.IsSum Y (fun i => (S i).quot (D i)) fun _ => 0 := by
  have := h.finite
  exact isSum_of_pt h.normed (tame_quot h.sample D).normed .zero ((bx h).opp.trans pt_zero.symm)

theorem state_box {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.State Y) (r : (I.lim fun i => Real.log (D i).index / I.U i) ≤ φ.rk Y (fun i => QuotientAddGroup.mk' (D i))) (short : φ.pairing Y Y ≤ I.lim fun i => Real.log (D i).index / I.U i) :
    φ.Box Y D := by
  have := h.finite
  refine IsFibreBox.box ⟨st h, ?_⟩ h.normed rfl
  simp only [rk_eq h.sample h.normed, QuotientAddGroup.ker_mk', rank] at r
  rw [← pair_pt h.normed h.normed, U.pair_self] at short
  rw [← U.size_eq_zero, ← sq_nonpos_iff, U.size_sq_coneAdd, size_quotientFlag h.sample, idx]
  linarith

theorem box_congr {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (e : φ.Same Y Z) :
    φ.Box Z D := by
  have := h.finite
  exact (bx h).box (e.normed h.normed) ((same_iff h.normed (e.normed h.normed)).1 e).symm

theorem box_oplus {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {D : ∀ i, AddSubgroup (X i)} {D' : ∀ i, AddSubgroup (X' i)}
    (h : φ.Box Y D) (h' : φ.Box Y' D') :
    φ.Box (fun i => (S i).oplus (Y i) (Y' i)) fun i => (D i).prod (D' i) := by
  have := h.finite; have := h'.finite
  exact ((bx h).oplus (bx h')).box (h.normed.oplus h'.normed) (pt_oplus h.normed h'.normed)

theorem box_move {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (e : ∀ i, X i ≃+ X' i) :
    φ.Box (fun i => (S i).move (e i).toEquiv (Y i)) fun i => (D i).comap (e i).symm.toAddMonoidHom := by
  have := h.finite
  have := fun i => Finite.of_equiv _ (e i).toEquiv
  refine IsFibreBox.box ⟨(bx h).st.move e, ?_⟩ (h.normed.move _) (pt_move _ h.normed)
  rw [← transport_quotientFlag h.sample e, ← mv_cadd_distrib, ← mv_zero fun i => (e i).toEquiv, ← (bx h).opp]
  congr 3; ext; simp

theorem box_whole {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (hX : I.Sample X) :
    φ.Box (fun i => (S i).whole (X i) (-1)) fun _ => ⊥ := by
  exact (bx_wh_neg_one_bot hX).box (tame_whole hX _).normed rfl

theorem box_rigid {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y M : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (γ : ∀ i, X i ≃+ X i) (e : φ.IsSum Y (fun i => (S i).move (γ i).toEquiv (Y i)) M) (r : φ.rk M (fun i => .id (X i)) ≤ φ.rk M (fun i => QuotientAddGroup.mk' (D i))) :
    φ.Same (fun i => (S i).move (γ i).toEquiv (Y i)) Y := by
  have := h.finite
  have n := h.normed.move fun i => (γ i).toEquiv
  simp only [rk_eq h.sample (e.normed h.normed n), QuotientAddGroup.ker_mk', pt_sum e h.normed n, pt_move _ h.normed] at r
  rw [same_iff n h.normed, pt_move _ h.normed]
  exact (bx h).rigid γ r

theorem box_mor_of_smul {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {D : ∀ i, AddSubgroup (X i)} {D' : ∀ i, AddSubgroup (X' i)} {c c' : ℝ} {f : ∀ i, X i →+ X' i}
    (h : φ.Box Y D) (h' : φ.Box Y' D') (hc : 0 < c) (hc' : 0 < c') (m : φ.Mor (fun i => ((c : ℝ) • Y i)) (fun i => ((c' : ℝ) • Y' i)) f) :
    φ.Mor Y Y' f := by
  have := h.finite; have := h'.finite
  rw [mor_iff (h.normed.smul hc.le) (h'.normed.smul hc'.le), pt_dil h.normed hc.le, pt_dil h'.normed hc'.le] at m
  exact (mor_iff h.normed h'.normed).2 ((bx h).mo (bx h') hc hc' m)

theorem box_mor_whole {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.Mor Y (fun i => (S i).whole (X i) (-1)) fun _ => .id _ := by
  have := h.finite
  obtain ⟨t, ht, m⟩ := h.whole
  exact box_mor_of_smul h (box_whole h.sample) one_pos ht (by simpa [System.dil_whole _ _ ht.le] using m)

end ShtukaTheory.State
