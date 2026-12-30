import Gln.GaussianModel.RankTwo.Points.Rows.Mean
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations Maass Planes Filter Topology Finset Lattices Line
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {l : Filter I} {p : I → ℕ}
  {A : I → G → Qbar → L.Sub ι} {Λ d d' : ℝ}

namespace IsFormula

theorem const (t : Tendsto p l atTop) (K : I → L.Sub ι) [k : HasLim K] : IsFormula W l p fun i _ _ => K i where
  on := k.out.imp fun _ => .imp_right fun h i _ _ => h i
  holder := ⟨0, by simp⟩
  basis := by simp
  rational := (eventually_ge_atTop 1).mono fun s o => ⟨0, (t.eventually_ge_atTop 1).mono fun i h _ =>
    .const (by positivity) ((inv_le_one_of_one_le₀ o).trans (one_le_mul_of_one_le_of_one_le o (Nat.one_le_cast.2 h))) _⟩

theorem eventually_fits {p : I → RayPrime} (t : Tendsto (fun i => (p i : ℕ)) l atTop) (m : Member) :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ i in l, Fits ((p i).leg, 1) s⁻¹ (s * (p i : ℕ)) m := by
  filter_upwards [eventually_gt_atTop (m.scale 0), tendsto_inv_atTop_zero.eventually_le_const (m.pos 1)] with s a b
  filter_upwards [((tendsto_natCast_atTop_atTop.comp t).const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)] with i c
  exact ⟨inv_pos.2 ((m.pos 0).trans a), by simpa, by simpa, by rw [RayPrime.coe_leg]; gcongr⟩

theorem member {p : I → RayPrime} (t : Tendsto (fun i => (p i : ℕ)) l atTop) (Y : Rules W) (m) :
    IsFormula W l (p ·) fun i B z => Y.member (direction B ((p i).leg, 1) z) m where
  on := ⟨_, Y.countable, fun _ _ _ => Y.on _⟩
  holder := ⟨√(Y.C * Lattices.size m.g ^ 2), fun i v B z => by
    rw [← Real.sqrt_mul' _ (move_nonneg v), dist_comm]
    refine Real.le_sqrt_of_sq_le ?_
    simpa [Rules.member, Member.problem, Problem.translate, mul_assoc] using
      Y.dist_near ((Near.of_move (P := m.problem (direction B ((p i).leg, 1) z)) _).mono (move_conj_le m.g v))⟩
  basis := (eventually_fits t m).exists.choose_spec.mono fun i f B γ α α' e => by
    simpa [Rules.member, Member.problem, mul_assoc] using Y.dist_near (.basis (B := m.g * B) γ f.legs e)
  rational := (eventually_fits t m).mono fun _ h => ⟨_, h.mono fun _ => isRational_member Y⟩

theorem perm (h : IsFormula W l p A) (g) : IsFormula W l p fun i B z => perm g (A i B z) where
  on := let ⟨_, s, a⟩ := h.on; ⟨_, s.image g, fun _ _ _ => On.image (a ..) g⟩
  holder := by simpa using h.holder
  basis := h.basis.mono fun _ h _ _ _ _ e => congrArg _ (h _ _ _ _ e)
  rational := h.rational.mono fun _ => .imp fun _ h => h.mono fun _ h B => (h B).perm g

theorem relImage (h : IsFormula W l p A) (K : I → L.Sub (ι ⊕ κ)) [k : HasLim K] : IsFormula W l p fun i B z => (K i).relImage (A i B z) where
  on := let ⟨_, s, a⟩ := h.on; let ⟨_, t, k⟩ := k.out; ⟨_, t.union s, fun i _ _ => Class.relImage _ (On.inl (k i)) (On.inr (a ..))⟩
  holder := h.holder.imp fun _ h _ _ _ _ => by grw [dist_relImage, h]; simp
  basis := h.basis.mono fun _ h _ _ _ _ e => congrArg _ (h _ _ _ _ e)
  rational := h.rational.mono fun _ ⟨_, h⟩ => ⟨_, h.mono fun _ h B => (h B).relImage _⟩

theorem sigma (t : Tendsto p l atTop) {ι : α → Type} [∀ a, Finite (ι a)] {A : ∀ a, I → G → Qbar → L.Sub (ι a)} (h : ∀ a, IsFormula W l p (A a)) :
    IsFormula W l p fun i B z => .sigma (A · i B z) := by
  have := Fintype.ofFinite α
  choose S s o using fun a => (h a).on
  choose C c using fun a => (h a).holder
  refine ⟨⟨_, Set.countable_iUnion s, fun _ _ _ => Class.sigma _ fun a => On.mono (o ..) (Set.subset_iUnion S a)⟩, ⟨∑ a, C a, fun _ _ _ _ => ?_⟩,
    (eventually_all.2 fun a => (h a).basis).mono fun _ h _ _ _ _ e => congrArg _ (funext fun a => h a _ _ _ _ e), ?_⟩
  · rw [dist_sigma, sum_mul]; exact sum_le_sum fun _ _ => c ..
  filter_upwards [eventually_all.2 fun a => (h a).rational, (const (W := W) t fun _ => (⊤ : L.Sub Unit)).rational] with s h ⟨_, k⟩
  choose n h using h
  exact ⟨∑ a, n a, ((eventually_all.2 h).and k).mono fun i h B => .sigma (h.2 B).pos (h.2 B).le fun a => h.1 a B⟩

end IsFormula

theorem TiltLe.mono (h : TiltLe l p A Λ d) (le : d ≤ d') : TiltLe l p A Λ d' := fun B => (h B).mono fun _ h => h.mono fun _ h => h.trans (by gcongr)

theorem TiltLe.perm (h : TiltLe l p A Λ d) (g) : TiltLe l p (fun i B z => perm g (A i B z)) Λ d := by simpa only [TiltLe, tiltHt_perm] using h

theorem TiltLe.relImage (h : TiltLe l p A Λ d) (q : ∀ i, 0 < p i) (o : 0 ≤ Λ) (lt : d < d') (K : I → L.Sub (ι ⊕ κ)) :
    TiltLe l p (fun i B z => (K i).relImage (A i B z)) Λ d' := fun B => (h B).mono fun i h => by
  obtain ⟨δ, e, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Λ + 1)
  obtain ⟨R, r, near⟩ := Degrees.dense.exists_dist_lt (K i) e
  filter_upwards [h, (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (Nat.cast_pos.2 (q i))).const_mul_atTop e).eventually_ge_atTop (ht R)]
    with ζ h big
  have u : 0 ≤ p i * Real.log ζ := by positivity
  obtain ⟨X, x, -, eq⟩ := exists_tiltHt' (mul_nonneg o u) (A i B ζ)
  grw [tiltHt_le (mul_nonneg o u) (Class.relImage _ r x), ht_relImage_le r x, dist_relImage, dist_comm R, near.le, big]
  dsimp; linear_combination eq + h + p i * Real.log ζ * small.le

variable {Ω : Lin} [Tensor Ω] {S : Presurface Ω} {Y : Coordinate W} {p : I → RayPrime} (R : S.Realises Y) (e : R.Expr ι)

variable (p) in
def formula (i : I) (B : G) (z : Qbar) : L.Sub ι := R.eval e (direction B ((p i).leg, 1) z)

variable (t : Tendsto (fun i => (p i : ℕ)) l atTop)
include t

theorem isFormula_formula : IsFormula W l (p ·) (formula p R e) :=
  have (x : Letter) : IsFormula W l (p ·) fun i B z => Y.letter (direction B ((p i).leg, 1) z) x := match x with
    | (none, m) => .member t _ m
    | (some g, m) => @IsFormula.const _ _ _ _ _ _ _ _ _ t (fun i => Y.member (.ofPoint g.g (p i).leg 1 g.sheet) m) (.of_on Y.countable fun _ => Y.on _)
  (IsFormula.sigma t fun a => (this (e.g a).2).perm (e.g a).1).relImage fun _ => R.emb e.K

theorem formula_nat : ∀ᶠ i in l, ∀ B (ζ : ℕ), formula p R e i B ζ = R.eval e (onLine B ((p i).leg, 1) ζ) := by
  have (x : Letter) : ∀ᶠ i in l, ∀ B (ζ : ℕ), Y.letter (direction B ((p i).leg, 1) ζ) x = Y.letter (onLine B ((p i).leg, 1) ζ) x := match x with
    | (none, m) => (IsFormula.eventually_fits t m).exists.choose_spec.mono fun _ f B ζ => (member_onLine Y.toRules f B ζ).symm
    | (some g, m) => .of_forall fun _ _ _ => rfl
  exact (eventually_all.2 fun a => this (e.g a).2).mono fun i h B ζ => by simp only [formula, Members.Realises.eval, Expr.eval, allCopies, h]

theorem onFar_formula : ∀ᶠ i in l, ∀ z : G × Qbar, onFar (p i) (formula p R e i) z.1 z.2 = R.eval e (far (p i) z) := by
  have (x : Letter) : ∀ᶠ i in l, ∀ z : G × Qbar, Y.letter (direction (z.1 * farMat (p i) z.2) ((p i).leg, 1) (farDir (p i) z.2)) x = Y.letter (far (p i) z) x := match x with
    | (none, m) => (IsFormula.eventually_fits t m).exists.choose_spec.mono fun _ f z => onFar_member Y.toRules (by simpa using f.ordered) ..
    | (some g, m) => .of_forall fun _ _ => rfl
  exact (eventually_all.2 fun a => this (e.g a).2).mono fun i h z => by simp only [onFar, formula, Members.Realises.eval, Expr.eval, allCopies, h]

theorem tendsto_farLegs : Tendsto (fun i => ((p i).leg, (1 : Leg))) l farLegs := by
  simpa [farLegs, Function.comp_def] using tendsto_natCast_atTop_atTop.comp t

theorem tendsto_limitRk (B) : Tendsto (fun i => limitRk (formula p R e i B)) l (𝓝 (rk (R.generic e))) :=
  (closed_nhds_basis _).tendsto_right_iff.2 fun s m => by
    filter_upwards [(tendsto_farLegs t).eventually (eventually_bind.1 (((R.moving B).rk_eval e).eventually m.1)), formula_nat R e t,
      (isFormula_formula R e t).rational.exists.choose_spec.choose_spec] with i h k r
    exact m.2.mem_of_tendsto (r B).tendsto (by simp only [k]; exact h)

theorem eventually_tiltLe {X : Ω.Sub ι} (x : S.Formula X) {ε} (o : 0 < ε) :
    ∀ᶠ Λ in atTop, ∀ e, TiltLe l (p ·) (formula p R e) Λ (ht (S.line.emb X) + (ε + Λ * dist X (R.generic e))) := (R.degree x ε o).mono fun Λ h e B => by
  filter_upwards [(tendsto_farLegs t).eventually (h e B), formula_nat R e t, t.eventually_gt_atTop 0] with i h k q
  filter_upwards [h, eventually_gt_atTop 1] with ζ h z
  rw [k, ← div_le_iff₀ (mul_pos (Nat.cast_pos.2 q) (Real.log_pos (Nat.one_lt_cast.2 z)))]
  rw [RayPrime.coe_leg] at h; exact sub_le_iff_le_add'.1 (le_of_abs_le h)

end RankTwoForms.Points.Rows
