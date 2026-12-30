import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.ShallowValues
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Filter Setting Ground Matrix Topology GaussianCohomology MulOpposite RamanujanBound TopologicalSpace
open Jets (rlen)
open RankTwoForms.Planes (Short)
variable [Ground] {α β : Type} [Fintype α] [Fintype β] (D : ℕ) (A : Type) [CommRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar] [Transfer.Rational A]

omit [Ground] in
theorem isUnit_of_norm {N : Type} [Ring N] [Norm N] [Neumann N] {x : N} (h : ‖x‖ = 1) : IsUnit x := by
  obtain ⟨y, e⟩ := Neumann.regular x
  refine isUnit_iff_exists.2 ⟨y, ?_, ?_⟩ <;> refine sub_eq_zero.1 (Neumann.eq_zero ((Neumann.nonneg _).antisymm' ?_))
  exacts [by simpa [sub_mul, e, h] using Neumann.sylvester (x * y - 1) x, by simpa [mul_sub, ← mul_assoc, e, h] using Neumann.sylvester x (y * x - 1)]

theorem short_mul (b : ℕ) : Short (b * τ.N ·) := ⟨b, .of_forall fun _ => le_rfl⟩

theorem exists_jets : ∃ S, IsSeparable S ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∀ b > 0, ∃ P : Legs fun i (_ : Λ) => b * τ.N i, P.Fits D A ∧ ∀ s, P.jet s ∈ S := by
  choose P h using fun (n) (b : ℕ+) => Legs.exists_fits D A (Λ := Fin n) (fun _ => short_mul b) fun i _ => Nat.le_mul_of_pos_left (τ.N i) b.2
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  refine ⟨⋃ (n) (b) (k) (a), .range fun t => (P n b).jet (k, a, t), .iUnion fun _ => .iUnion fun b => .iUnion fun _ => .iUnion (Legs.isSeparable _ (short_mul b)), fun Λ _ _ b p => ?_⟩
  let e := Fintype.equivFin Λ; let Q := P (Fintype.card Λ) ⟨b, p⟩; let f (i) := e.arrowCongr (.refl (Fin (b * τ.N i)))
  have k (i s) : Line.jet _ s = (Line.jet (K := Qbar) _ (e s.1, s.2)).submatrix (f i) (f i) := Matrix.ext fun _ _ => Fintype.prod_equiv e _ _ (by simp [f])
  let Q' : Legs fun i (_ : Λ) => b * τ.N i := { frame := Q.frame, dec := Q.dec, equiv i := (Equiv.prodCongr (.refl _) (f i)).trans (Q.equiv i) }
  have same (s) : Q'.jet s = Q.jet (e s.1, s.2) := congrArg (rows Q.frame) (by ext; simpa [k, Q'] using .inl rfl)
  refine ⟨Q', ⟨(h ..).off, fun ρ => ?_⟩, fun s => by simp only [same, Set.mem_iUnion]; exact ⟨_, _, _, _, _, rfl⟩⟩
  obtain ⟨R, r⟩ := (h (Fintype.card Λ) ⟨b, p⟩).legs ρ
  exact ⟨⟨R.frame, fun i => (f i).trans (R.equiv i)⟩, fun s y i u 𝔣 => .trans (by simp only [Transfer.Legs.jet, k]; congr 4; ext; simp) (r (e s.1, s.2) y i (u.trans (same s)) 𝔣)⟩

def needed (tame : Set F) : Set Ops := toOps '' tame ∪ (embed '' tame ∪ (exists_jets D A).choose)

variable {D} {v : L.Place} (ρ : Root D v)

namespace Root

theorem exists_reduce (n : ℕ) : ∃ (N : NeumannAlg ℚ) (ψ : ρ.O →+* N), (∃ k : ℕ, ψ (Hat.of ρ.π ^ k) = 0) ∧ ‖ψ (Hat.of ρ.π)‖ = lenTo (im (asMap ρ.π.1)) v (n + 1) / (n + 1) := by
  obtain ⟨⟨N, φ, h, -⟩, δ, p, l⟩ := And.intro (exists_depth v n.cast_add_one_pos) ρ.exists_order
  obtain ⟨k, m⟩ := exists_lt_nsmul p (n + 1)
  have z : φ (ρ.π ^ (k + 1)) = 0 := Neumann.eq_zero (by rw [h, (isDeep_of_tail (x := ρ.π ^ (k + 1)) (by positivity) (l k)).mono (by rw [nsmul_eq_mul] at m; linarith), zero_div])
  obtain ⟨ψ, e⟩ := Hat.exists_lift (k := Qbar) φ z
  exact ⟨N, ψ, ⟨k + 1, by rw [← map_pow, e, z]⟩, by rw [e, h]⟩

abbrev Ranks (n) := (ρ.exists_reduce n).chooseᵐᵒᵖ
def reduce (n) : ρ.Oᵐᵒᵖ →+* ρ.Ranks n := (ρ.exists_reduce n).choose_spec.choose.op
def toHat : (integralOperators₂ v)ᵐᵒᵖ →ₐ[Qbar] ρ.Oᵐᵒᵖ := Hat.of.op

theorem tendsto_power (k) : Tendsto (fun n => ‖ρ.reduce n (ρ.toHat (ρ.power k))‖) atTop (𝓝 1) := by
  obtain ⟨t, p, l⟩ := ρ.finite
  have one : Tendsto (fun n => ‖ρ.reduce n (ρ.toHat (op ρ.π))‖) atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [mul_zero, sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t).const_sub 1) tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop t).mono fun n h => le_of_le_of_eq ((le_div_iff₀ n.cast_add_one_pos).2 (by
      have := le_lenTo_sub (im (asMap ρ.π.1)) v p (b := n + 1) (by linarith)
      simp only [(ρ.pure t).resolve_right l.ne, Nat.card_unique, Nat.cast_one] at this
      field_simp; linarith [lenTo_nonneg (im (asMap ρ.π.1)) v t])) (ρ.exists_reduce n).choose_spec.choose_spec.2.symm) (.of_forall fun _ => Neumann.le_one _)
  induction k with
  | zero => simp [power, Neumann.one]
  | succ k ih =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [add_sub_cancel_right] using (ih.add one).sub_const 1) tendsto_const_nhds (fun n => ?_) fun _ => Neumann.le_one _
    simpa only [power, pow_succ, map_mul, sub_le_iff_le_add'] using Neumann.sylvester ..

abbrev deep (n) : (ρ.toLocal A).Value (ρ.Ranks n) := ⟨ρ.Ranks n, (RingEquiv.moduleEndSelf (ρ.Ranks n)).toRingHom.comp (mirrored (ρ.reduce n))⟩

omit [Algebra A Qbar] [Transfer.Rational A] in
theorem rankOn_deep (n) (m : Matrix α β _) : Transfer.rankOn (ρ.deep A n) ⊤ m = mrank (m.map (ρ.reduce n)) := by
  rw [Transfer.rankOn, Submodule.pi_top, Submodule.map_top, show Transfer.rows (ρ.deep A n) m = (m.map (ρ.reduce n)).vecMulLinear from
    LinearMap.ext fun _ => funext fun _ => Transfer.rows_apply ..]; rfl

omit [Algebra A Qbar] [Transfer.Rational A] in
theorem rlen_range_le_sum_norm {N : Type} [Ring N] [Norm N] [Neumann N] (f : (α → N) →ₗ[N] N) (c : α → N) (h : ∀ x, f x = ∑ a, x a * c a) : rlen N f.range ≤ ∑ a, ‖c a‖ := by
  rw [show f = .proj () ∘ₗ (of fun a (_ : Unit) => c a).vecMulLinear from LinearMap.ext h]
  exact (linearMapRealRank_comp_le_right ..).trans ((mrank_le_sum _).trans (by simp))

omit [Algebra A Qbar] [Transfer.Rational A] in
theorem rlen_range_op_pow_eq_norm (n k) : rlen (ρ.Ranks n) ((ρ.deep A n).op (Hat.of ρ.π ^ k)).range = ‖ρ.reduce n (ρ.toHat (ρ.power k))‖ := by
  rw [← map_pow]; exact (congrArg (fun S : Submodule (ρ.Ranks n) (ρ.Ranks n) => rdim (ρ.Ranks n) S) (LinearMap.span_singleton_eq_range (ρ.Ranks n) _ (ρ.reduce n (ρ.toHat (ρ.power k))))).symm.trans (realDim_span_singleton _)

omit [Algebra A Qbar] [Transfer.Rational A] in
theorem rlen_range_form_sub_le_sum_norm (n k) (x y : α → _) : rlen (ρ.Ranks n) ((ρ.deep A n).op (Hat.of ρ.π ^ k) ∘ₗ (ρ.deep A n).form (ρ.coef A <| x ·) - (ρ.deep A n).form (ρ.coef A <| y ·)).range ≤
    ∑ a, ‖up (x a) * up (ρ.power k) - up (y a)‖ := by
  let θ := (ρ.reduce n).comp (ρ.toHat.comp (copy coefSites).op).toRingHom
  refine (rlen_range_le_sum_norm _ (fun a => θ (x a * ρ.power k - y a)) fun u => ?_).trans (Finset.sum_le_sum fun a _ => (norm_le_up θ _).trans_eq (by rw [map_sub, map_mul]))
  rw [show (Hat.of ρ.π ^ k : ρ.O) = Hat.of (copy coefSites (ρ.π ^ k)) by simp]
  simp only [Contract.Local.Value.form, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  change (∑ a, u a * θ (x a)) * θ (ρ.power k) - ∑ a, u a * θ (y a) = _
  simp only [map_sub, map_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]

theorem exists_row (f : α → F) : ∃ (k : ℕ → ℕ) (y : ℕ → α → (integralOperators₂ v)ᵐᵒᵖ), (∀ c : α → ℕ, f = (fun a => (c a : F)) → y = fun _ a => (c a : (integralOperators₂ v)ᵐᵒᵖ)) ∧ ((∀ a, toOps (f a) ∈ typical v) → ∀ ε > 0, ∀ᶠ n in atTop,
    1 - ε ≤ ‖ρ.reduce n (ρ.toHat (ρ.power (k n)))‖ ∧ ∀ a, ‖up (y n a) - toOps (f a) * up (ρ.power (k n))‖ ≤ ε) := by
  by_cases! h : ∃ c : α → ℕ, f = fun a => (c a : F)
  · obtain ⟨c, rfl⟩ := h
    have := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
    exact ⟨0, fun _ => (c ·), by simp +contextual [funext_iff], fun _ _ p => by simp [power, Neumann.one, p.le]⟩
  by_cases t : ∀ a, toOps (f a) ∈ typical v; swap; · exact ⟨0, 0, fun c e => (h c e).elim, t.elim⟩
  obtain ⟨x, k⟩ := exists_diagonal_pos (l := atTop) (A := fun _ : ℕ => ℕ × (α → (integralOperators₂ v)ᵐᵒᵖ))
    (p := fun ε n x => 1 - ε ≤ ‖ρ.reduce n (ρ.toHat (ρ.power x.1))‖ ∧ ∀ a, ‖up (x.2 a) - toOps (f a) * up (ρ.power x.1)‖ ≤ ε) (fun ε p => by
      obtain ⟨k, h⟩ := (eventually_all.2 fun a => ρ.exists_scaled (t a) p).exists
      choose y h using h
      exact ((ρ.tendsto_power k).eventually_const_le (sub_lt_self 1 p)).mono fun _ l => ⟨(k, y), l, h⟩) fun _ l h => ⟨by linarith only [l, h.1], fun a => (h.2 a).trans l⟩
  exact ⟨(x · |>.1), (x · |>.2), fun c e => (h c e).elim, fun _ => k⟩

def row (n : ℕ) {α : Type} [Fintype α] (f : α → F) (a : α) := ρ.coef A ((ρ.exists_row f).choose_spec.choose n a)

theorem mem_embed {N : Type} [Ring N] [Norm N] [Neumann N] {θ : (integralOperators₂ v)ᵐᵒᵖ →+* N} {x z} (h : (toOps x, z) ∈ ρ.extension (θ.comp (copy coefSites).op.toRingHom)) :
    (embed x, z) ∈ ρ.extension θ := fun ε p => (h ε p).mono fun k ⟨y, a, b⟩ => ⟨(copy coefSites).op y, by
  rw [← show (copy coefSites).op (ρ.power k) = ρ.power k by simp [power]]
  exact ⟨by rwa [up_copy, up_copy, embed, RingHom.comp_apply, ← map_mul, ← map_sub, Neumann.norm_map], b⟩⟩

theorem eq_of_near {N : Type} [Ring N] [Norm N] [Neumann N] (Θ : (ℕ → (integralOperators₂ v)ᵐᵒᵖ) →+* N) (le : ∀ x ε, (∀ᶠ n in atTop, ‖up (x n)‖ ≤ ε) → ‖Θ x‖ ≤ ε)
    (unit : IsUnit (Θ fun _ => op ρ.π)) {x z} (mem : (x, z) ∈ ρ.extension (Θ.comp (Pi.constRingHom ..))) {y : ℕ → (integralOperators₂ v)ᵐᵒᵖ} {k : ℕ → ℕ}
    (near : ∀ ε > 0, ∀ᶠ n in atTop, ‖up (y n) - x * up (ρ.power (k n))‖ ≤ ε) : Θ y = z * Θ (ρ.power <| k ·) := by
  refine sub_eq_zero.1 (Neumann.eq_zero ((Neumann.nonneg _).antisymm' (le_of_forall_pos_le_add fun ε p => ?_)))
  obtain ⟨j, u, c, d⟩ := (mem (ε / 3) (by positivity)).exists
  have key := le (y * (fun _ => ρ.power j) - (fun _ => u) * (ρ.power <| k ·)) (ε / 3 + ε / 3) <| (near (ε / 3) (by positivity)).mono fun n h => by
    grw [Pi.sub_apply, show up (_ - _) = (up (y n) - x * up (ρ.power (k n))) * up (ρ.power j) - (up u - x * up (ρ.power j)) * up (ρ.power (k n)) by
      simp [sub_mul, (ρ.up_comm j _).right_comm], Neumann.sub_le (_ * _), Neumann.mul_le_left, Neumann.mul_le_left]; exact add_le_add h c
  rw [map_sub, map_mul, map_mul] at key
  rw [← norm_mul_unit (u := Θ fun _ => ρ.power j) (isUnit_power (θ := Θ.comp (Pi.constRingHom ..)) unit j), sub_mul,
    (Commute.map (x := (ρ.power <| k ·)) (y := fun _ => ρ.power j) (funext fun _ => ρ.power_comm ..) Θ).right_comm]
  refine (Neumann.triangle _ _ _).trans ((add_le_add key (show _ ≤ ε / 3 from ?_)).trans_eq (by ring))
  rw [← sub_mul]; exact (Neumann.mul_le_left ..).trans d

def along (e : ℕ → Site ↪ Site) : (ℕ → (integralOperators₂ v)ᵐᵒᵖ) →+* ℕ → ρ.Oᵐᵒᵖ := .pi fun n => (ρ.toHat.comp (copy (e n)).op).toRingHom.comp (Pi.evalRingHom _ n)
theorem along_apply (e x n) : ρ.along e x n = op (Hat.of (copy (e n) (x n).unop)) := rfl

theorem exists_hom {N : Type} [Ring N] [Norm N] [Neumann N] {θ : (integralOperators₂ v)ᵐᵒᵖ →+* N} (unit : IsUnit (θ (op ρ.π))) {tame : Subalgebra Qbar F} (h : ∀ x : tame, toOps x.1 ∈ typical v) :
    ∃ φ : tame →+* N, (∀ c, φ (algebraMap Qbar _ c) = θ (algebraMap Qbar _ c)) ∧ ∀ x, (toOps x.1, φ x) ∈ ρ.extension θ := by
  choose z mem using fun x => exists_value unit (h x)
  have eq {x : tame} {w} (k : w ∈ ρ.extension θ) (e : toOps x.1 = w.1) : z x = w.2 := unique unit (mem x) (e ▸ k)
  exact ⟨.mk' ⟨⟨z, eq (one_mem _) (by simp)⟩, fun x y => eq (mul_mem (mem x) (mem y)) (by simp)⟩ fun x y => eq (add_mem (mem x) (mem y)) (by simp),
    fun c => eq (ρ.mem_extension θ _) rfl, mem⟩

theorem mrank_lines {N Λ : Type} [Ring N] [Norm N] [Neumann N] [Fintype Λ] [DecidableEq Λ] (ψ : (ℕ → ρ.Oᵐᵒᵖ) →+* N) (unit : ∀ e, IsUnit (ψ (ρ.along e fun _ => op ρ.π)))
    {tame : Subalgebra Qbar F} (h : IsTame v (needed D A tame)) {φ : tame → N}
    (mem : ∀ x, (toOps x.1, φ x) ∈ ρ.extension ((ψ.comp (ρ.along fun _ => coefSites)).comp (Pi.constRingHom ..))) {b : ℕ} (pos : 0 < b) {n} (e : n = fun i (_ : Λ) => b * τ.N i) (W : ℕ → Word) :
    ∃ P : Transfer.Legs (ρ.toLocal A) n, ∀ {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β (Λ × Qbar × ℝ ⊕ tame)), (∀ p q s, M p q = .inl s → IsIntegral A s.2.1) →
      mrank (M.map (Sum.elim (fun s => ψ fun t => P.jet (ρ.frame (W t)) s) φ)) = germs.lineRank b (M.map (Sum.map id tame.val)) := by
  subst e
  obtain ⟨P, ⟨off, fits⟩, jets⟩ := (exists_jets D A).choose_spec.2 Λ b pos
  refine (fits ρ).imp fun P' fits α β _ _ M int => .trans ?_ (mrank_embed _ (Nat.cast_pos.2 pos) P (fun _ => ratio_mul b) off)
  let θ := (ψ.comp (ρ.along fun n => onSites (skip (W n).n) (.refl _))).comp (Pi.constRingHom ..)
  have key (p q) : ∃ x ∈ needed D A tame, x = ((M p q).map id tame.val).elim P.jet embed ∧ (x, (M p q).elim (fun s => ψ fun t => P'.jet (ρ.frame (W t)) s) φ) ∈ ρ.extension θ := by
    rcases e : M p q with s | x
    · obtain ⟨y, k⟩ := P.exists_up (k := s.1) ρ.acts (short_mul b) (mem_away (int p q s e)) s.2.2
      refine ⟨up y, k ▸ .inr (.inr (jets s)), k, ?_⟩
      simp only [Sum.elim_inl, fits s y (int p q s e) k]; exact ρ.mem_extension θ y
    refine ⟨embed x, .inr (.inl ⟨x, x.2, rfl⟩), rfl, ρ.mem_embed ?_⟩
    rw [show θ.comp _ = (ψ.comp (ρ.along fun _ => coefSites)).comp (Pi.constRingHom ..) from RingHom.ext fun y => congrArg ψ (funext fun _ => by simp [along_apply, shift_coef])]
    exact mem x
  choose x m e k using key
  exact (mrank_eq (θ := θ) (unit _) h (of fun p q => ⟨_, k p q⟩) m).trans (congrArg mrank (Matrix.ext e))

theorem deepLines [IsDomain A] [IsPrincipalIdealRing A] {tame : Subalgebra Qbar F} (h : IsTame v (needed D A tame)) (q σ) :
    Transfer.DeepLines germs tame (ρ.place A q σ) (ρ.deep A) (ρ.row A) := fun l le => by
  have one (n) : rlen (ρ.Ranks n) (⊤ : Submodule (ρ.Ranks n) (ρ.deep A n)) = 1 := by simp [rlen]
  obtain ⟨V⟩ := Transfer.exists_sight l (Q := ρ.deep A) (N := fun _ => ⊤) (fun _ _ _ => id) fun n => one_pos.trans_eq (one n).symm
  have lim (x : ℕ → ρ.Oᵐᵒᵖ) : Tendsto (fun n => ‖ρ.reduce n (x n)‖) l (𝓝 ‖V.ψ x‖) := by
    have := V.tendsto fun n => of fun _ _ : Unit => x n
    rw [mrank_unique] at this; exact this.congr fun n => (congrArg₂ (· / ·) ((ρ.rankOn_deep A n _).trans (mrank_unique _)) (one n)).trans (div_one _)
  have isUnit (e) {k : ℕ → ℕ} (h : ∀ ε > 0, ∀ᶠ n in atTop, 1 - ε ≤ ‖ρ.reduce n (ρ.toHat (ρ.power (k n)))‖) : IsUnit (V.ψ (ρ.along e (ρ.power <| k ·))) := by
    rw [show ρ.along e _ = fun n => ρ.toHat (ρ.power (k n)) by ext1; simp [along_apply, power, toHat]]
    exact isUnit_of_norm ((Neumann.le_one _).antisymm (le_of_forall_sub_le fun ε p => ge_of_tendsto (lim _) (le (h ε p))))
  have unit (e) : IsUnit (V.ψ (ρ.along e fun _ => op ρ.π)) := by
    simpa only [power, pow_one] using isUnit e fun ε p => (ρ.tendsto_power 1).eventually_const_le (sub_lt_self 1 p)
  have typ (x : tame) := h.1 (.inl ⟨x, x.2, rfl⟩)
  let Θ := V.ψ.comp (ρ.along fun _ => coefSites)
  obtain ⟨φ, scalar, mem⟩ := ρ.exists_hom (θ := Θ.comp (Pi.constRingHom ..)) (unit _) typ
  refine ⟨V, φ, ⟨fun c => (scalar c).trans (congrArg V.ψ (funext fun _ => by simp [along_apply])), fun _ _ => τ.tendsto_N, ?_⟩, fun {α} _ f => ?_⟩
  · rintro Λ _ _ - 𝔣 has _ pos ⟨b, rfl⟩
    choose W w using fun n => (has n).mem
    obtain rfl := funext w
    obtain ⟨P, k⟩ := ρ.mrank_lines A V.ψ unit h mem (Nat.cast_pos.1 pos) (n := fun i (_ : Λ) => ⌈(b : ℝ) * τ.N i⌉₊) (by simp only [← Nat.cast_mul, Nat.ceil_natCast]) W
    exact ⟨fun _ => P, k⟩
  have near := (ρ.exists_row (f · |>.1)).choose_spec.choose_spec.2 fun _ => typ _
  refine ⟨(isUnit (fun _ => coefSites) fun ε p => (near ε p).mono fun _ => And.left).unit, ⟨fun n => ρ.coef A (ρ.power ((ρ.exists_row (f · |>.1)).choose n)), rfl⟩, fun a => ?_⟩
  exact (ρ.eq_of_near Θ (fun x ε h => le_of_tendsto (lim _) (le (h.mono fun n => (norm_le_up ((ρ.reduce n).comp (ρ.toHat.comp (copy coefSites).op).toRingHom) (x n)).trans)))
    (unit _) (mem (f a)) fun ε p => (near ε p).mono fun _ h => h.2 a :)

end Root
end GaussianVarieties.Integral
