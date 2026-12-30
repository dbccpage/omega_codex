import Gln.GaussianModel.Varieties.WeilCohomology.GraphScaling
import Gln.GaussianModel.Varieties.WeilCohomology.Symmetry

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent RamanujanBound Finset CategoryTheory MonoidalCategory CartesianMonoidalCategory Super Theory.Curve

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {W X Y : Obj}
  {σ : Qbar ≃+* Qbar} {t : ℝ} {φ : F →ₒ[Qbar] F}

variable (γ) in
theorem push_graph (f : X ⟶ Y) (x : Λ X.var γ) : Λ.push (lift (𝟙 X) f).map x = (scaled γ).pull (fst ..) x * (scaled γ).pull (lift (fst X Y ≫ f) (snd ..)) ((scaled γ).Δ Y) :=
  (x.lim.push ((Variety.Map.id _).pair f.map)).unique ((x.lim.pull (X.var.fst Y.var)).mul (.pull (f.map.prodMap (.id Y.var)) .Δ)) fun _ => by
    rw [map_smul, ← CorrespondenceSpace.comp_graph]; simp [CorrespondenceSpace.graph, ClassSpace.mul_push]

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] (h : γ.IsSymmetry σ t φ)

theorem chi_pow_move (x : Λ X.var γ) {k : ℕ} (l : k ≤ X.S.dim) :
    Λ.chi ((∑ j, X.S.units t j • Λ.ω _ γ j) ^ k * move h x) = t ^ X.dim * Λ.chi ((∑ j, Λ.ω _ γ j) ^ k * x) := by
  induction x using cycle_induction with
  | cl α W c =>
    have := coeff_mem (A := ⊥) (q := fun k => (k.factorial : ℝ)⁻¹ * (Λ.chi ((∑ j, X.S.units t j • Λ.ω _ γ j) ^ k * move h (γ.cl X.var W)) -
      t ^ X.dim * Λ.chi ((∑ j, Λ.ω _ γ j) ^ k * γ.cl X.var W))) ?_ (Nat.lt_succ_of_le l)
    · simpa [Nat.factorial_ne_zero, sub_eq_zero] using this
    have high {u : X.S.ι → ℝ} (p : ∀ i, 0 < u i) : Tendsto (fun m : ℕ => u * fun _ => (m : ℝ)) atTop atTop :=
      tendsto_atTop.2 fun b => eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.const_mul_atTop (p i)).eventually_ge_atTop (b i)
    filter_upwards [(high (u := 1) (by simp)).eventually_forall_ge_atTop c, (high (X.S.units_pos h.pos)).eventually_forall_ge_atTop (h.isCycle c), eventually_gt_atTop 0] with m a b p
    have e (t : ℝ) (j) : (if X.S.moving j then X.S.units t j * m else ⌈X.S.units t j * m⌉) = m * X.S.units t j := by split_ifs <;> simp [Blocks.units, mul_comm, *]
    have := h.dim_move W (fun _ => m) (by simp [p])
    rw [γ.dim_eq_chi X.var b, γ.dim_eq_chi X.var (by simpa using a), X.vol, ← move_cl h c, ← sub_eq_zero] at this
    simp only [Pi.mul_apply, e, Int.ceil_natCast, Int.cast_natCast, ite_self, Λ.line, mul_smul, ← smul_sum, smul_pow, sum_mul (range _), map_sum, mul_sum,
      ← sum_sub_distrib, smul_mul_assoc, map_smul, smul_eq_mul] at this
    exact Eq.trans (sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring) this
  | _ => simp_all [mul_add, mul_left_comm]

theorem chi_move (x : Λ X.var γ) : Λ.chi (move h x) = t ^ X.dim * Λ.chi x := by simpa using chi_pow_move h x (Nat.zero_le _)

def act : Module.End ℝ ((scaled γ).A X) := move h

def complexifiedAct : Module.End ℂ ((super γ).A X) := (act h).baseChange ℂ

@[simp] theorem complexifiedAct_real (x : (scaled γ).A X) : complexifiedAct h ((scaledCurve γ).real x) = (scaledCurve γ).real (act h x) :=
  (map_add ..).trans (congrArg (Theory.parts _) (map_zero (act h)))

theorem IsBlock.complexifiedAct_pull {f : X ⟶ Y} {π} (b : IsBlock f π) (e : π.Bijective) (y) : complexifiedAct h ((super γ).pull f y) = (super γ).pull f (complexifiedAct h y) := by
  have k (y) : act h ((scaled γ).pull f y) = (scaled γ).pull f (act h y) := move_rename h (b.isMap e).choose_spec y
  obtain ⟨a, b, rfl⟩ := exists_real _ y
  simp only [map_add, map_smul, ← real_pull, complexifiedAct_real, k]

variable (c : ∀ x, φ (γ.const x) = γ.const x)

include c in
theorem complexifiedAct_eq_self (f : ∀ i, X.S.moving i = false) (x : (super γ).A X) : complexifiedAct h x = x := by
  obtain ⟨a, b, rfl⟩ := exists_real _ x
  simp [show ∀ x : (scaled γ).A X, act h x = x from move_fixed h c f]

def presymmetry (h : γ.IsSymmetry σ t φ) (c : ∀ x, φ (γ.const x) = γ.const x) : (super γ).Presymmetry where
  act := complexifiedAct h
  scale X := t ^ X.dim
  scale_ne := by simp [h.pos.ne']
  scale_tensor := by simp [Obj.dim_tensor, pow_add]
  chi_act {X} x := by
    obtain ⟨a, b, rfl⟩ := exists_real _ x
    simp [show ∀ x : (scaled γ).A X, (scaled γ).chi (act h x) = t ^ X.dim * (scaled γ).chi x from chi_move h]; ring
  act_box {X Y} x y := by
    have k (x y) : act h ((scaled γ).pull (fst X Y) x * (scaled γ).pull (snd ..) y) = (scaled γ).pull (fst ..) (act h x) * (scaled γ).pull (snd ..) (act h y) :=
      (congrArg _ (Λ.box_def x y)).symm.trans ((map_box h x y).trans (Λ.box_def ..))
    obtain ⟨⟨a, b, rfl⟩, a, b, rfl⟩ := And.intro (exists_real _ x) (exists_real _ y)
    simp only [map_add, map_smul, ← real_pull, complexifiedAct_real, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← map_mul, k]
  act_m _ _ := complexifiedAct_eq_self h c (X := E ⊗ E) (Sum.rec (fun _ => rfl) fun _ => rfl) _
  act_exchange {V W X Y} := by
    simp only [← lift_fst_comp_snd_comp]
    have l := isBlock_fst; have r := isBlock_snd
    refine ((((l ..).comp (l ..)).lift ((r ..).comp (l ..))).lift (((l ..).comp (r V W)).lift ((r ..).comp (r X Y)))).complexifiedAct_pull h ?_
    convert! (Equiv.sumSumSumComm V.S.ι X.S.ι W.S.ι Y.S.ι).bijective using 1
    funext i; obtain (_ | _) | _ | _ := i <;> rfl

theorem Rational.scales [X.Moving] [Y.Moving] {f : X ⟶ Y} (r : Rational f) : (presymmetry h c).Scales f := by
  obtain ⟨x, a, b⟩ : ∃ x, (scaledCurve γ).real x = (super γ).graph f ∧ act h x = t ^ Y.dim • x :=
    ⟨_, (congrArg (scaledCurve γ).real (push_graph γ f 1)).trans (show (scaledCurve γ).real ((scaled γ).pull (fst X Y) 1 * (scaled γ).pull _ ((scaled γ).Δ Y)) = _ by simp [graph]), move_graph h r⟩
  rw [Presymmetry.Scales, ← a]; exact (complexifiedAct_real ..).trans (by rw [b, map_smul, ← Complex.coe_smul, Complex.ofReal_pow]; rfl)

theorem scales_fixed (f : X ⟶ Y) (x : ∀ i, X.S.moving i = false) (y : ∀ i, Y.S.moving i = false) : (presymmetry h c).Scales f :=
  (complexifiedAct_eq_self h c (X := X ⊗ Y) (Sum.rec x y) _).trans (by simp [presymmetry, Obj.dim, y])

def symmetry : (super γ).Symmetry :=
  let z := presymmetry h c
  have one {X} : z.act (1 : (super γ).A X) = 1 := by rw [← map_one (scaledCurve γ).real]; exact (complexifiedAct_real ..).trans (congrArg _ (move_one h X))
  have k (X Y : Obj) : z.Keeps (fst X Y) := fun x => by simpa [one] using z.act_box (Y := Y) x 1
  have l := isBlock_fst; have r := isBlock_snd
  { toPresymmetry := z
    act_one := one
    act_mul {X} x y := by
      obtain ⟨f, g, π, a, b, e⟩ := exists_split X
      have : (X.part true).Moving := ⟨fun _ => rfl⟩
      have i := (rational_id.scales (X := X.part true) h c).tensor (scales_fixed h c (𝟙 (X.part false)) (fun _ => rfl) fun _ => rfl)
      have d := ((rational_id.lift rational_id).scales (X := X.part true) h c).tensor
        (scales_fixed h c (lift (𝟙 (X.part false)) (𝟙 _)) (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
      have j := (rational_id.scales (X := X.part true ⊗ X.part true) h c).tensor
        (scales_fixed h c (𝟙 (X.part false ⊗ X.part false)) (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
      rw [id_tensorHom_id] at i j
      have p : z.Keeps f := a.complexifiedAct_pull h b
      have := (p.comp ((d.keeps i j).comp z.act_exchange)) ((super γ).pull (fst ..) ((super γ).pull g x) * (super γ).pull (snd ..) ((super γ).pull g y))
      rw [z.act_box] at this
      simpa [← p _, e] using this
    act_conj x := by obtain ⟨a, b, rfl⟩ := exists_real _ x; simp [z, presymmetry]
    keeps_left X Y := by
      convert Presymmetry.Keeps.comp (z := z) (((((l ..).comp (l X Y)).lift (r _ E)).lift ((l ..).comp (r ..))).complexifiedAct_pull h ?_) (k _ _)
      · apply hom_ext <;> simp
      · exact ⟨by rintro ((_ | _) | _) ((_ | _) | _) ⟨⟩ <;> rfl, by rintro ((i | i) | i); exacts [⟨.inl (.inl i), rfl⟩, ⟨.inr i, rfl⟩, ⟨.inl (.inr i), rfl⟩]⟩
    keeps_right X Y := by
      convert Presymmetry.Keeps.comp (z := z) (((((l ..).comp (r X Y)).lift (r _ E)).lift ((l ..).comp (l ..))).complexifiedAct_pull h ?_) (k _ _)
      · apply hom_ext <;> simp
      · exact ⟨by rintro ((_ | _) | _) ((_ | _) | _) ⟨⟩ <;> rfl, by rintro ((i | i) | i); exacts [⟨.inr i, rfl⟩, ⟨.inl (.inl i), rfl⟩, ⟨.inl (.inr i), rfl⟩]⟩ }

@[simp] theorem symmetry_act : (symmetry h c).act (X := X) = complexifiedAct h := rfl
@[simp] theorem symmetry_scale : (symmetry h c).scale X = t ^ X.dim := rfl

theorem Rational.onH [X.Moving] [Y.Moving] {f : X ⟶ Y} (r : Rational f) (y) : (symmetry h c).onH (H.pull f y) = H.pull f ((symmetry h c).onH y) :=
  have x := rational_id.scales (X := X) h c; have y' := rational_id.scales (X := Y) h c; have e := scales_fixed h c (𝟙 E) (fun _ => rfl) fun _ => rfl
  (symmetry h c).onH_pull y ((r.scales h c).keeps x y') (tensorHom_id f E ▸ ((r.scales h c).tensor e).keeps (by simpa using x.tensor e) (by simpa using y'.tensor e))

include c

theorem move_mul (x y : Λ X.var γ) : move h (x * y) = move h x * move h y :=
  have (x y : (scaled γ).A X) : act h (x * y) = act h x * act h y := (scaledCurve γ).real_injective <| by
    simpa only [symmetry_act, ← map_mul, complexifiedAct_real] using (symmetry h c).act_mul ((scaledCurve γ).real x) ((scaledCurve γ).real y)
  this x y

theorem eq_of_move {x y : Λ X.var γ} (e : ∀ a, Λ.chi (x * move h a) = Λ.chi (y * move h a)) : x = y :=
  have : Function.Surjective (move (X := X.var) h) := LinearMap.surjective_of_injective <| (injective_iff_map_eq_zero _).2 fun a z => Λ.eq_zero_of_dot fun b => by
    simpa [move_mul h c, z, h.pos.ne', Λ.dot_def] using chi_move h (a * b)
  sub_eq_zero.1 (Λ.eq_zero_of_dot (this.forall.2 fun a => by rw [Λ.dot_def, sub_mul, map_sub, e, sub_self]))

theorem move_sum [X.Moving] : move h (∑ j, Λ.ω X.var γ j) = t • ∑ j, Λ.ω X.var γ j := by
  obtain z | p := X.S.dim.eq_zero_or_pos
  · simp [show ∑ j, Λ.ω X.var γ j = 0 by
      simpa using (γ.limCl_logLine (X := X.var) (g := fun i _ => γ.n i) (a := 1) (by simp [(γ.pos _).ne'])).unique .zero fun _ => Motive.logLine_dim_zero (z ▸ X.e.smooth.2) _]
  exact eq_of_move h c fun a => by rw [← move_mul h c, chi_move]; simpa [← smul_sum] using (chi_pow_move h a p).symm

theorem Rational.move [X.Moving] [Y.Moving] {f : X ⟶ Y} (r : Rational f) (y) : move h (Λ.pull f.map y) = Λ.pull f.map (move h y) :=
  have (y : (scaled γ).A Y) : act h ((scaled γ).pull f y) = (scaled γ).pull f (act h y) := (scaledCurve γ).real_injective <| H.of_injective <| by
    simpa only [← H.of_pull, ← real_pull, Symmetry.onH_of, symmetry_act, complexifiedAct_real] using r.onH h c (.of ((scaledCurve γ).real y))
  this y

end GaussianVarieties.Weil
