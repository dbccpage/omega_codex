import Gln.GaussianModel.Varieties.Fibre.Generic.FactorSymmetry
import Gln.GaussianModel.Varieties.Fibre.Generic.MarkIdeals
import Gln.GaussianModel.Varieties.Fibre.Generic.Classes
import Gln.GaussianModel.Varieties.WeilCohomology.HodgeHyperplaneClass

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound Weil Super CategoryTheory MonoidalCategory CartesianMonoidalCategory MvPolynomial

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} {S T : Blocks} {Y Z : Variety Qbar} {q : ℕ}

def spotMark (r : ℝ) (p : S.Spot) : (S.prod S).Mark := Sum.rec (S.pointMark p.1 (r * p.2 ·)) (S.pointMark p.1 fun i => r * (1 - p.2 i))

theorem map_spotMark [e : Embedded Y S] (p : S.Spot) (n : ℕ) :
    ((spotMark q p).ideal ((S.prod S).units n)).map Embedded.reduce = Jets.pairIdeal Y 1 ((fun _ => q) * S.units n) p := by
  have (r : ℝ) (u : ℕ) : q * r * u = r * (q * u : ℕ) := by push_cast; ring
  rw [map_mark, iSup_sum]
  refine congrArg₂ (· ⊔ ·) (?_ : _ = Ideal.map (Y.fst Y).alg _) (?_ : _ = Ideal.map (Y.snd Y).alg _) <;> simp only [map_mark, Ideal.map_iSup, Ideal.map_mapₐ, comp_aeval] <;>
    exact iSup_congr fun i => congrArg₂ (fun f I => Ideal.map (aeval (R := Qbar) f) I) (funext fun _ => aeval_X ..)
      (congrArg (fun r : ℝ => saturate (_ ^ ⌈r⌉₊ * 1 ⊔ _)) (this _ (S.units n i)))

variable (Y γ) in
theorem cutsOut_thick [e : Embedded Y S] (mov : ∀ k, S.moving k) (pos : 0 < q) :
    Class.CutsOut γ (.range (spotMark q)) fun i => e.thick ((fun _ => q) * S.units (γ.n i)) := by
  have sub : ∀ m ∈ Set.range (spotMark q), ∀ᶠ i in γ.filter, e.thick ((fun _ => q) * S.units (γ.n i)) ≤ (m.ideal ((S.prod S).units (γ.n i))).map Embedded.reduce :=
    Set.forall_mem_range.2 fun p => .of_forall fun i => by
      rw [map_spotMark]; simpa only [one_mul, Nat.ceil_natCast] using Jets.thick_le_pairIdeal (X := Y) 1 ((fun _ => q) * S.units (γ.n i)) p
  obtain ⟨⟨C, good⟩, c, ex⟩ := And.intro (exists_good_thick Y fun _ => q) (Product.eventually_excess Y).exists
  refine ⟨sub, (eventually_ge_atTop fun _ => (c * q : ℝ)).mono fun a l => Class.CutsOut.tendsto_of_le sub fun ε p => ?_,
    (eventually_ge_atTop fun _ => (C : ℝ)).mono fun a l i => good _ (γ.pos i) _ fun j => (Int.cast_le (R := ℝ)).1 (by grw [← Int.le_ceil, ← l j]; simp [-Blocks.cast_units])⟩
  obtain ⟨b, k⟩ := (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a k)).exists
  obtain ⟨s, h⟩ := ex b (ε / S.volAt q ^ 2) (by simp [Blocks.volAt, Blocks.vol, Blocks.units, mov]; positivity)
  refine ⟨spotMark q '' s, Set.image_subset_range .., s.finite_toSet.image _, ((γ.tendsto.const_mul_atTop' pos).eventually h).mono fun i h => ?_⟩
  have u : S.units (q * γ.n i) = (fun _ => q) * S.units (γ.n i) := by ext; simp [Blocks.units, mov]
  have m (f : S.ι → _) : (fun j => ⌈a (f j) * γ.n i⌉₊) ∈ Set.Icc (c • S.units (q * γ.n i)) (b • S.units (q * γ.n i)) := by
    constructor <;> intro j <;> simp [Blocks.units, mov]
    · rify; grw [← Nat.le_ceil, ← l _, mul_assoc]
    · grw [k, ← Nat.one_le_cast.2 pos, one_mul]
  have d : Embedded.degree (X := Y.prod Y) (fun j => ⌈a j * ((S.prod S).units (γ.n i) j : ℕ)⌉) = (e.unit fun j => ⌈a (.inl j) * γ.n i⌉₊, e.unit fun j => ⌈a (.inr j) * γ.n i⌉₊) := by
    refine Prod.ext ?_ ?_ <;> exact congrArg e.degree (funext fun j => .trans (by simp [Blocks.units, mov]) (Int.natCast_ceil_eq_ceil (by grw [← l _]; positivity)).symm)
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (γ.volAt_pos ..), Class.meet, iInf_image, iInf_congr fun _ => iInf_congr fun _ => map_spotMark .., Class.formsIn,
    Class.formsIn, d, inf_comm, inf_comm (Submodule.restrictScalars ..), ← u]
  refine (h _ (m .inl) _ (m .inr)).trans_eq ?_
  simp [Blocks.volAt, Blocks.vol, Blocks.units, mov, mul_pow, Finset.prod_mul_distrib]; field_simp

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] {σ : Qbar ≃+* Qbar} {φ : F →ₒ[Qbar] F} (h : γ.IsSymmetry σ q φ)
  (c : ∀ x, φ (γ.const x) = γ.const x) (X : Obj) [mov : X.Moving]

theorem move_jetClass (c : ∀ x, φ (γ.const x) = γ.const x) : move h (jetClass X.var γ 1) = jetClass X.var γ fun _ => q := by
  have pos := Nat.cast_pos.1 h.pos
  have a := cutsOut_thick γ X.var mov.out one_pos
  obtain ⟨⟨x, l, j⟩, y, k, j'⟩ := And.intro (exists_lim_thick X.var γ 1) (exists_lim_thick X.var γ fun _ => q)
  let turn (σ : Qbar ≃+* Qbar) (p : X.S.Spot) : X.S.Spot :=
    (fun i => ⟨σ ∘ (p.1 i).1, by simpa [funext_iff] using (p.1 i).2.1, fun f m => by rw [Function.comp_def, ← map_aeval_int σ, (p.1 i).2.2 f m, map_zero]⟩, p.2)
  have mark (p) : (spotMark (1 : ℕ) p).move σ q = spotMark q (turn σ p) := by
    have {ι : Type} (v : ι → Qbar) : MvPolynomial.map (σ : Qbar →+* Qbar) '' {f | f.eval v = 0} = {f | f.eval (σ ∘ v) = 0} :=
      Set.ext ((map_surjective (σ : Qbar →+* Qbar) σ.surjective).forall.2 fun f => (map_injective _ σ.injective).mem_set_image.trans
        ((map_eq_zero σ).symm.trans (map_eval (σ : Qbar →+* Qbar) v f).congr_left))
    funext i; cases i <;> simp [spotMark, Blocks.Mark.move, Blocks.pointMark, mov.out, turn, ← this] <;> rfl
  have e : move (X := (X ⊗ X).var) h x = y := by
    rw [← a.cl_eq l, ← (cutsOut_thick γ X.var mov.out pos).cl_eq k, ← Function.Surjective.range_comp (f := turn σ)
      (fun p => ⟨turn σ.symm p, Prod.ext (funext fun _ => Subtype.ext (funext fun _ => σ.apply_symm_apply _)) rfl⟩) (spotMark q)]
    refine (move_cl h a.isCycle).trans (congrArg _ ?_)
    simp only [Problem.move, ← Set.range_comp]; exact congrArg _ (funext fun p => Prod.ext (mark p) (funext fun _ => map_one φ))
  have push (x : Λ (X ⊗ X).var γ) (a) : Λ.chi (Λ.push (fst X X).map x * a) = Λ.chi (x * Λ.pull (fst X X).map a) := Complex.ofReal_injective <| by
    simpa only [pull_toH, ← map_mul, chi_toH] using chi_push_mul γ (fst X X) x (toH γ a)
  have (x : Λ (X ⊗ X).var γ) : move h (Λ.push (fst X X).map (1 - x)) = ((q : ℝ) ^ X.dim)⁻¹ • Λ.push (fst X X).map (1 - move h x) := eq_of_move h c fun a => by
    rw [← move_mul h c, chi_move, smul_mul_assoc, map_smul, push, push, ← (isBlock_fst X X).rational.move h c, ← Weil.move_one h (X ⊗ X), ← map_sub, ← move_mul h c, chi_move]
    simp [Weil.move_one, Obj.dim_tensor, pow_add, mul_assoc, pos.ne']
  rw [jetClass, jetClass, j.limCl_eq, j'.limCl_eq, ← e]
  simpa [← X.vol, Blocks.vol] using! this x

include c in
theorem move_beam_one_eq (d) : move h (unitLineBundle X.var 1 γ d) = unitLineBundle X.var (fun _ => q) γ d := by
  have (x : Λ X.var γ) (n : ℕ) : move h (x ^ n) = move h x ^ n := map_pow (AlgHom.ofLinearMap _ (Weil.move_one h X) (move_mul h c)) x n
  simp [unitLineBundle, Λ.line, this, ← Finset.smul_sum, -map_sum, map_sum _ _ (Finset.range _), move_sum h c, mul_smul]

variable {X}

def Moves (x y : Λ (X ⊗ X).var γ) : Prop := (symmetry h c).half (toH γ x) = toH γ y

def form : Λ (X ⊗ X).var γ →ₗ[ℝ] Module.Dual ℝ (Λ (X ⊗ X).var γ) := ((q : ℝ) ^ X.dim)⁻¹ •
  ((LinearMap.mul ℝ _).compl₁₂ (toH γ).toLinearMap ((symmetry h c).half.restrictScalars ℝ ∘ₗ (toH γ).toLinearMap)).compr₂ (Complex.reLm ∘ₗ H.chi.restrictScalars ℝ)

omit mov in
theorem form_apply (x y : Λ (X ⊗ X).var γ) : form h c x y = ((q : ℝ) ^ X.dim)⁻¹ * (toH γ x * (symmetry h c).half (toH γ y)).chi.re := rfl

omit mov in
theorem form_one (y : Λ (X ⊗ X).var γ) : form h c 1 y = Λ.chi y := by
  have (x : (super γ).H (X ⊗ X)) : ((symmetry h c).half x).chi = ((q : ℝ) ^ X.dim : ℝ) * x.chi := by
    induction x using H.box_induction with
    | add _ _ a b => simp only [map_add, a, b, mul_add]
    | box a b => rw [Symmetry.half_box, ← H.box_tmul, ← H.box_tmul, H.chi_box, H.chi_box, Symmetry.chi_onH]; simp [mul_assoc]
  rw [form_apply, map_one, one_mul, this, chi_toH, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_cancel_left₀ (pow_pos h.pos _).ne']

section
omit mov
variable {h c} {x y : Λ (X ⊗ X).var γ} (m : Moves h c x y)
include m

theorem Moves.mul {a b} (k : Moves h c a b) : Moves h c (x * a) (y * b) := by rw [Moves, map_mul, Symmetry.half_mul, m, k, map_mul]
theorem Moves.sub {a b} (k : Moves h c a b) : Moves h c (x - a) (y - b) := by rw [Moves, map_sub, map_sub, m, k, map_sub]
theorem Moves.smul (r : ℝ) : Moves h c (r • x) (r • y) := by rw [Moves, map_smul, LinearMap.map_smul_of_tower, m, map_smul]
theorem Moves.form_eq (a) : form h c a x = Λ.chi (a * y) / q ^ X.dim := by rw [form_apply, m, ← map_mul, chi_toH, inv_mul_eq_div]; rfl
theorem Moves.form_mul (a b) : form h c (a * y) b = form h c a (x * b) := by rw [form_apply, form_apply, map_mul (toH γ), map_mul (toH γ), Symmetry.half_mul, m, mul_assoc]

end

omit mov in
theorem moves_box (a b : Λ X.var γ) : Moves h c (Λ.pull (fst X X).map a * Λ.pull (snd X X).map b) (Λ.pull (fst X X).map (move h a) * Λ.pull (snd X X).map b) := by
  simp only [Moves, map_mul, ← pull_toH, Symmetry.half_box, onH_toH]

theorem moves_jetClass : Moves h c (jetClass (X ⊗ X).var γ 1) (jetClass _ γ (Sum.elim (fun _ => q) 1)) := by
  convert moves_box h c (jetClass X.var γ 1) (jetClass X.var γ 1)
  exacts [(congrArg _ Sum.elim_one_one.symm).trans (jetClass_prod X.var X.var γ 1 1), (move_jetClass h X c).symm ▸ jetClass_prod X.var X.var γ _ 1]

theorem moves_beam_tensor (d) : Moves h c (unitLineBundle (X ⊗ X).var 1 γ d) (unitLineBundle _ (Sum.elim (fun _ => q) 1) γ d) := by
  have (s : X.S.ι → ℕ) : unitLineBundle (X ⊗ X).var (Sum.elim s 1) γ d = Λ.pull (fst X X).map (unitLineBundle _ s γ d) * Λ.pull (snd X X).map (unitLineBundle _ 1 γ d) :=
    (limCl_twist_beam _ _ γ d).unique (((limCl_twist_beam _ s γ d).pull _).mul ((limCl_twist_beam _ 1 γ d).pull _)) fun i => by
      simp only [ClassSpace.pull_twist, ClassSpace.pull_one, ← ClassSpace.twist_eq_mul, ClassSpace.twist_twist]
      exact congrArg (ClassSpace.twist · 1) (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [← Sum.elim_one_one, this, this, ← move_beam_one_eq h c]; exact moves_box ..

omit mov in
theorem half_curve (x : (super γ).H (X ⊗ E)) : (symmetry h c).half x = (symmetry h c).onH x := by
  let z := symmetry h c
  have fixed (b : (super γ).H E) : z.onH b = b := by
    have a (x) : z.act (X := E) x = x := complexifiedAct_eq_self h c (fun _ => rfl) x
    have k (x) : z.act (X := E ⊗ E) x = x := complexifiedAct_eq_self h c (X := E ⊗ E) (Sum.rec (fun _ => rfl) fun _ => rfl) x
    exact (H.expand _).symm.trans (.trans (by simp [Symmetry.odd_onH, a, k]) b.expand)
  have all (x : (super γ).H (X ⊗ E)) : z.half x = z.onH x := by
    induction x using H.box_induction with
    | add _ _ a b => simp [a, b]
    | box a b => rw [z.half_box, map_mul, z.onH_pull (f := fst X E) a (fun x => by simpa [z.act_one] using z.act_box x (1 : (super γ).A E)) (z.keeps_left X E),
        z.onH_pull (f := snd X E) b (fun x => by simpa [z.act_one] using z.act_box (1 : (super γ).A X) x) (z.keeps_right X E), fixed]
  exact all x

end GaussianVarieties.Fibre.Generic
