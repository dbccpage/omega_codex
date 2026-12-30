import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Basic
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Matrix
noncomputable section
namespace SteinbergRankThree.Isogeny.Scalars
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub
variable {K : Lin} [Ranked K] {ι α : Type} [Finite ι] [Fintype α] [Nonempty α]

theorem exists_rat (h : ∀ (n : ℕ) (v : K.M), n ≠ 0 → n • v = 0 → v = 0) :
    ∃ q : ℚ →+* Op K, ∀ (ι : Type) [Finite ι] (X : K.Sub ι) r, ∀ x ∈ X, (fun i => q r (x i)) ∈ X := by
  have inj (n : ℤ) (v : K.M) (z : n ≠ 0) (e : n • v = 0) : v = 0 := h n.natAbs v (by simpa) (natAbs_nsmul_eq_zero.2 e)
  have div (ι : Type) [Finite ι] (X : K.Sub ι) (n : ℤ) (z : n ≠ 0) (x) (m : x ∈ X) : ∃ y ∈ X, (fun i => n • y i) = x := by
    have : X.map (.of fun x i => n • x i) = X := eq_of_le_of_rk_le
      (map_le_iff.2 fun x m => by rw [mem_comap, Mat.of_app]; exact zsmul_mem m n)
      (rk_map_eq fun x _ e => funext fun i => inj n _ z (by simpa using congrFun e i)).ge
    simpa using this.ge m
  have u (n : nonZeroDivisors ℤ) : IsUnit (Int.castRingHom (Subring.center (Op K)) n) := by
    have z := nonZeroDivisors.coe_ne_zero n
    obtain ⟨u, e⟩ : IsUnit ((n : ℤ) : Op K) := Op.isUnit_iff_bijective.2
      ⟨(injective_iff_map_eq_zero _).2 fun v e => inj n v z (by simpa using e), fun v =>
        let ⟨y, _, e⟩ := div Unit ⊤ n z (fun _ => v) trivial; ⟨y (), by simpa using congrFun e ()⟩⟩
    exact .of_mul_eq_one ⟨_, Set.units_inv_mem_center (a := u) (e ▸ Set.intCast_mem_center _ _)⟩ (Subtype.ext (by simp [← e]))
  refine ⟨(Subring.subtype _).comp (IsLocalization.lift (S := ℚ) u), ?_⟩
  generalize (Subring.subtype _).comp (IsLocalization.lift (S := ℚ) u) = q
  intro ι _ X r x m
  obtain ⟨y, k, rfl⟩ := div ι X r.den (by simp) x m
  have e (v) : q r ((r.den : ℤ) • v) = r.num • v := by
    rw [← Op.intCast_apply, ← Op.intCast_apply, ← Op.mul_apply, ← map_intCast q, ← map_mul]; simp
  simp only [e]; exact zsmul_mem k r.num

variable (K α) in
def whole : Subquot K α := ⟨⊥, ⊤, bot_lt_iff_ne_bot.2 fun e => by simpa using rk_eq_zero.2 e⟩

theorem right_top : (whole K α).top.right ι = ⊤ := by ext; simp [whole]
theorem right_bot : (whole K α).bot.right ι = ⊥ := by ext; simp [whole, funext_iff]

def coords : (whole K α).lin.M ≃+ (α → K.M) := .symm <| .ofBijective
  (AddMonoidHom.mk' (fun v => (whole K α).cls (fun _ : Unit => ⟨v, trivial⟩) ()) fun _ _ => rfl)
  ⟨(injective_iff_map_eq_zero _).2 fun v e => mem_right.1 (((whole K α).cls_eq_zero (t := fun _ : Unit => ⟨v, trivial⟩)).1 (funext fun _ => e)) (),
    fun v => let ⟨t, e⟩ := (whole K α).cls_surjective fun _ : Unit => v; ⟨t (), congrFun e ()⟩⟩

theorem mem_induce {X : K.Sub (ι × α)} {y} : y ∈ (whole K α).induce X ↔ (fun p => coords (y p.1) p.2) ∈ X := by
  obtain ⟨t, rfl⟩ := (whole K α).cls_surjective y
  have (i : ι) : coords ((whole K α).cls t i) = (t i).1 := coords.apply_symm_apply (t i).1
  simp only [Subquot.cls_mem_induce, right_bot, sup_bot_eq, this]; rfl

theorem mem_lax {X : K.Sub ι} {y} : y ∈ (whole K α).lax X ↔ ∀ a, (fun i => coords (y i) a) ∈ X := by
  simp [Subquot.lax_apply, mem_induce]

theorem coords_app {ι κ : Type} (f : Mat ι κ) (y : ι → (whole K α).lin.M) (a) :
    (fun k => coords (f.app y k) a) = f.app fun i => coords (y i) a :=
  funext fun k => (f.app_natural ((Pi.evalAddMonoidHom _ a).comp coords.toAddMonoidHom) y k).symm

variable (K α) in
def wholeEmb : Emb K (whole K α).lin where
  toLax := (whole K α).lax
  map_map f X := by
    refine le_antisymm (fun y m => ?_) (Lax.map_le ..)
    choose x m e using fun a => mem_map.1 (mem_lax.1 m a)
    refine mem_map.2 ⟨fun i => coords.symm (x · i), mem_lax.2 (by simpa using m), funext fun k => coords.injective (funext fun a => ?_)⟩
    rw [congrFun (coords_app f _ a) k]; simpa using congrFun (e a) k
  map_comap f X := by ext; simp [mem_lax, coords_app]
  rk_eq X := by
    have := (whole K α).rk_induce (X.left α)
    rw [right_top, right_bot, show (whole K α).size = Nat.card α by simp [Subquot.size, whole]] at this
    simpa [Subquot.lax_apply] using this

theorem exists_matrixHom [DecidableEq α] :
    ∃ ρ : Matrix α α (Op K) →+* Op (whole K α).lin, ∀ A v a, coords (ρ A v) a = ∑ b, A a b (coords v b) := by
  have (A : Matrix α α (Op K)) : ∃ x : Op (whole K α).lin, ∀ v a, coords (x v) a = ∑ b, A a b (coords v b) := by
    let f : (whole K α).lin.M →+ (whole K α).lin.M := .mk' (fun v => coords.symm fun a => ∑ b, A a b (coords v b)) fun _ _ =>
      coords.injective (by ext; simp [Finset.sum_add_distrib])
    have e (v a) : coords (f v) a = ∑ b, A a b (coords v b) := by simp [f]
    refine ⟨⟨f, (whole K α).induce (Op.null fun a p => Sum.elim (fun _ => A a p.2) (fun _ => if a = p.2 then -1 else 0) p.1), fun v w => ?_⟩, e⟩
    change _ ↔ (fun i => f (v i)) = w
    rw [unit_fun_eq, ← coords.injective.eq_iff, funext_iff]
    simp [Lin.Sub.Rel, mem_induce, Fintype.sum_prod_type, e, DFunLike.ite_apply, add_neg_eq_zero]
  choose ρ e using this
  have ext {x y : Op (whole K α).lin} (h : ∀ v a, coords (x v) a = coords (y v) a) : x = y := Op.ext fun v => coords.injective (funext (h v))
  exact ⟨.mk' ⟨⟨ρ, ext (by simp [e, Matrix.one_apply, DFunLike.ite_apply])⟩,
    fun A B => ext fun v a => by simpa [e, Matrix.mul_apply] using Finset.sum_comm⟩ fun A B => ext (by simp [e, Finset.sum_add_distrib]), e⟩
