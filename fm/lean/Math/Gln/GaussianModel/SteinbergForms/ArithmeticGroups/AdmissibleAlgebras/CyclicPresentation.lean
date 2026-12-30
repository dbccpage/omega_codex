import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.CyclicAlgebras
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.ConjugatePrimes
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.Frobenius
import Gln.GaussianModel.SteinbergForms.Adic.Prime
import Gln.GaussianModel.SteinbergForms.Statement.Forms

noncomputable section
namespace SteinbergForms.Hasse
open NumberField TensorProduct Module
open GaussianFoundations.Ideles hiding ord

section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {n : ℕ} {v : Place F}

theorem _root_.SteinbergForms.Statement.Splitting.nonempty_algHom [NeZero n] (ι : Statement.Splitting n v D) (d : finrank F D = n ^ 2) :
    Nonempty (D →ₐ[F] Matrix (Fin n) (Fin n) (v.adicCompletion F)) := by
  let q : SteinbergRankThree.Statement.Adeles F D →+* v.adicCompletion F ⊗[F] D :=
    (Algebra.TensorProduct.map (⟨ev v, ev_algebraMap v⟩ : Adele F →ₐ[F] _) (.id F D)).toRingHom
  have s x : q (ι.emb (Matrix.scalar _ x)) = algebraMap _ _ x := by rw [ι.scalar]; exact congrArg (· ⊗ₜ[F] (1 : D)) (ev_adeleAt x)
  let a : Matrix (Fin n) (Fin n) (v.adicCompletion F) →ₐ[v.adicCompletion F] v.adicCompletion F ⊗[F] D :=
    { q.toNonUnitalRingHom.comp ι.emb with map_one' := s 1, commutes' := s }
  have e : finrank (v.adicCompletion F) (v.adicCompletion F ⊗[F] D) = n ^ 2 := finrank_baseChange.trans d
  have := finite_of_finrank_pos ((NeZero.pos _).trans_eq e.symm)
  have := nontrivial_of_finrank_pos ((NeZero.pos _).trans_eq e.symm)
  have i := a.toRingHom.injective
  let b := AlgEquiv.ofBijective a ⟨i, (a.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [e]; simp [finrank_matrix, sq])).1 i⟩
  exact ⟨(b.symm.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight⟩

theorem nonempty_splitting (ρ : Matrix (Fin n) (Fin n) (v.adicCompletion F) →ₐ[v.adicCompletion F] v.adicCompletion F ⊗[F] D) :
    Nonempty (Statement.Splitting n v D) := by
  have ext {x y : Adele F} (a : arch x = arch y) (b : ev v x = ev v y) (c : ∀ w ≠ v, ev w x = ev w y) : x = y :=
    Adele.ext a fun w => (eq_or_ne w v).elim (· ▸ b) (c w)
  have mul (z x) : adeleAt v (ev v z * x) = z * adeleAt v x := by apply ext <;> simp +contextual [ev_adeleAt_ne]
  let l : v.adicCompletion F →ₗ[F] Adele F := ⟨⟨adeleAt v, fun _ _ => by apply ext <;> simp +contextual [ev_adeleAt_ne]⟩,
    fun a x => by simp only [Algebra.smul_def, ← mul, ev_algebraMap, RingHom.id_apply]⟩
  have m (x y : v.adicCompletion F ⊗[F] D) : l.rTensor D (x * y) = l.rTensor D x * l.rTensor D y := by
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => simp only [add_mul, map_add, a, b]
    | tmul => induction y using TensorProduct.inductionOn with
      | add _ _ a b => simp only [mul_add, map_add, a, b]
      | tmul => simp [l, ← mul]
  exact ⟨.comp (β := v.adicCompletion F ⊗[F] D) ⟨⟨l.rTensor D, m⟩, (l.rTensor D).map_zero, (l.rTensor D).map_add⟩ ρ.toNonUnitalRingHom,
    fun x => congrArg (l.rTensor D) (ρ.commutes x)⟩

variable [IsCMField F]

variable (F) in
def bar : Gal(F/ℚ) := (IsCMField.complexConj F).restrictScalars ℚ

@[simp] theorem bar_mul_bar : bar F * bar F = 1 := AlgEquiv.ext (IsCMField.complexConj_apply_apply F)

@[simp] theorem bar_bar : bar F • bar F • v = v := by simp [smul_smul]

theorem bar_ne_one : bar F ≠ 1 := fun e => IsCMField.complexConj_ne_one F (AlgEquiv.ext fun x => congr($e x))

theorem ord_bar (a : F) : ord v (bar F a) = ord (bar F • v) a := by rw [← ord_smul (a := a) (bar F), bar_bar]

@[reducible] def InertField.base [IsAbelianGalois ℚ F] {p m : ℕ} [Fact p.Prime] (I : InertField F p (m + 1)) (l : 2 ≤ m)
    (i : ∃ (x : F) (d : ℕ), d ≠ 0 ∧ x ^ 2 = -d) (h : (p : 𝓞 F) ∈ v.asIdeal) : Base :=
  have e : ∃ e : F →+* ℚ_[p], ∀ a, ‖e a‖ = ‖algebraMap F (v.adicCompletion F) a‖ :=
    have ⟨ψ, k⟩ := I.isFrobenius.exists_equiv h
    ⟨ψ.symm.toRingHom.comp (algebraMap F _), fun _ => (k _).symm.trans (congrArg _ (ψ.apply_symm_apply _))⟩
  { three := atPrime p, m, two_le_m := l, F, M := I.M, finrank_M := I.generates.1, frob := I.frob, orderOf_frob := I.generates.2
    frob_spec := I.isFrobenius, imag := i.choose, imag_sq := i.choose_spec, lam := ![v, bar F • v]
    lam_injective := injective_pair_iff_ne.2 (I.isFrobenius.smul_ne h bar_ne_one).symm
    embL := ![e.choose, e.choose.comp (bar F).toRingHom], embL_conj _ := rfl
    norm_embL := Fin.forall_fin_two.2 ⟨e.choose_spec, fun a => (e.choose_spec _).trans (by
      have := Hasse.norm_smul (v := bar F • v) (a := a) (bar F); rwa [bar_bar] at this)⟩ }

end

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] {a : F}

@[reducible] def Pres.cyclic (P : Pres frob n a B) (z : a ≠ 0) (d : finrank F B = n ^ 2)
    (h : ∀ v, IsNormAt M v a ∨ (ℓ : 𝓞 F) ∈ v.asIdeal ∧ (ord v a = -1 ∨ ord v a = 1)) : Cyclic B :=
  have b := P.bijective generates z d
  have e := P.exists_lift (.matrix generates.pow_eq a) generates.pos b
  { central := P.isCentral generates z b, finrank_eq := d, ofM := P.ι, gen := P.j, param := a, param_ne_zero := z, gen_mul := P.j_mul, gen_pow := P.j_pow
    matM := e.choose, matM_ofM := e.choose_spec.1, matM_gen := congrFun₂ e.choose_spec.2
    split_or v := (h v).imp (P.nonempty_matrices generates z d) fun ⟨m, k⟩ => ⟨m, k.imp (isFrobenius.norm_eq_iff m).1.2 (isFrobenius.norm_eq_iff m).2.2⟩ }

theorem exists_cyclic (h : ∀ v, IsNormAt M v a ∨ (ℓ : 𝓞 F) ∈ v.asIdeal ∧ (ord v a = -1 ∨ ord v a = 1)) {v : Place F} (m : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (o : ord v a = 1) : ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra F B) (_ : Cyclic B), Cyclic.param B = a := by
  have z : a ≠ 0 := by rintro rfl; simp at o
  obtain ⟨B, _, _, d, ⟨P⟩⟩ := generates.exists_algebra z fun x d e => Int.natCast_dvd_natCast.1 <| by
    simpa only [e, ord_pow, o, mul_one] using (isFrobenius.isNormAt_iff m generates).1 (.norm x)
  exact ⟨B, _, _, P.cyclic z d h, rfl⟩

end SteinbergForms.Hasse
