import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.HomomorphismDivision
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module Function Filter
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {p : ℕ}
  {A : Torus V ι} {B : Torus W ι} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {H : Matrix ι ι ℂ}

theorem pullSys_smul {T T' σ : Type} (φ : T → T') (ψ : Germ σ κ R) (u : T' → MvPowerSeries κ R) (S) :
    pullSys φ ψ (u • S) = pullJets φ ψ u • pullSys φ ψ S := by
  rw [← Submodule.span_singleton_mul, pullSys_mul, pullSys, Submodule.map_span, Set.image_singleton, Submodule.span_singleton_mul]; rfl

@[simps] def Scheme.transport (X : Scheme A Λ p R) (e : tame Λ' p ≃+ tame Λ p) (c : Matrix ι ι ℂ ≃+ Matrix ι ι ℂ)
    (a : ∀ {H}, B.Ample Λ' H ↔ A.Ample Λ (c H)) (v : ∀ {H}, B.Ample Λ' H → A.vol Λ (c H) = B.vol Λ' H) : Scheme B Λ' p R :=
  have inj : Injective (pullJets e (.id : Germ ι ι R)).toLinearMap := fun f g h => funext (e.surjective.forall.2 fun a => by simpa using congrFun h a)
  { Θ H := pullSys e .id (X.Θ (c H))
    law := X.law
    mul_le h k := by rw [← pullSys_mul, map_add]; exact Submodule.map_mono (X.mul_le (a.1 h) (a.1 k))
    le_mul H h := (X.le_mul _ fun i => a.1 (h i)).imp fun _ l k i z => by
      simpa only [← pullSys_mul, map_add, map_sum, map_nsmul] using Submodule.map_mono (l k i z)
    exists_basis h := let ⟨r, b, x, w, d⟩ := X.exists_basis (a.1 h)
      ⟨r, b.map (Submodule.equivMapOfInjective _ inj _), e.symm ∘ x, w.trans (v h), by simpa⟩
    exists_unit h := Below.one_iff.1 ((X.one_below (a.1 h)).one_pull _ _)
    separates h x y z := let ⟨_, m, k⟩ := X.separates (a.1 h) _ _ (e.injective.ne z); ⟨_, Submodule.mem_map_of_mem m, by simpa using k⟩
    exists_coords h x i := let ⟨_, m, k⟩ := X.exists_coords (a.1 h) (e x) i; ⟨_, Submodule.mem_map_of_mem m, by simpa using k⟩
    exists_retraction {H} h := (X.exists_retraction (a.1 h)).imp fun _ l k z x => by
      obtain ⟨ρ, r⟩ := l k z (e x)
      rw [map_nsmul c]
      refine ⟨(Submodule.equivMapOfInjective _ inj _).toLinearMap ∘ₗ ρ, (Submodule.equivMapOfInjective _ inj _).surjective.forall.2 fun f => ?_⟩
      simp only [Submodule.coe_equivMapOfInjective_apply, AlgHom.toLinearMap_apply, pullJets_apply, Germ.id_pull, LinearMap.comp_apply, r]; rfl
    square h := by
      obtain ⟨u, i, l⟩ := X.square (a.1 h)
      refine ⟨_, i.map (pullJets (Prod.map e e) .id), ?_⟩
      have : pullSys (Prod.map e e) .id _ ≤ pullSys _ _ _ := Submodule.map_mono l
      simpa only [pullSys_smul, pullSys_mul, pullSys_pullSys, Germ.comp_id, Germ.id_comp, map_add, map_sub, map_nsmul, Prod.map_fst, Prod.map_snd] using this
    pull_mul h k z := by
      obtain ⟨u, i, l, G, g, m⟩ := X.pull_mul (a.1 h) k z
      obtain ⟨G, rfl⟩ := c.surjective G
      have l : pullSys e .id _ ≤ pullSys _ _ _ := Submodule.map_mono l
      have m : pullSys e .id _ ≤ pullSys _ _ _ := Submodule.map_mono m
      simp only [pullSys_smul, pullSys_mul, pullSys_pullSys, Germ.comp_id, Germ.id_comp, map_add, map_nsmul] at l m ⊢
      exact ⟨_, i.map _, l, G, a.2 g, m⟩ }

theorem exists_pow_le_mul {J : Type*} [CommRing J] [Algebra R J] {S T : Submodule R J} {q : ℕ} (g : S.FG) (h : ∀ f ∈ S, f ^ q ∈ T) :
    ∃ N, S ^ (N + q) ≤ T * S ^ N := by
  refine Submodule.fg_induction (motive := fun U _ => U ≤ S → ∃ N, U ^ (N + q) ≤ T * S ^ N) (fun f l => ⟨0, ?_⟩) (fun U W _ _ a b l => ?_) S g le_rfl
  · simpa [Submodule.span_pow] using h f (l (Submodule.mem_span_singleton_self f))
  obtain ⟨u, w⟩ := sup_le_iff.1 l
  obtain ⟨M, a⟩ := a u; obtain ⟨N, b⟩ := b w
  have k {U W : Submodule R J} {L i j} (u : U ≤ S) (w : W ≤ S) (a : U ^ (L + q) ≤ T * S ^ L) (l : L + q ≤ i) (e : i + j = M + N + q + q) :
      U ^ i * W ^ j ≤ T * S ^ (M + N + q) := by
    obtain ⟨i, rfl⟩ := exists_add_of_le l
    rw [show M + N + q = L + i + j by omega, pow_add U, pow_add S, pow_add S, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' a (pow_le_pow_left' u _)) (pow_le_pow_left' w _)
  refine ⟨M + N + q, ?_⟩
  rw [← Submodule.add_eq_sup, (Commute.all U W).add_pow']
  refine Finset.sum_induction _ (· ≤ _) (fun _ _ => sup_le) bot_le fun x m => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.1 m
  rw [nsmul_eq_self (Nat.choose_pos (by omega)).ne']
  obtain l | l := le_total (M + q) x.1
  exacts [k u w a l e, mul_comm (W ^ _) _ ▸ k w u b (by omega) (by omega)]

variable {P : QPlace} {σ : Qbar →+* Qbar} {k : ℕ}

theorem QPlace.Frobenius.pow_pull (h : P.Frobenius k σ) (n) (f : MvPowerSeries ι P.ring) :
    (Germ.pow (P.p ^ k)).pull ((f.map (h.restrict n)).map P.res) = f.map P.res ^ P.p ^ k := by
  rw [← map_iterateFrobenius_expand P.p P.prime.ne_zero, map_expand, Germ.pow_pull]
  congr 1; ext; simp only [coeff_map]; exact h.res_restrict ..

theorem QPlace.Frobenius.pow_comp (h : P.Frobenius k σ) (n) (ψ : Germ ι κ P.ring) :
    (Germ.pow (P.p ^ k)).comp (ψ.map P.res) = ((ψ.map (h.restrict n)).map P.res).comp (.pow (P.p ^ k)) := by
  ext1; simp only [Germ.comp_apply, Germ.map_apply, h.pow_pull, Germ.pow_apply, map_pow, Germ.pull_X]

namespace Torus.Conjugate
variable (c : A.Conjugate Λ σ B Λ')

def tame (p : ℕ) : tame Λ p ≃+ tame Λ' p where
  __ := c.addr.toEquiv.subtypeEquiv fun a => exists_congr fun k => and_congr_right' (by rw [← c.addr.map_eq_zero_iff, map_nsmul]; rfl)
  map_add' _ _ := Subtype.ext (map_add c.addr ..)

@[simp] theorem coe_tame (a) : (c.tame p a).1 = c.addr a := rfl

end Torus.Conjugate

namespace Model
variable (X : Model A Λ P) (c : A.Conjugate Λ σ B Λ') (f : P.Frobenius k σ) (n : ∀ x ∈ P.K, σ x ∈ P.K)

structure IsConj (Y : Model B Λ' P) : Prop where
  log : Y.log = X.log.map σ
  law : Y.law = X.law.map (f.restrict n)
  Θ_eq (H : Matrix ι ι ℂ) : Y.Θ (c.cls H) = pullSys (c.tame P.p).symm .id (mapSys (f.restrict n) (X.Θ H))

theorem exists_conj : ∃ Y, X.IsConj c f n Y := by
  classical
  obtain ⟨j, e, e'⟩ : ∃ j : Matrix ι ι ℂ ≃+ Matrix ι ι ℂ, (∀ H, c.cls (j H) = H) ∧ ∀ H, j (c.cls H) = H :=
    let j := AddEquiv.ofBijective c.cls c.bijective; ⟨j.symm, j.apply_symm_apply, j.symm_apply_apply⟩
  have a {H} : B.Ample Λ' H ↔ A.Ample Λ (j H) := ⟨fun h => c.of_ample (by rwa [e]), fun h => e H ▸ c.ample h⟩
  have field {F : MvPowerSeries ι Qbar} (h : OverNumberField F) (x : Qbar) : OverNumberField (x • F.map σ) := let ⟨s, h⟩ := h
    ⟨insert x (s.image σ), fun d => mul_mem (Subfield.subset_closure (by simp)) (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert ..)) <| by
      rw [Finset.coe_image, ← RingHom.map_field_closure]; exact ⟨_, h d, rfl⟩)⟩
  choose r t using fun b => (c.addr.surjective.comp Λ.mkQ_surjective) (Λ'.mkQ b)
  have s {b} (h : Λ'.mkQ b ∈ tame Λ' P.p) : ((c.tame P.p).symm ⟨_, h⟩).1 = Λ.mkQ (r b) := c.addr.symm_apply_eq.2 (t b).symm
  refine ⟨{ toScheme := (X.map (f.restrict n)).transport (c.tame P.p).symm j a fun h => by rw [← c.vol_eq (a.1 h), e]
            log := X.log.map σ
            isUnit_jacobian := by rw [Germ.jacobian_map]; exact X.isUnit_jacobian.map σ.mapMatrix
            log_add i := by have := congrArg (MvPowerSeries.map σ) (X.log_add i); simp only [map_add, Germ.map_pull, Germ.map_proj] at this; exact this
            log_field i := by simpa using field (X.log_field i) 1
            triv_field H b := by
              split; exacts [field (X.triv_field ..) _, ⟨∅, fun d => by rw [coeff_one]; split <;> simp⟩]
            triv H b := if B.Ample Λ' H ∧ Λ'.mkQ b ∈ tame Λ' P.p then (c.const (j H) (r b) b)⁻¹ • (X.triv (j H) (r b)).map σ else 1
            triv_add h k := funext fun b => ?_, triv_unit H b := ?_, exists_generic {H} h := ?_ }, rfl, rfl, fun H => by simp only [Scheme.transport_Θ, e']; rfl⟩
  · by_cases m : Λ'.mkQ b ∈ tame Λ' P.p <;>
      simp [-Submodule.mkQ_apply, m, h, k, h.add k, c.const_add (a.1 h) (a.1 k), X.triv_add (a.1 h) (a.1 k), smul_smul]
  · split_ifs with h
    swap; · exact ⟨1, by simp⟩
    obtain ⟨u, v⟩ := X.triv_unit (j H) (r b)
    obtain ⟨k, o, m⟩ := Tame.mem_iff.1 (s h.2 ▸ Subtype.prop _)
    have z : (c.const (j H) (r b) b)⁻¹ ^ k = 1 := by rw [inv_pow, c.const_tame (a.1 h.1) _ b k m, inv_one]
    exact ⟨.ofPowEqOne ⟨_, P.mem_ring_of_pow o z⟩ k (Subtype.ext z) (Tame.pos_of_coprime o).ne' * u.map (f.restrict n).toMonoidHom, by simp [v]⟩
  · rintro _ ⟨g, m, rfl⟩
    simp only [AlgHom.toLinearMap_apply, pullJets_apply, Germ.id_pull]
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨g, m, rfl⟩ := m
      obtain ⟨F, m, x⟩ := X.exists_generic (a.1 h) g m
      obtain ⟨G, m, y⟩ := c.exists_section (a.1 h) F m
      refine ⟨G, e H ▸ m, fun b k => ?_⟩
      obtain ⟨l, w, z⟩ := c.const_pow (j H) (r b) b
      rw [ite_eq_left ⟨h, k⟩, y _ _ (t b), map_smul, smul_mul_smul_comm, inv_mul_cancel₀ (IsUnit.of_pow_eq_one z w.ne').ne_zero, one_smul,
        ← Germ.map_pull, ← map_mul, ← x _ (s k ▸ Subtype.prop _)]
      simp only [← s k]; rfl
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ x y =>
      obtain ⟨F, a, x⟩ := x; obtain ⟨G, b, y⟩ := y
      exact ⟨F + G, add_mem a b, fun b k => by simp only [Pi.add_apply, map_add, x b k, y b k, mul_add]⟩
    | smul c _ _ x =>
      obtain ⟨F, a, x⟩ := x
      exact ⟨c.1 • F, Submodule.smul_mem _ _ a, fun b k => by rw [Pi.smul_apply c.1, map_smul, mul_smul_comm, ← x b k]; rfl⟩

variable {X c f n} [A.HasCM] [Λ.IsLattice ℚ]

theorem IsConj.exists_hom {Y} (h : X.IsConj c f n Y) : ∃ φ : X.fibre.Hom Y.fibre, φ.addr = c.tame P.p ∧ φ.germ = .pow (P.p ^ k) ∧
    φ.Full ((P.p ^ k) ^ Fintype.card ι) ∧ ∀ H, A.Ample Λ H → φ.Pulls (c.cls H) (P.p ^ k • H) := by
  have z := pow_pos P.prime.pos k
  have e (H) : pullSys (c.tame P.p) (.pow (P.p ^ k)) (Y.fibre.Θ (c.cls H)) = .span P.Res ((fun g => mapJets P.res g ^ P.p ^ k) '' X.Θ H) := by
    rw [Scheme.map_Θ, h.Θ_eq, mapSys_pull, pullSys_pullSys, mapSys.eq_1 (f.restrict n), mapSys_span, pullSys, Submodule.map_span, Set.image_image, Set.image_image]
    congr 2; funext g a
    simp only [AlgHom.toLinearMap_apply, pullJets_apply, AddEquiv.symm_apply_apply, Germ.map_proj, Germ.id_comp, mapJets_apply, f.pow_pull, Pi.pow_apply]
  have l {H} (a : A.Ample Λ H) := (e H).trans_le (c := X.fibre.Θ (P.p ^ k • H)) <| Submodule.span_le.2 <| by
    rintro _ ⟨g, m, rfl⟩; exact X.fibre.pow_le a z (Submodule.pow_mem_pow _ (mem_mapSys _ m) _)
  let φ : X.fibre.Hom Y.fibre := ⟨c.tame P.p, .pow (P.p ^ k), by
    simp only [Law.IsHom, Scheme.map_law, h.law, Law.map_add, f.pow_comp n, Law.sum]; congr 1; ext1 i; cases i <;> simp, fun {H} a => by
    obtain ⟨H, rfl⟩ := c.bijective.2 H; exact ⟨_, (c.of_ample a).nsmul z, .of_le (l (c.of_ample a))⟩⟩
  obtain ⟨G, g⟩ := A.exists_ample Λ
  have o : φ.addr.ker = ⊥ := (AddMonoidHom.ker_eq_bot_iff _).2 (c.tame P.p).injective
  have : Finite φ.addr.ker := by rw [o]; infer_instance
  have d := φ.degree rfl (Germ.isFinite_pow _) (c.tame P.p).surjective
  rw [o, AddSubgroup.card_bot, one_mul, Germ.length_pow] at d
  refine ⟨φ, rfl, rfl, ⟨rfl, d, (c.tame P.p).surjective, ⟨P.p ^ k, inferInstance, .id, Germ.comp_id _⟩, _, _, c.ample g, g.nsmul z, ?_, fun j w => ⟨1, isUnit_one, ?_⟩⟩,
    fun H a => ⟨1, isUnit_one, ?_⟩⟩
  · rw [Torus.vol_nsmul, c.vol_eq g]; simp
  · rw [one_smul, ← map_nsmul, smul_comm]; exact l (g.nsmul w)
  rw [one_smul]
  obtain ⟨N, b⟩ := exists_pow_le_mul (T := φ.sys (c.cls H)) (q := P.p ^ k) (Module.Finite.iff_fg.1 (X.fibre.finite_Θ a)) fun g m => (e H).ge <| by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨g, m, rfl⟩ := m; exact Submodule.subset_span ⟨g, m, rfl⟩
    | zero => rw [zero_pow z.ne']; exact zero_mem _
    | add x y _ _ a b =>
      have := charP_of_injective_algebraMap' P.Res (A := tame Λ P.p → MvPowerSeries ι P.Res) P.p
      rw [add_pow_char_pow]; exact add_mem a b
    | smul _ _ _ a => rw [smul_pow]; exact Submodule.smul_mem _ _ a
  obtain ⟨j, w, m⟩ := X.fibre.exists_le_pow a
  have g := a.nsmul (Nat.add_pos_left w N)
  refine ⟨fun _ => l a, _, g, (a.nsmul z).add g, ((mul_le_mul' (l a) le_rfl).trans (X.fibre.mul_le (a.nsmul z) g)).antisymm ?_⟩
  rw [← add_nsmul, add_comm, add_assoc]
  refine (m _).trans ((mul_le_mul' le_rfl b).trans ((mul_left_comm ..).trans_le (mul_le_mul' le_rfl ?_)))
  obtain rfl | y := N.eq_zero_or_pos
  · simp
  · rw [add_nsmul]; exact (mul_le_mul' le_rfl (X.fibre.pow_le a y)).trans (X.fibre.mul_le (a.nsmul w) (a.nsmul y))

end Model
end SteinbergForms.Abelian
