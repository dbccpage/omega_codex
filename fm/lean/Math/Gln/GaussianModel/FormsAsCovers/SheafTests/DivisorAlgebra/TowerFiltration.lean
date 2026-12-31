import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ApproximateSolutions
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeVertices
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ReesAlgebra

noncomputable section
namespace FormsAsCovers.Tests.Tower
open Grand Grand.Variety Finset Sec
open RamanujanBound (Koszul.d Koszul.coef Koszul.d_eq_sum Koszul.contract Koszul.d_contract)
variable {K P : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ} {T : Tower K d P} {D U V : P → ℝ} {L Q R : T.Deg} {s : T.Ring}

variable (T) in
def space : Space P where
  Convex := {
    carrier := {D | ∃ Q, T.Near D Q}
    zero_mem' := ⟨0, T.zero⟩
    add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, T.add h k⟩
    smul_mem' := fun c _ ⟨_, h⟩ => T.smul h c.2 }
  sup_mem := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, T.sup h k⟩

instance : Module (Subring.center T.Ring) T.Ring := (Subring.center T.Ring).toSubsemiring.module
instance : SMul (Subring.center T.Ring) T.Ring := (inferInstance : Module (Subring.center T.Ring) T.Ring).toSMul

def scalar (x : ∀ n, Cen (T.X n)) : Subring.center T.Ring := ⟨(x ·), Subring.mem_center_iff.2 fun s => funext fun n => Subring.mem_center_iff.1 (x n).2 (s n)⟩

theorem exists_boundary {A σ : Type} [_root_.Ring A] [LinearOrder σ] [Fintype σ] {x : σ → Subring.center A} (h : ∃ b : σ → A, ∑ i, x i * b i = 1) {c : Finset σ → A}
    (z : Koszul.d x c = 0) : ∃ b, Koszul.d x b = c := by
  obtain ⟨b, e⟩ := h
  refine ⟨∑ i, AddMonoidHom.mulRight (b i) ∘ Koszul.contract i c, funext fun S => ?_⟩
  have k i : Koszul.d x (Koszul.contract i c) S = c S * x i := by
    simpa [z, Koszul.contract, Subring.smul_def, Subring.mem_center_iff.1 (x i).2] using Koszul.d_contract x i c S
  have m i := map_koszul (AddMonoidHom.mulRight (b i)) (x := x) (y := x) fun _ _ => smul_mul_assoc ..
  simp only [map_sum, Finset.sum_apply, ← m, k]
  simp [mul_assoc, ← mul_sum, e]

theorem koszul_smul {A M σ : Type} [_root_.Ring A] [AddCommGroup M] [Module A M] [LinearOrder σ] {x : σ → Subring.center A} {c : Finset σ → A} (z : Koszul.d x c = 0)
    (ξ : M) (S) : Koszul.d x (c · • ξ) S = 0 :=
  (map_koszul (M := A) (M' := M) (.mk' (· • ξ) fun a b => add_smul a b ξ) (x := x) (y := x) (fun i s => by exact mul_smul (x i).1 s ξ) c S).symm.trans (by simp [z])

theorem mem_solvable {E : Type} [AddCommGroup E] [Module ℚ E] {X : Variety K E d} {L Q x} (h : IsParams X L x) (q : IsPolytope Q) {c : _ → X.Lim} (z : Koszul.d x c = 0)
    {D : Finset (Fin (d + 1)) → Val E → ℝ} (e : ∀ S, D S = Q + (0 + #S) • L) {ξ} (m : ∀ S, c S • ξ ∈ X.Γ (D S)) : ξ ∈ solvable (fun S W => (Koszul.coef x S W).1) c D := by
  obtain rfl := funext e
  obtain ⟨η, k, w⟩ := h.exact q 0 le_rfl (c · • ξ) m (koszul_smul z ξ)
  exact ⟨η, k, fun S => (Koszul.d_eq_sum x η S).symm.trans (sub_eq_zero.1 (w S)).symm⟩

theorem koszul {x : ∀ n, Fin (d + 1) → Cen (T.X n)} (h : ∀ n, IsParams (T.X n) (L n) (x n)) (l : T.Near U L) (q : T.Near D Q) {c : Finset (Fin (d + 1)) → T.Ring}
    (m : ∀ S, c S ∈ T.sec (D + #S • U)) (z : Koszul.d (fun i => scalar (x · i)) c = 0) :
    ∃ b : _ → T.Ring, (∀ S, b S ∈ T.sec (D + #S • U)) ∧ Koszul.d (fun i => scalar (x · i)) b = c := by
  have near (S : Finset (Fin (d + 1))) := T.add q (near_nsmul l #S)
  have ev n (c : _ → T.Ring) S : Koszul.d (fun i => scalar (x · i)) c S n = Koszul.d (x n) (c · n) S :=
    map_koszul (Pi.evalAddMonoidHom (fun n => (T.X n).Lim) n) (fun _ _ => rfl) c S
  have zn n : Koszul.d (x n) (c · n) = 0 := funext fun S => (ev n c S).symm.trans congr($z S n)
  have eq (b : _ → T.Ring) S : ∑ W, (fun n => (Koszul.coef (x n) S W).1) * b W = Koszul.d (fun i => scalar (x · i)) b S := funext fun n => by
    rw [ev, Koszul.d_eq_sum, Finset.sum_apply]; rfl
  refine (solve (g := fun S W n => (Koszul.coef (x n) S W).1) (a := c) (fun V R r => ?_) near ?_).imp fun b h => ⟨h.1, funext fun S => (eq b S).symm.trans (h.2 S)⟩
  · refine (Almost.iInf fun S => ((mem_sec (near S)).1 (m S) r).comap).right fun n ξ k => ?_
    exact mem_solvable (h n) (T.polytope (T.add q r) n) (zn n) (fun _ => by simp only [Pi.add_apply, Pi.smul_apply]; module)
      fun S => Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 k S)
  · choose b e using fun n => exists_boundary ((h n).exists_one (T.polytope l n)) (zn n)
    exact ⟨fun S => (b · S), fun S => (eq _ S).trans (funext fun n => (ev ..).trans (congrFun (e n) S))⟩

theorem split {t : T.Ring} (l : T.Near U L) (q : T.Near V Q) (h : ∀ ⦃D R⦄, T.Near D R → T.Almost (fun n => ((T.X n).Γ (R n)).map ((T.X n).act (s n)))
    fun n => (T.X n).Γ (L n + R n) ⊔ ((T.X n).Γ (Q n + R n)).map ((T.X n).act (t n))) : ∃ a ∈ T.sec U, ∃ b ∈ T.sec V, a + t * b = s := by
  refine (solve (g := fun _ : Unit => ![1, t]) (a := fun _ => s) (D := ![U, V]) (Q := ![L, Q]) (fun _ R r => (h r).comap.right fun n ξ k => ?_)
    (Fin.forall_fin_two.2 ⟨l, q⟩) ⟨![s, 0], by simp⟩).elim fun b h => ⟨_, h.1 0, _, h.1 1, by simpa using h.2 ()⟩
  obtain ⟨a, p, _, ⟨b, q, rfl⟩, e⟩ := Submodule.mem_sup.1 k
  exact ⟨![a, b], Fin.forall_fin_two.2 ⟨p, q⟩, fun _ => by simpa using e⟩

variable [Algebra ℚ K] (T)

def whole : Filtration T.space d T.Ring where
  sec := T.sec
  one := one_mem_sec
  mul := mul_mem_sec
  X := 0
  mem := zero_mem (T.sec 0)
  IsChart U y := ∃ (L : T.Deg) (x : ∀ n, Fin (d + 1) → Cen (T.X n)), T.Near U L ∧ (∀ n, IsParams (T.X n) (L n) (x n)) ∧ y = fun i => scalar (x · i)
  params := by
    rintro U ⟨L, l⟩
    choose x h _ using fun n => exists_params_sup (T.X n) (T.polytope l n) (T.polytope l n)
    simp only [sup_idem] at h
    refine ⟨fun i => scalar (x · i), ⟨L, x, l, h, rfl⟩, fun i => (mem_sec l).2 (.of_mem fun n => (h n).mem i), fun D ⟨Q, q⟩ c e m _ z => ?_⟩
    obtain ⟨b, m, e⟩ := koszul h l q m (z.trans (zero_smul ..))
    exact ⟨b, 0, m, fun _ => zero_mem _, by rw [e, smul_zero, add_zero]⟩
  skoda := by
    rintro U V s ⟨L, l⟩ ⟨Q, q⟩ m
    have w := near_nsmul (T.sup l q)
    obtain ⟨a, p, b, k, e⟩ := split (t := 1) (T.add l (w d)) (T.add q (w d)) fun _ R r => ((mem_sec (w _)).1 m r).right fun n => by
      simpa only [Pi.one_apply, map_one_act, Pi.add_apply, Pi.smul_apply, Pi.sup_apply, add_assoc, add_comm (R n)] using
        Sec.skoda (T.X n) (T.polytope l n) (T.polytope q n) (T.polytope r n)
    exact ⟨a, p, b, k, 0, zero_mem _, by simpa using e⟩

end FormsAsCovers.Tests.Tower
