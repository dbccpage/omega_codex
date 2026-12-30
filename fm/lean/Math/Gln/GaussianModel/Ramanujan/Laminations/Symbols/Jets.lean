import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Coefficients
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering

variable {k V M B Γ : Type} [Field k] {X : Variety k} [Group Γ] {C : X.Covering Γ} [AddCommGroup V] [Module k V] [AddCommGroup M] [Module X.A M]
  [Ring B] [Algebra X.A B] {g : X.G} {i j n : ℕ} {a : X.A}

variable (C) in
structure Spot where
  pt : X.Point
  sheet : Γ
  mem : pt ∈ C.Z
  isMax : IsMax pt

def Spot.near (q : Spot C) (j : ℕ) : Submodule X.A (C.Germs M) := ⨅ n, (q.pt.ideal ^ j • ⊤ : Submodule X.A _).comap (C.germ q.pt n q.sheet)

variable {q : Spot C}

theorem mem_near {φ : C.Germs M} : φ ∈ q.near j ↔ ∀ n, φ q.pt n q.sheet ∈ (q.pt.ideal ^ j • ⊤ : Submodule X.A _) := Submodule.mem_iInf _

theorem near_mono {φ : C.Germs M} (h : φ ∈ q.near j) (l : i ≤ j) : φ ∈ q.near i :=
  mem_near.2 fun n => Submodule.smul_mono_left (Ideal.pow_le_pow_right l) (mem_near.1 h n)

theorem mem_near_zero (φ : C.Germs M) : φ ∈ q.near 0 := by simp [mem_near]

theorem smul_mem_near (h : a ∈ q.pt.ideal ^ j) (φ : C.Germs M) : a • φ ∈ q.near j := mem_near.2 fun _ => Submodule.smul_mem_smul h trivial

theorem near_cancel {φ : C.Germs M} (ha : a ∈ X.deg g) (hq : a ∉ q.pt.ideal) (h : a • φ ∈ q.near j) : φ ∈ q.near j :=
  mem_near.2 fun n => (Point.germ_cancel_mem (s := ⟨g, a, ha⟩) hq).1 (mem_near.1 h n)

theorem mul_mem_near {φ ψ : C.Germs B} (h : φ ∈ q.near i) (h' : ψ ∈ q.near j) : φ * ψ ∈ q.near (i + j) := mem_near.2 fun n => by
  simp only [Pi.mul_apply]
  refine Submodule.smul_induction_on (mem_near.1 h n) (fun a ha z _ => ?_) fun _ _ a b => by rw [add_mul]; exact add_mem a b
  refine Submodule.smul_induction_on (mem_near.1 h' n) (fun b hb w _ => ?_) fun _ _ a b => by rw [mul_add]; exact add_mem a b
  rw [smul_mul_smul_comm, pow_add]
  exact Submodule.smul_mem_smul (Ideal.mul_mem_mul ha hb) trivial

theorem near_mul {φ : C.Germs B} (h : φ ∈ q.near j) (ψ) : φ * ψ ∈ q.near j := add_zero j ▸ mul_mem_near h (mem_near_zero ψ)

theorem mul_near {φ : C.Germs B} (ψ) (h : φ ∈ q.near j) : ψ * φ ∈ q.near j := zero_add j ▸ mul_mem_near (mem_near_zero ψ) h

theorem pow_mem_near {φ : C.Germs B} (h : φ ∈ q.near 1) : ∀ j, φ ^ j ∈ q.near j
  | 0 => mem_near_zero _
  | j + 1 => pow_succ φ j ▸ mul_mem_near (pow_mem_near h j) h

theorem exists_spot {x : X.Point} (h : x ∈ C.Z) (γ : Γ) : ∃ q : Spot C, x ≤ q.pt ∧ γ * C.move x q.pt = q.sheet :=
  let ⟨y, l, m⟩ := x.exists_isMax
  ⟨⟨y, γ * C.move x y, mem_zeros_of_le h l, m⟩, l, rfl⟩

section
variable {M : X.Mod} {φ : C.Germs M}

theorem agree_zero (h : φ ∈ C.formal M g) {y γ} (z : φ y n γ = 0) : C.Agree y n γ φ 0 := fun x hx l i o δ d => by
  obtain ⟨s, hs, m, -, a⟩ := h y n γ
  obtain ⟨t, ht, b⟩ := Point.one_tmul_eq_zero.1 (a.apply.symm.trans (by simp [z]))
  refine (Point.germ_cancel (mt (@l _) hs)).1 ((a x hx l i o δ d).trans (.trans ?_ (smul_zero _).symm))
  exact Point.one_tmul_eq_zero.2 ⟨t, mt (@l _) ht, Submodule.smul_mono_left (Ideal.pow_le_pow_right o) b⟩

theorem mem_near_of_germ (h : φ ∈ C.formal M g) (z : φ q.pt j q.sheet ∈ (q.pt.ideal ^ j • ⊤ : Submodule X.A _)) : φ ∈ q.near j :=
  mem_near.2 fun n => by
  obtain ⟨s, hs, m, -, a⟩ := h q.pt (max n j) q.sheet
  have e {i} (l : i ≤ max n j) : s.val • φ q.pt i q.sheet = 1 ⊗ₜ m := (a.mono l).apply
  rw [← Point.germ_cancel_mem hs, e (by simp), Point.one_tmul_mem] at z ⊢
  obtain ⟨t, ht, b⟩ := z
  exact ⟨t, ht, Submodule.smul_mono_left (le_sup_of_le_right (sup_le (Ideal.pow_right_mono q.mem j) le_rfl)) b⟩

end

theorem exists_form_mul_mem {y : X.Point} {J : Ideal X.A} [X.Homog J] {b : X.A} (ha : a ∈ X.deg g) (hb : b ∉ y.ideal) (h : b * a ∈ J) :
    ∃ s : X.Form, s.val ∉ y.ideal ∧ s.val * a ∈ J := by
  obtain ⟨l, n⟩ := not_forall.1 (mt X.O.mem_of_proj_mem hb)
  refine ⟨⟨l, _, X.O.proj_mem l b⟩, n, ?_⟩
  have := X.O.proj_mem_of_mem (S := J) (m := b • a) h (l + g)
  rwa [X.O.proj_smul_right ha, add_sub_cancel_right] at this

variable [X.Projective]

theorem germ_eq_zero {y : X.Point} {J : Ideal X.A} [X.Homog J] (ha : a ∈ X.deg g)
    (h : ∀ j, algebraMap X.A (y.Germ J) a ∈ y.ideal.map (algebraMap X.A (y.Germ J)) ^ j) : algebraMap X.A (y.Germ J) a = 0 := by
  have : IsNoetherianRing (y.Germ J) := inferInstanceAs (IsNoetherianRing (_ ⧸ _))
  obtain ⟨⟨r, hr⟩, e⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (y.ideal.map (algebraMap X.A (y.Germ J))) (algebraMap X.A (y.Germ J) a)).1 (by simpa using h)
  obtain ⟨s, hs, c, hc, f⟩ : ∃ s ∉ y.ideal, ∃ c ∈ y.ideal, algebraMap X.A _ s * r = algebraMap X.A _ c := by
    clear e
    induction hr using Submodule.span_induction with
    | mem _ h => obtain ⟨c, h, rfl⟩ := h; exact ⟨1, y.ideal.one_notMem, c, h, by simp⟩
    | zero => exact ⟨1, y.ideal.one_notMem, 0, by simp⟩
    | add _ _ _ _ u v =>
      obtain ⟨s, hs, c, hc, e⟩ := u
      obtain ⟨t, ht, d, hd, f⟩ := v
      exact ⟨_, y.isPrime.mul_notMem hs ht, _, add_mem (y.ideal.mul_mem_left t hc) (y.ideal.mul_mem_left s hd), by simp [← e, ← f]; ring⟩
    | smul z _ _ u =>
      obtain ⟨s, hs, c, hc, e⟩ := u
      obtain ⟨t, ht, d, f⟩ := Point.exists_form_mul z
      exact ⟨_, y.isPrime.mul_notMem hs ht, _, y.ideal.mul_mem_left d hc, by simp [← e, ← f, Algebra.smul_def]; ring⟩
  have z : algebraMap X.A (y.Germ J) ((s - c) * a) = 0 := by rw [map_mul, map_sub, ← f, sub_mul, mul_assoc, show r * _ = _ from e, sub_self]
  obtain ⟨t, ht, m⟩ := (Point.one_tmul_eq_zero (x := y) (J := J) (m := (s - c) * a)).1
    ((TensorProduct.rid X.A _).injective (by rw [rid_tmul, ← Algebra.algebraMap_eq_smul_one, z, map_zero]))
  obtain ⟨u, hu, m⟩ := exists_form_mul_mem (J := J) ha (y.isPrime.mul_notMem ht (mt (y.ideal.sub_mem_iff_left hc).1 hs)) (by simpa [mul_assoc] using m)
  exact (Point.isUnit_germ hu).mul_right_eq_zero.1 ((map_mul ..).symm.trans (Point.algebraMap_germ m))

variable [C.Small]

variable (q n g) in
theorem exists_order : ∃ j, ∀ φ ∈ C.formal (X.const V) g, φ ∈ q.near j → C.Agree q.pt n q.sheet φ 0 := by
  obtain ⟨s, hs, H⟩ := C.exists_denominator q.pt n g
  have : Module.Finite k (X.deg (g + s.deg)) := inferInstanceAs (Module.Finite k (X.O.deg _))
  let O := q.pt.Germ (C.I ^ n)
  let S (j : ℕ) : Submodule k (X.deg (g + s.deg)) :=
    (((q.pt.ideal ^ j • ⊤ : Submodule X.A O).comap (Algebra.linearMap X.A O)).restrictScalars k).comap (Submodule.subtype _)
  have anti : Antitone S := fun _ _ l _ h => Submodule.smul_mono_left (Ideal.pow_le_pow_right l) h
  obtain ⟨j, e⟩ := IsArtinian.monotone_stabilizes ⟨S, anti⟩
  refine ⟨j, fun φ h z => agree_zero h ?_⟩
  obtain ⟨m, hm, a⟩ := H q.sheet V φ h
  replace z := Submodule.smul_mem _ s.val (mem_near.1 z n)
  replace a : s.val • φ q.pt n q.sheet = 1 ⊗ₜ m := a.apply
  rw [a] at z
  rw [← Point.germ_cancel hs, a, smul_zero]
  refine mem_of_scalar (S := ⊥) _ fun l v => ?_
  obtain ⟨b, hb, f⟩ : ∃ b ∈ X.deg (g + s.deg), scalar l ((1 : O) ⊗ₜ[X.A] m) = algebraMap X.A O b := constDeg_induction hm
    (fun b hb v => ⟨_, Submodule.smul_mem _ (l v) hb, by simp [Algebra.algebraMap_eq_smul_one]⟩)
    fun _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, add_mem a b, by simp [tmul_add, e, f]⟩
  have m : ⟨b, hb⟩ ∈ S j := show algebraMap X.A O b ∈ (q.pt.ideal ^ j • ⊤ : Submodule X.A O) from f ▸ Submodule.smul_top_le_comap_smul_top _ (scalar l) z
  rw [f, germ_eq_zero hb fun i => ?_, zero_tmul]; rfl
  simpa [S, Ideal.map_pow] using anti (le_max_left i j) (show ⟨b, hb⟩ ∈ S _ from (show S j = S _ from e (max i j) (le_max_right ..)) ▸ m)

theorem eq_of_near {φ ψ} (h : φ ∈ C.formal (X.const V) g) (h' : ψ ∈ C.formal (X.const V) g) (z : ∀ (q : Spot C) j, φ - ψ ∈ q.near j) : φ = ψ :=
  germs_ext fun x hx n γ => by
  obtain ⟨q, l, e⟩ := exists_spot hx γ
  obtain ⟨j, H⟩ := exists_order (V := V) g n q
  exact sub_eq_zero.1 (H _ (sub_mem h h') (z q j) x hx l n le_rfl γ e)

theorem exists_of_jets (x : Spot C → ℕ → X.Form) (hx : ∀ q j, (x q j).val ∉ q.pt.ideal) (T : Spot C → ℕ → C.Germs (X.A ⊗[k] V))
    (h : ∀ S : Finset (Spot C × ℕ), ∃ φ ∈ C.formal (X.const V) g, ∀ q j, (q, j) ∈ S → (x q j).val • φ - T q j ∈ q.near j) :
    ∃ φ ∈ C.formal (X.const V) g, ∀ q j, (x q j).val • φ - T q j ∈ q.near j := by
  classical
  choose φ hφ e using h
  choose j hj using fun q n => exists_order (V := V) (C := C) g n q
  choose r l d using fun y (z : y ∈ C.Z) => exists_spot z
  have same {q n S S'} (m : (q, j q n) ∈ S) (m' : (q, j q n) ∈ S') : C.Agree q.pt n q.sheet (φ S - φ S') 0 :=
    hj q n _ (sub_mem (hφ S) (hφ S')) <| near_cancel (x q (j q n)).mem (hx _ _) <| by
      simpa only [sub_sub_sub_cancel_right, smul_sub] using sub_mem (e _ _ _ m) (e _ _ _ m')
  let ψ : C.Germs (X.A ⊗[k] V) := fun y n γ => if z : y ∈ C.Z then φ {(r y z γ, j (r y z γ) n)} y n γ else 0
  have H {q n S} (m : (q, j q n) ∈ S) : C.Agree q.pt n q.sheet ψ (φ S) := fun y z o i b γ c => (dite_eq_left z).trans <|
    (sub_eq_zero.1 (same (Finset.mem_singleton_self _) (S.mem_insert_self _) y z (l y z γ) i le_rfl γ (d y z γ))).trans
      (sub_eq_zero.1 (same (Finset.mem_insert_of_mem m) m y z o i b γ c))
  have hψ : ψ ∈ C.formal (X.const V) g := fun y n γ => by
    by_cases z : y ∈ C.Z
    · obtain ⟨s, hs, m, hm, a⟩ := hφ {(r y z γ, j (r y z γ) n)} y n γ
      have b := H (Finset.mem_singleton_self (r y z γ, j (r y z γ) n))
      rw [← d] at b
      exact ⟨s, hs, m, hm, fun w z' o i c δ f => (congrArg (s.val • ·) (b.of_le (l y z γ) w z' o i c δ f)).trans (a w z' o i c δ f)⟩
    · exact ⟨1, y.ideal.one_notMem, 0, zero_mem _, fun w z' o => (z (mem_zeros_of_le z' o)).elim⟩
  refine ⟨ψ, hψ, fun q n => ?_⟩
  have : ψ - φ {(q, j q n), (q, n)} ∈ q.near n := mem_near_of_germ (sub_mem hψ (hφ _)) (by simp [(H (Finset.mem_insert_self (q, j q n) {(q, n)})).apply])
  simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (x q n).val this) (e {(q, j q n), (q, n)} q n (by simp))

omit [C.Small]

theorem exists_value [IsAlgClosed k] {φ} (h : φ ∈ C.formal (X.const V) g) (ha : a ∈ X.deg g) (hq : a ∉ q.pt.ideal) :
    ∃ v : V, φ - C.toGerms (a ⊗ₜ v) ∈ q.near 1 := by
  obtain ⟨s, hs, m, hm, e⟩ := h q.pt 1 q.sheet
  obtain ⟨v, H⟩ : ∃ v : V, C.toGerms m - s.val • C.toGerms (a ⊗ₜ[k] v) ∈ q.near 1 := by
    refine constDeg_induction hm (fun b hb v => ?_) fun _ _ ⟨v, b⟩ ⟨w, c⟩ => ⟨v + w, by simpa [tmul_add, add_sub_add_comm] using add_mem b c⟩
    obtain ⟨c, h⟩ := Point.exists_ratio q.isMax hb (X.mul_mem s.mem ha) (q.pt.isPrime.mul_notMem hs hq)
    refine ⟨c • v, ?_⟩
    convert smul_mem_near (q := q) (j := 1) (by rwa [pow_one]) (C.toGerms ((1 : X.A) ⊗ₜ[k] v)) using 1
    simp only [← map_smul, ← map_sub, smul_tmul', smul_eq_mul, mul_one, sub_tmul, smul_tmul]
  refine ⟨v, mem_near_of_germ (sub_mem h (toGerms_mem (tmul_mem_constDeg ha v))) ((Point.germ_cancel_mem hs).1 ?_)⟩
  simpa only [Pi.sub_apply, ← e.apply, Pi.smul_apply, smul_sub] using mem_near.1 H 1

omit [X.Projective] in
theorem value_eq_zero {v : V} (hq : a ∉ q.pt.ideal) (h : C.toGerms (a ⊗ₜ[k] v) ∈ q.near 1) : v = 0 := by
  by_contra n
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one k n
  obtain ⟨s, hs, m⟩ := Point.one_tmul_mem.1 (mem_near.1 h 1)
  rw [pow_one, pow_one, sup_eq_right.2 q.mem] at m
  exact q.pt.isPrime.mul_notMem hs hq (by simpa [e] using Submodule.smul_top_le_comap_smul_top _ ((Algebra.linearMap k X.A ∘ₗ l).liftBaseChange X.A) m)

end RamanujanBound.Symbols
