import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Defs
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.LinearFunctional

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function MulOpposite
open GaussianFoundations (Flow)
open scoped ENNReal Pointwise
variable {L A : Type} [CField L] [NRing A] {Z : Flow} {α : Translations L Z} {κ : MeasureTheory.Measure Z} {b : Entire L}

scoped instance constModule : Module (Const L)ᵐᵒᵖ L := .compHom L (Const.incl L).toRingHom.op

@[simp] theorem const_smul (q : (Const L)ᵐᵒᵖ) (a : L) : q • a = a * q.unop := rfl

scoped instance constComm : SMulCommClass L (Const L)ᵐᵒᵖ L := ⟨fun _ _ _ => (mul_assoc ..).symm⟩

variable (L) in
def embed : Poly (Const L) →ₗ[(Const L)ᵐᵒᵖ] Poly L := ⟨⟨toField, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

@[simp] theorem embed_apply (φ) : embed L φ = toField φ := rfl

theorem toField_mul (q : Const L) (φ : Poly (Const L)) : toField (q • φ) = (q : L) • toField φ := by ext; simp

theorem exists_shift (b : A) : ∃ (x : ℤ → 𝔖) (g : 𝔖), Pairwise (x · • b ⫫ x · • b) ∧ ∀ i, g • x i • b = x (i + 1) • b := by
  obtain ⟨x, s, -⟩ := exists_separate_copies (fun _ : ℤ => b) b
  obtain ⟨g, e⟩ := s.exists_glue (g := fun i => x (i + 1) * (x i)⁻¹) <| let ⟨S, d, l⟩ := s
    ⟨fun i => S (i + 1), fun _ _ n => d (by simpa), fun i => by simpa [mul_smul] using l (i + 1)⟩
  exact ⟨x, g, s.pairwise, by simpa [mul_smul] using e⟩

theorem exists_parameter (b : Entire L) : ∃ (θ : Const L) (c d : ℕ → Entire L), IsUnit θ ∧ (∀ m n, d m ⫫ c n) ∧
    ∀ n, IsPow b n (c n) ∧ IsPow b n (d n) ∧ (b * θ : L) ^ n = c n * θ ^ n ∧ (b * θ : L) ^ n = θ ^ n * d n := by
  obtain ⟨x, g, p, e⟩ := exists_shift b
  let y i := (x 0)⁻¹ • x i • b
  replace p {i j} (n : i ≠ j) : y i ⫫ y j := (p n).smul _
  obtain ⟨θ, u, -, s⟩ := CField.serves L ((x 0)⁻¹ * g * x 0) ∅ (fun n => y (Denumerable.ofNat ℤ n)) countable_empty (by simp)
  replace s i : (θ * y i : L) = y (i + 1) * θ := by
    have := s (Encodable.encode i)
    rwa [Denumerable.ofNat_encode, ← CSubring.Ty.coe_smul, show _ • y i = y (i + 1) by simp [y, mul_smul, e]] at this
  let c (i : ℤ) (n : ℕ) : Entire L := n.rec 1 fun n r => r * y (i + n)
  have succ i n : c i (n + 1) = c i n * y (i + n) := rfl
  have off (i : ℤ) (n : ℕ) {z : Entire L} (h : ∀ j, i ≤ j → j < i + n → y j ⫫ z) : c i n ⫫ z := by
    induction n with
    | zero => exact one_apart
    | succ n k => exact mul_apart (k fun j a _ => h j a (by omega)) (h _ (by omega) (by omega))
  have pow i n : IsPow b n (c i n) := by
    induction n with
    | zero => exact .zero
    | succ n k => simpa [succ, y, mul_smul] using k.succ ((x 0)⁻¹ * x (i + n)) (by rw [mul_smul]; exact off i n fun _ _ l => p l.ne)
  have move (i : ℤ) (n : ℕ) : (θ * (c i n).val : L) = (c (i + 1) n).val * θ := by
    induction n with
    | zero => simp [c]
    | succ n k => simp only [succ, CSubring.Ty.coe_mul]; rw [← mul_assoc, k, mul_assoc, s, mul_assoc, add_right_comm]
  have moves (i : ℤ) (n m : ℕ) : (θ ^ m * (c i n).val : L) = (c (i + m) n).val * θ ^ m := by
    induction m with
    | zero => simp
    | succ m k => rw [pow_succ', mul_assoc, k, ← mul_assoc, move]; simp [mul_assoc, add_assoc]
  have eq (n : ℕ) : (b * θ : L) ^ n = (c 0 n).val * θ ^ n := by
    induction n with
    | zero => simp [c]
    | succ n k =>
      have : (θ ^ n * b : L) = y n * θ ^ n := by simpa [c, show y 0 = b by simp [y]] using moves 0 1 n
      rw [pow_succ, k, mul_assoc, ← mul_assoc _ (b : L), this]; simp [succ, pow_succ, mul_assoc]
  exact ⟨θ, c 0, fun n => c (-n) n, u, fun m n => off _ _ fun _ _ _ => (off _ _ fun _ _ _ => p (by omega)).symm,
    fun n => ⟨pow .., pow .., eq n, by simp [moves, eq]⟩⟩

theorem pow_mem {S : CSubring L} {n c} (p : IsPow b n c) (m : (b : L) ∈ S) : (c : L) ∈ S := by
  induction p with
  | zero => exact one_mem S
  | succ g _ _ k => exact mul_mem k (S.smul_mem g m)

structure Stage (T : Kernels α) (b : Entire L) where
  F : Frame
  apart : F ⫫ T.frame
  apart' : F ⫫ T.swap • T.frame
  ξ : L
  unit : IsUnit ξ
  lies : Lies (range F) ξ
  M : Submodule (Const L)ᵐᵒᵖ (Poly L)
  van {v} : T.Vanishes v → v ∈ M
  poly (φ) : toField φ ∈ M
  mul {v} : v ∈ M → ξ • v ∈ M
  fresh {v} {a : Entire L} : (a : L) ∈ T.tame → a ⫫ T.frame → a ⫫ F → v ∈ M → (a : L) • v ∈ M
  copy {v} {g : 𝔖} : g • T.frame = T.frame → g • F = F → v ∈ M → g • v ∈ M
  dense (n : ℕ) : M ≤ Rk.closure ((embed L).range ⊔ ξ ^ n • M)
  hidden (n : ℕ) {a : Entire L} : (a : L) ∈ T.tame → a ⫫ T.frame → a ⫫ F → Rk ⊤ (T.dom a ⊔ (ξ ^ n • M).comap (embed L)) = 0
  finite (n : ℕ) : Rk M (ξ ^ n • M) ≠ ∞
  kernel (n : ℕ) : ∃ (m : ℕ) (c : Entire L), n ≤ m ∧ IsPow b m c ∧ Lies (range F) c ∧ (ξ ^ n • M).comap (embed L) ≤ zeros T c

theorem nonempty_stage (R : Rules α κ) (t : (b : L) ∈ R.tame) (u : IsUnit (b : L)) (h : b ⫫ (R.frame, R.swap • R.frame)) : Nonempty (Stage R.T b) := by
  obtain ⟨⟨θ, c, d⟩, ⟨v, o, p⟩, a⟩ := h.exists_fresh (P := fun (⟨θ, c, d⟩ : Const L × (ℕ → Entire L) × (ℕ → Entire L)) => IsUnit θ ∧ (∀ m n, d m ⫫ c n) ∧
    ∀ n, IsPow b n (c n) ∧ IsPow b n (d n) ∧ (b * θ : L) ^ n = c n * θ ^ n ∧ (b * θ : L) ^ n = θ ^ n * d n) (by simpa only [Prod.exists] using exists_parameter b)
    fun g e ⟨θ, c, d⟩ ⟨v, o, p⟩ => ⟨isUnit_copy_iff.2 v, fun m n => (o m n).smul g, fun n => ⟨(p n).1.smul g, (p n).2.1.smul g, by
      change (b * (g • θ : Const L) : L) ^ n = (g • c n : Entire L) * (g • θ : Const L) ^ n ∧ (b * (g • θ : Const L) : L) ^ n = (g • θ : Const L) ^ n * (g • d n : Entire L)
      rw [← e]; exact ⟨by simpa using congrArg (g • ·) (p n).2.2.1, by simpa using congrArg (g • ·) (p n).2.2.2⟩⟩⟩
  choose pc pd ec ed using p
  obtain ⟨F, f, l⟩ := (h.prod a).exists_frame
  simp only [lies_prod, apart_prod] at l f
  set ξ : L := b * θ
  have lξ : Lies (range F) ξ := lies_mul (by simpa using l.1) (by simpa using l.2.1)
  have off {x : L} (l : Lies (range F) x) : x ⫫ R.frame := (l.of_frame f.1.symm).symm
  let S := {v | ∃ (j : ℕ) (a : Entire L) (φ : Poly (Const L)), (a : L) ∈ R.tame ∧ a ⫫ R.frame ∧ a ⫫ F ∧ v = (ξ ^ j * a) • toField φ}
  let V : Submodule (Const L)ᵐᵒᵖ (Poly L) := ⟨R.T.vanishing.toAddSubmonoid, fun q _ => R.T.vanishing.smul_mem (op (q.unop : L))⟩
  let M := V ⊔ .span _ S
  have van {v} (h : R.T.Vanishes v) : v ∈ M := Submodule.mem_sup_left h
  have gen {v} (h : v ∈ S) : v ∈ M := Submodule.mem_sup_right (Submodule.subset_span h)
  have poly φ : toField φ ∈ M := gen ⟨0, 1, φ, by simp⟩
  have stable {x : L} (p : x ⫫ R.frame) (h : ∀ v ∈ S, x • v ∈ S) : M ≤ M.comap (DistribSMul.toLinearMap _ _ x) :=
    sup_le (fun _ m => van (Kernels.Vanishes.mul m p)) (Submodule.span_le.2 fun v m => gen (h v m))
  have uξ : IsUnit ξ := u.mul (Const.isUnit_coe.2 v)
  have deep (n : ℕ) {v} (h : R.T.Vanishes v) : v ∈ ξ ^ n • M :=
    ⟨_, van (h.mul (inverse_apart (off (lies_pow (n := n) lξ)))), by simp [smul_smul, Ring.mul_inverse_cancel _ (uξ.pow n)]⟩
  have div n : R.T.dom (Ring.inverse (c n : L)) ≤ (ξ ^ n • M).comap (embed L) := fun φ m => by
    obtain ⟨ψ, k⟩ := Polys.mem_dom.1 m
    obtain ⟨η, e⟩ := (v.pow n).exists_right_inv
    refine (congrArg (· ∈ ξ ^ n • M) ?_).mp (sub_mem (Submodule.smul_mem_pointwise_smul _ _ _ (poly (η • ψ))) (deep n (k.mul (a := (c n : L)) (off (by simpa using l.2.2.1.apply n)))))
    have i := Ring.mul_inverse_cancel (c n : L) (((pc n).map (entire L).incl).isUnit u)
    replace e : (θ ^ n * η : L) = 1 := mod_cast e
    simp [toField_mul, smul_smul, smul_sub, ec, mul_assoc, e, i]
  have hidden n {a : Entire L} (ta : (a : L) ∈ R.tame) (af : a ⫫ R.frame) (o : a ⫫ c n) : Rk ⊤ (R.T.dom a ⊔ (ξ ^ n • M).comap (embed L)) = 0 := by
    refine le_zero_iff.1 (le_of_le_of_eq ?_ (R.hidden (a := fun _ : Fin 1 => a) (b := fun _ : Fin 1 => Ring.inverse (c n : L)) (fun _ => ta)
      (fun _ => R.inverse_tame (pow_mem (pc n) t)) (pi_apart.2 fun _ => af) (pi_apart.2 fun _ => inverse_apart (off (by simpa using l.2.2.1.apply n)))
      (pi_apart.2 fun _ => (pi_apart.2 fun _ => by apart).symm)))
    grw [iInf_const, iInf_const, ← div]
  have dense (n : ℕ) : M ≤ Rk.closure ((embed L).range ⊔ ξ ^ n • M) := by
    refine sup_le (fun _ m => Rk.le_closure _ (Submodule.mem_sup_right (deep n m))) (Submodule.span_le.2 ?_)
    rintro _ ⟨j, a, φ, ta, af, aF, rfl⟩
    have dense := hidden n (a := d j * a) (mul_mem (pow_mem (pd j) t) ta) (mul_apart ((l.2.2.2.apply j).of_frame f.1.symm).symm af)
      (mul_apart (o j n) ((l.2.2.1.apply n).of_frame aF))
    refine map_mem_cl (Rk.le_closure_iff.2 dense (x := φ) trivial) (DistribSMul.toLinearMap _ _ (ξ ^ j * a) ∘ₗ embed L) <|
      (Submodule.forall_mem_sup ..).2 fun x mx y my => Rk.le_closure _ ?_
    obtain ⟨ψ, k⟩ := Polys.mem_dom.1 mx
    obtain ⟨w, mw, e : ξ ^ n • w = toField y⟩ := my
    have comm {a : Entire L} (p : a ⫫ F) : Commute (a : L) ξ := (lξ.of_frame (CSubring.Ty.coe_apart p)).comm
    refine Submodule.mem_sup.2 ⟨_, ⟨θ ^ j • ψ, rfl⟩, _, sub_mem (Submodule.smul_mem_pointwise_smul ((ξ ^ j * a) • w) _ _ ?_)
      (deep n (k.mul (a := (θ ^ j : L)) (off (lies_pow (by simpa using l.2.1))))), ?_⟩
    · refine stable (mul_apart (off (lies_pow lξ)) (by simpa)) ?_ mw
      rintro _ ⟨i, a', φ, t, x, y, rfl⟩
      exact ⟨j + i, a * a', φ, mul_mem ta t, by apart, by apart, by simp [smul_smul, ((comm aF).pow_right i).mul_mul_mul_comm, pow_add]⟩
    · have : ξ ^ n * (ξ ^ j * a) = ξ ^ j * a * ξ ^ n := ((Commute.pow_pow_self ξ n j).mul_right ((comm aF).pow_right n).symm).eq
      simp [smul_sub, toField_mul, ← e, smul_smul, this, ← mul_assoc (θ ^ j : L), ← ed, show toField (x + y) = _ from (embed L).map_add x y]; abel
  refine ⟨F, f.1, f.2, ξ, uξ, lξ, M, van, poly, fun m => stable (off lξ) ?_ m, fun {_ a} ta af aF m => stable (by simpa) ?_ m, fun {w g} e e' m => ?_, dense,
    fun n a ta af aF => hidden n ta af ((l.2.2.1.apply n).of_frame aF), fun n => ?_, fun n => ⟨n, c n, le_rfl, pc n, l.2.2.1.apply n, ?_⟩⟩
  · rintro _ ⟨j, a, φ, t, x, y, rfl⟩; exact ⟨j + 1, a, φ, t, x, y, by simp [smul_smul, pow_succ', mul_assoc]⟩
  · rintro _ ⟨j, a', φ, t, x, y, rfl⟩
    exact ⟨j, a * a', φ, mul_mem ta t, by apart, by apart, by simp [smul_smul, ((lξ.of_frame (CSubring.Ty.coe_apart aF)).comm.pow_right j).left_comm]⟩
  · obtain ⟨x, mx, y, my, rfl⟩ := Submodule.mem_sup.1 m
    refine (smul_add g x y).symm ▸ add_mem (van (Kernels.Vanishes.copy mx e)) ?_
    clear m
    induction my using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨j, a, φ, t, x, y, rfl⟩ := m
      have := lξ.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e'))
      exact gen ⟨j, g • a, g • φ, R.tame.smul_mem g t, e ▸ x.smul g, e' ▸ y.smul g, by ext; simp [this]⟩
    | zero => simp
    | add _ _ _ _ a b => simpa using add_mem a b
    | smul q _ _ m => exact (congrArg (· ∈ M) (by ext; simp)).mp (M.smul_mem (op (g • q.unop)) m)
  · refine ne_top_of_le_ne_top (R.finite (R.inverse_tame (pow_mem (pc n) t)) (inverse_apart (off (by simpa using l.2.2.1.apply n)))) ?_
    grw [Rk.mono_left (dense n), Rk.closure_left, Rk.sup_self, Rk.range_left, ← div]
  · rintro ψ ⟨_, m, e : ξ ^ n • _ = toField ψ⟩
    obtain ⟨x, mx, _, my, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨N, r, s, rfl⟩ := Submodule.mem_span_set'.1 my
    choose j a φ ta af _ es using fun i => (s i).2
    have := (l.2.1.of_frame f.1.symm).symm
    have tθ := R.tame.coe_const_mem θ
    refine Submodule.subset_span ⟨N, fun i => (entire L).ofConst θ ^ n * ((b * (entire L).ofConst θ) ^ j i * a i), fun i => r i • φ i,
      fun i => ⟨mul_mem (_root_.pow_mem tθ _) (mul_mem (_root_.pow_mem (mul_mem t tθ) _) (ta i)), by have := af i; have := (apart_prod.1 h).1; dsimp only; apart⟩,
      (congrArg R.T.Vanishes ?_).mp (Kernels.Vanishes.mul mx (off (lies_pow (n := n) lξ)))⟩
    rw [← e, ec]; ext; simp [es, Finset.mul_sum, mul_assoc, ξ]

namespace Stage
variable {T : Kernels α} (S : Stage T b)

theorem pow_le (n : ℕ) : S.ξ ^ n • S.M ≤ S.M := by
  rintro _ ⟨v, m, rfl⟩
  induction n with
  | zero => simpa
  | succ n k => simpa [pow_succ', mul_smul] using S.mul k

theorem rk_pow (n : ℕ) : Rk S.M (S.ξ ^ n • S.M) = n * Rk S.M (S.ξ • S.M) := by
  induction n with
  | zero => simp
  | succ n k =>
    rw [pow_succ', mul_smul, ← Rk.add_of_le (by simpa using S.pow_le 1 : S.ξ • S.M ≤ _) (smul_mono_right S.ξ (S.pow_le n)), Nat.cast_succ, add_one_mul, add_comm, ← k]
    exact congrArg (· + _) (Rk.map_eq (S.unit.smul_bijective (β := Poly L)).1 ..)

def pow (m : ℕ) (p : 0 < m) : Stage T b where
  __ := S
  ξ := S.ξ ^ m
  unit := S.unit.pow m
  lies := lies_pow S.lies
  mul h := S.pow_le m ⟨_, h, rfl⟩
  dense n := pow_mul S.ξ m n ▸ S.dense _
  hidden n _ := pow_mul S.ξ m n ▸ S.hidden _
  finite n := pow_mul S.ξ m n ▸ S.finite _
  kernel n := let ⟨j, c, l, h⟩ := S.kernel (m * n); ⟨j, c, (Nat.le_mul_of_pos_left n p).trans l, pow_mul S.ξ m n ▸ h⟩

end Stage
end QuaternionForms.Global.Charts
