import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.LinearAlgebra

noncomputable section
namespace GaussianFoundations.Laurent.Converse
open Lin.Sub MulOpposite
variable {R : Type} [OpField R] {ι κ : Type} {X : (lin R).Sub ι} {Y : (lin R).Sub κ} {v : ι → R} {g : Sym}

instance : SMul Sym ((lin R).Sub ι) where
  smul g X := ⟨_, _, (fg_mod X).map (σ := (RingEquiv.op (MulSemiringAction.toRingEquiv Sym R g) : Rᵐᵒᵖ →+* Rᵐᵒᵖ))
    ⟨⟨fun v => g • v, smul_add g⟩, fun a v => funext fun i => smul_mul' g (v i) a.unop⟩, rfl⟩

@[simp] theorem mem_smul : v ∈ g • X ↔ g⁻¹ • v ∈ X := ⟨by rintro ⟨w, h, rfl⟩; simpa using h, fun h => ⟨_, h, smul_inv_smul g v⟩⟩

instance : MulAction Sym ((lin R).Sub ι) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]

@[simp] theorem smul_line : g • line v = line (g • v) := by
  ext w; simp only [mem_smul, mem_line, Pi.smul_apply, eq_inv_smul_iff, smul_mul']
  exact ((MulAction.surjective g).exists (p := fun a => ∀ i, g • v i * a = w i)).symm

variable [Finite ι] [Finite κ]

variable (R) in
def copy (g : Sym) : Hom (lin R) (lin R) :=
  have n {ι κ} (f : Mat ι κ) (g : Sym) (v : ι → R) : f.app (g • v) = g • f.app v := funext (f.app_natural (DistribSMul.toAddMonoidHom R g) v)
  .mk' (g • ·) (fun _ _ => by ext; simp) (fun f X => by ext; rw [mem_map, (MulAction.surjective g).exists]; simp [n, eq_inv_smul_iff])
    fun _ _ => by ext; simp [n]

@[simp] theorem smul_inf (X Y : (lin R).Sub ι) : g • (X ⊓ Y) = g • X ⊓ g • Y := (copy R g).map_inf X Y
@[simp] theorem smul_map (f : Mat ι κ) : g • X.map f = (g • X).map f := (copy R g).map_map f X
@[simp] theorem smul_comap (f : Mat κ ι) : g • X.comap f = (g • X).comap f := (copy R g).map_comap f X
@[simp] theorem smul_bot : g • (⊥ : (lin R).Sub ι) = ⊥ := (copy R g).map_bot
@[simp] theorem smul_sup {α : Type} (s : Finset α) (X : α → (lin R).Sub ι) : g • s.sup X = s.sup fun a => g • X a := (copy R g).map_finsetSup s X

instance : Nominal ((lin R).Sub ι) := ⟨fun X => by
  obtain ⟨s, v, rfl⟩ := exists_lines X
  exact (Nominal.lies v).of fun g e => by simp [show ∀ i, g • v i = v i from congrFun e]⟩

theorem exists_line (Q : (lin R).Sub Unit) : ∃ e : R, line (fun _ => e) = Q ∧ ∀ v, v ∈ Q ↔ e * v () = v () := by
  obtain ⟨u, m, p⟩ := exists_pivot (fg_mod Q) (.proj ())
  exact ⟨u (), (line_le.2 m).antisymm fun v h => mem_line.2 ⟨v (), fun _ => p v h⟩, fun v => ⟨p v, fun e => by convert mul_mem m (v ()); exact e.symm⟩⟩

theorem coord_induction {L : Lin} {p : L.Sub ι → Prop} (bot : p ⊥) (step : ∀ X i, p (X ⊓ ker (.pull fun _ : Unit => i)) → p X) (X) : p X := by
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, p (X ⊓ s.inf fun i => ker (.pull fun _ : Unit => i)) → p X from
    this .univ (by convert bot; exact bot_unique fun v => by simp [funext_iff])
  intro s
  induction s using Finset.cons_induction generalizing X with
  | empty => simp
  | cons i s _ k => exact fun h => step X i (k _ (by simpa [inf_assoc] using h))

theorem rk_smul (g : Sym) (X : (lin R).Sub ι) : rk (g • X) = rk X := by
  induction X using coord_induction with
  | bot => simp
  | step X i h =>
    obtain ⟨e, k, -⟩ := exists_line (X.map (.pull fun _ => i))
    rw [← rk_exact (.pull fun _ : Unit => i) X, ← h, ← rk_exact (.pull fun _ : Unit => i) (g • X), ← smul_map, ← k]; simp

theorem left_mem {a : R} (h : X ⫫ a) (m : v ∈ X) : (fun i => a * v i) ∈ X := by
  obtain ⟨s, u, e⟩ := exists_lines X
  obtain ⟨g, f, k⟩ := h.exists_copy u
  rw [← f, ← e, smul_sup, mem_finsetSup] at m ⊢
  obtain ⟨w, m, rfl⟩ := m
  refine ⟨fun j i => a * w j i, fun j => ?_, by ext; simp [Finset.mul_sum]⟩
  simp only [smul_line, mem_line] at m ⊢
  obtain ⟨b, e⟩ := m j
  exact ⟨a * b, fun i => e i ▸ ((k.apply j).apply i).commute.left_comm b⟩

theorem row_tens (h : X ⫫ Y) (i : ι) : (X.tens Y).map (.pull (i, ·)) = Y ⊓ (X.map (.pull fun _ => i)).pow κ := by
  refine le_antisymm ?_ fun w ⟨m, n⟩ => ?_
  · rintro _ ⟨v, m, rfl⟩
    have m := mem_tens.1 m
    exact mem_inf.2 ⟨by simpa using m.2 i, mem_pow.2 fun k => ⟨_, m.1 k, by simp⟩⟩
  obtain ⟨u, o, p⟩ := exists_pivot (fg_mod X) (.proj i)
  obtain ⟨g, f, a⟩ := h.exists_copy u
  refine ⟨fun p => (g • u) p.1 * w p.2, mem_tens.2 ⟨fun k => mul_mem (v := g • u) (f ▸ by simpa using o) (w k), fun j => left_mem (a.apply j).symm m⟩,
    funext fun k => ?_⟩
  obtain ⟨v, q, e⟩ := mem_map.1 (mem_pow.1 n k)
  have := eq_inv_smul_iff.1 (show u i * g⁻¹ • v i = g⁻¹ • v i from p _ (mem_smul.1 (f.symm ▸ q)))
  rw [smul_mul', smul_inv_smul] at this; simpa [← congrFun e ()]

theorem rk_tens_of (h : X ⫫ Y) (k : ∀ Q : (lin R).Sub Unit, Q ⫫ Y → rk (Y ⊓ Q.pow κ) = rk Q * rk Y) : rk (X.tens Y) = rk X * rk Y := by
  induction X using coord_induction with
  | bot => simp
  | step X i r =>
    rw [← rk_exact (.pull fun _ : Unit => i) X, ← rk_exact (.pull (i, ·)) (X.tens Y), row_tens h, k _ (h.of (by simp +contextual)), add_mul,
      ← r (h.of (by simp +contextual))]
    congr 2; ext; simp [funext_iff, forall_and]; tauto

theorem rk_inf {P Q : (lin R).Sub Unit} (h : P ⫫ Q) : rk (Q ⊓ P) = rk P * rk Q := by
  have copy {γ : Type} [MulAction Sym γ] {z : γ} {P : (lin R).Sub Unit} (h : P ⫫ z) : ∃ e : R, e ⫫ z ∧ line (fun _ => e) = P ∧ e * e = e := by
    obtain ⟨e, rfl, k⟩ := exists_line P
    obtain ⟨g, f, a⟩ := h.exists_copy e
    exact ⟨_, a, smul_line.symm.trans f, by rw [← smul_mul', (k _).1 self_mem_line]⟩
  obtain ⟨e, a, rfl, i⟩ := copy h
  obtain ⟨f, k, rfl, -⟩ := copy a.symm
  rw [rk_line, rk_line, ← k.symm.rank_mul, ← rk_line fun _ => e * f]
  congr 1; ext v; simp only [mem_inf, mem_line, Unique.forall_iff]
  exact ⟨fun ⟨⟨a, p⟩, b, q⟩ => ⟨a, by rw [mul_assoc, p, ← q, ← mul_assoc, i]⟩,
    fun ⟨a, p⟩ => ⟨⟨e * a, by rw [← mul_assoc, k.commute, p]⟩, f * a, by rw [← mul_assoc, p]⟩⟩

instance : Tensor (lin R) where
  perm g := ⟨copy R g, rk_smul g⟩
  perm_one := one_smul Sym
  perm_mul g h X := mul_smul g h X
  exists_fixed X := (Nominal.lies X).imp fun _ h => h.2
  rk_tens {_ κ _ _ S X Y} x y := rk_tens_of ⟨S, x, y⟩ fun Q h => by
    rw [← tens_unit, rk_reindex, mul_comm]; exact rk_tens_of h.symm fun P k => by simpa using rk_inf k

theorem perm_eq : perm g X = g • X := rfl

end GaussianFoundations.Laurent.Converse
