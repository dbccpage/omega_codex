import Gln.GaussianModel.QuaternionForms.Rings.Tensor.Defs
import Gln.GaussianModel.QuaternionForms.Rings.Action.CommutingActions

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {ι σ A B Q R₁ R₂ : Type} {R : ι → Type} [NRing A] [NRing Q] [NRing R₁] [NRing R₂] [∀ i, NRing (R i)] [Ring B] [MulSemiringAction 𝔖 B]
  {γ : Type*} [MulAction 𝔖 γ] {z : γ}

namespace NHom

def Moves (φ : A →ᵣ Q) (x : Q) : Prop := ∀ f : Frame, ∃ (θ : A) (y : Q), IsUnit θ ∧ y ⫫ f ∧ φ θ * x = y * φ θ

variable {φ : A →ᵣ Q} {x y : Q}

theorem Serves.moves (h : φ.Serves) (x) : φ.Moves x := fun f =>
  let ⟨g, a⟩ := exists_apart_copy x f; let ⟨θ, u, _, e⟩ := h g ∅ (fun _ => x) countable_empty (by simp); ⟨θ, _, u, a, e 0⟩

theorem Moves.map (h : φ.Moves x) (ψ : Q →ᵣ R₁) : (ψ.comp φ).Moves (ψ x) := fun f =>
  let ⟨θ, y, u, a, e⟩ := h f; ⟨θ, ψ y, u, ψ.apart a, by simpa using congrArg ψ e⟩

theorem Moves.of_comp {ψ : R₁ →ᵣ A} (h : (φ.comp ψ).Moves x) : φ.Moves x := fun f => let ⟨θ, y, u, e⟩ := h f; ⟨ψ θ, y, u.map ψ, e⟩

theorem Serves.exists_swap (h : φ.Serves) {ψ : Q →ᵣ R₁} {x : ℕ → R₁} (m : ∀ n, ψ.Moves (x n)) (g : 𝔖) {T : Set Site} (c : T.Countable)
    (f : ∀ s ∈ T, g s = s) : ∃ θ : A, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, ψ (φ θ) * x n = g • x n * ψ (φ θ) := by
  obtain ⟨p, l⟩ := Act.exists_frame_of_lies (z := ((x, ((↑) : T → Site)), g • x)) (lies_pair (lies_pair (Nominal.lies _)
    ⟨T, subset_univ _, c, fun g k => funext fun s => k s s.2⟩) (Nominal.lies _))
  choose u y i a e using fun n => m n p
  have a := l.of_frame (pi_apart_frame.2 a)
  have fix : g • ((↑) : T → Site) = (↑) := funext fun s => f s s.2
  obtain ⟨U, d, k, l⟩ := a.symm.exists_countable
  have lu : Lies U ((↑) : U → Site) := (GaussianFoundations.Laurent.lies_iff d).2 fun g k => funext fun s => k s s.2
  have b := lu.apart k disjoint_compl_right
  obtain ⟨r, s, t⟩ := (apart_prod.1 b).1.exists_glue (g := 1) (h := g) (by rw [one_smul, Prod.smul_mk, fix]; apart!)
  simp only [one_smul, Prod.smul_mk, fix, Prod.mk.injEq] at s t
  replace s (x) (m : x ∈ U) : r x = x := congrFun s ⟨x, m⟩
  obtain ⟨θ, j, o, w⟩ := h r (T ∪ U) u (c.union d) fun x m => m.elim (fun m => congrFun t.2 ⟨x, m⟩) (s x)
  refine ⟨θ, j, o.mono (by simp), fun n => (((isUnit_copy_iff (g := r)).2 (i n)).map ψ).mul_left_cancel ?_⟩
  have w := congrArg ψ (w n)
  have e' := congrArg (r • ·) (e n)
  simp only [map_mul, smul_mul', (l.apply n).fixed s, ← map_smul ψ, show r • x n = g • x n from congrFun t.1 n] at w e'
  rw [← mul_assoc, ← w, mul_assoc, e, ((ψ.lies (φ.lies o)).apart (l.apply n) (by grind)).comm.left_comm, w, ← mul_assoc, ← e', mul_assoc]

theorem exists_swap [HasConst A] {x : ℕ → Q} (h : ∀ n, φ.Moves (x n)) (g : 𝔖) {T : Set Site} (c : T.Countable) (f : ∀ s ∈ T, g s = s) :
    ∃ θ : A, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, φ θ * x n = g • x n * φ θ := (HasConst.serves A).exists_swap h g c f

theorem serves_iff [HasConst A] : φ.Serves ↔ ∀ x, φ.Moves x := ⟨Serves.moves, fun h g _ _ => exists_swap (fun _ => h _) g⟩

theorem moves_of_determined [HasConst A] {x : ℕ → Q} (h : ∀ n, φ.Moves (x n))
    (k : ∀ (g : 𝔖) θ, IsUnit θ → (∀ n, φ θ * x n = g • x n * φ θ) → φ θ * y = g • y * φ θ) : φ.Moves y := fun f =>
  let ⟨g, a⟩ := exists_apart_copy y f; let ⟨θ, u, _, e⟩ := exists_swap h g countable_empty (by simp); ⟨θ, _, u, a, k g θ u e⟩

theorem exists_moves [HasConst A] (φ : A →ᵣ Q) : ∃ P : NSubring Q, φ.range ≤ P ∧ ∀ x, x ∈ P ↔ φ.Moves x := by
  have b (a) : φ.Moves (φ a) := ((HasConst.serves A).moves a).map φ
  have two {x y w} (h : φ.Moves x) (k : φ.Moves y)
      (e : ∀ (g : 𝔖) θ, SemiconjBy θ x (g • x) → SemiconjBy θ y (g • y) → SemiconjBy θ w (g • w)) : φ.Moves w :=
    moves_of_determined (x := fun n => if n = 0 then x else y) (by grind) fun g _ _ k => e g _ (k 0) (k 1)
  refine ⟨⟨⟨⟨⟨⟨{x | φ.Moves x}, fun h k => two h k (by simp +contextual)⟩, by simpa using b 1⟩, fun h k => two h k (by simp +contextual), by simpa using b 0⟩,
    fun h => two h h (by simp +contextual)⟩, fun g x h f => ?_⟩, fun _ ⟨a, e⟩ => e ▸ b a, fun _ => .rfl⟩
  obtain ⟨_, ⟨u, rfl⟩, -, e⟩ := exists_swap (fun _ => h) g countable_empty (by simp)
  obtain ⟨θ, y, i, a, k⟩ := h f
  exact ⟨θ * ↑u⁻¹, y, by simpa, a, map_mul φ .. ▸ SemiconjBy.mul_left k (SemiconjBy.units_inv_symm_left (a := u.map (φ : A →* Q)) (e 0))⟩

theorem Serves.trans (h : φ.Serves) {ψ : Q →ᵣ R₁} (k : ψ.Serves) : (ψ.comp φ).Serves := fun g _ _ => h.exists_swap (fun _ => k.moves _) g
theorem Serves.hasConst [HasConst A] (h : φ.Serves) : HasConst Q := let ⟨k, _, _, s⟩ := HasConst.out (R := A); ⟨k, _, _, s.trans h⟩

theorem serves_of_subring [HasConst A] (h : ∀ P : NSubring Q, (∀ a, φ a ∈ P) → (∀ x, φ.Moves x → x ∈ P) → ∀ x, x ∈ P.toSubring) : φ.Serves :=
  let ⟨P, l, e⟩ := φ.exists_moves; serves_iff.2 fun x => (e x).1 (h P (fun a => l ⟨a, rfl⟩) (fun x => (e x).2) x)

end NHom

theorem RTensor.serves_base [HasConst A] {c : ∀ i, A →ᵣ R i} (h : ∀ i, (c i).Serves) : (base c).Serves :=
  NHom.serves_of_subring fun _ b m => mem b fun i r => m _ (by simpa using ((h i).moves r).map (inj c i))

theorem RTensor₂.inr_comp (c : A →ᵣ R₁) (d : A →ᵣ R₂) : (inr c d).comp d = (inl c d).comp c := NHom.ext (by simp)

theorem RTensor₂.serves_inl [HasConst R₁] (c : A →ᵣ R₁) {d : A →ᵣ R₂} (h : d.Serves) : (inl c d).Serves :=
  NHom.serves_of_subring fun _ b m => mem b fun r => m _ (.of_comp (ψ := c) (inr_comp c d ▸ (h.moves r).map _))

theorem RTensor₂.serves_inr [HasConst R₂] {c : A →ᵣ R₁} (d : A →ᵣ R₂) (h : c.Serves) : (inr c d).Serves :=
  NHom.serves_of_subring fun _ b m => mem (fun r => m _ (.of_comp (ψ := d) (inr_comp c d ▸ (h.moves r).map _))) b

theorem ScalarPolynomialRing.serves_C [HasConst A] : (C : A →ᵣ ScalarPolynomialRing σ A).Serves :=
  NHom.serves_of_subring fun _ b m => mem b fun i => m _ fun _ => ⟨1, X i, by simp⟩

instance ScalarPolynomialRing.hasConst [HasConst A] : HasConst (ScalarPolynomialRing σ A) := serves_C.hasConst

open Act

theorem Act.comp_toAct_apart {χ : Act Q B} {φ : A →ᵣ Q} (h : χ ⫫ z) : χ.comp φ.toAct ⫫ z := h.of (by simp +contextual)

theorem Act.Agrees.comp_hom {χ : Act Q B} {φ : R₁ →ᵣ Q} {ρ} (h : (χ.comp φ.toAct).Agrees ρ) (c : A →ᵣ R₁) : (χ.comp (φ.comp c).toAct).Agrees (ρ.comp c.toAct) :=
  h.comp_right (χ := c.toAct) (by apart) (by apart)

theorem RTensor.exists_act [Nominal B] (c : ∀ i, A →ᵣ R i) (β : Act A B) (ρ : ∀ i, Act (R i) B) (a : ∀ i, ((ρ i).comp (c i).toAct).Agrees β)
    (comm : Pairwise fun i j => (ρ i).Commutes (ρ j)) (h : β ⫫ z) (k : ρ ⫫ z) :
    ∃ τ : Act (RTensor c) B, τ ⫫ z ∧ τ 1 = β 1 ∧ (τ.comp (base c).toAct).Agrees β ∧ ∀ i, (τ.comp (inj c i).toAct).Agrees (ρ i) := by
  obtain ⟨Q, _, χ, φ₀, φ, p, j, e₀, e⟩ := exists_joint β ρ (fun i => by simpa using (a i).one)
    (fun i => commutes_of_apart (β, ρ i) fun x y d _ _ => (a i).apply_hom (a := x) (by apart!) (by apart!) ▸ ((c i).apart d).comm.map (ρ i))
    (fun i j => by obtain rfl | n := eq_or_ne i j; exacts [by simp, comm n]) h k
  have l (i) : ∀ x, φ i (c i x) = φ₀ x := DFunLike.congr_fun (hom_eq_of_agrees j ((((e i).comp_hom (c i)).trans (a i)).trans e₀.symm))
  refine ⟨χ.comp (lift φ₀ φ l).toAct, comp_toAct_apart p, by simpa using e₀.one, ?_, fun i => ?_⟩
  · convert e₀ using 1; ext; simp
  · convert e i using 1; ext; simp

theorem RTensor₂.exists_act [Nominal B] (c : A →ᵣ R₁) (d : A →ᵣ R₂) (ρ : Act R₁ B) (ρ' : Act R₂ B) (a : (ρ.comp c.toAct).Agrees (ρ'.comp d.toAct))
    (comm : ρ.Commutes ρ') (h : ρ ⫫ z) (k : ρ' ⫫ z) :
    ∃ τ : Act (RTensor₂ c d) B, τ ⫫ z ∧ τ 1 = ρ 1 ∧ (τ.comp (inl c d).toAct).Agrees ρ ∧ (τ.comp (inr c d).toAct).Agrees ρ' := by
  obtain ⟨Q, _, χ, φ, ψ, p, j, e, f⟩ := exists_joint₂ ρ ρ' (by simpa using a.one.symm) comm h k
  have l : ∀ x, φ (c x) = ψ (d x) := DFunLike.congr_fun (hom_eq_of_agrees j (((e.comp_hom c).trans a).trans (f.comp_hom d).symm))
  refine ⟨χ.comp (lift φ ψ l).toAct, comp_toAct_apart p, by simpa using e.one, ?_, ?_⟩
  · convert e using 1; ext; simp
  · convert f using 1; ext; simp

theorem ScalarPolynomialRing.exists_act [Nominal B] (ρ : Act A B) (x : σ → B) (unit : ∀ i, ρ 1 * x i = x i) (comm : ∀ i j, Commute (x i) (x j))
    (c : ∀ a i, a ⫫ ρ → a ⫫ x → Commute (ρ a) (x i)) (h : ρ ⫫ z) (k : x ⫫ z) :
    ∃ τ : Act (ScalarPolynomialRing σ A) B, τ ⫫ z ∧ τ 1 = ρ 1 ∧ (τ.comp C.toAct).Agrees ρ ∧ ∀ i, τ (X i) = x i := by
  obtain ⟨f, h, l⟩ := (h.prod k).exists_frame
  obtain ⟨l, m⟩ := lies_prod.1 l
  replace c {a} (p : a ⫫ f) (i) := c a i (l.of_frame p) (m.of_frame p)
  have fix {g : 𝔖} (k : g • f = f) : ∀ s ∈ range f, g s = s := forall_mem_range.2 (Frame.smul_eq_iff.1 k)
  obtain ⟨Q, _, χ, p, o, -, -, s, t⟩ := exists_ring (e := ρ 1) (s := ρ '' {a | a ⫫ f} ∪ range x) h (by lies_on) (.inl ⟨1, one_apart, rfl⟩)
    (by rintro _ (⟨a, -, rfl⟩ | ⟨i, rfl⟩) <;> simp [← (c one_apart _).eq, unit])
    (by rintro g k _ (⟨a, p, rfl⟩ | ⟨i, rfl⟩); exacts [.inl ⟨g • a, k ▸ Apart.smul g p, smul_eq_iff.1 (l.fixed (fix k)) a⟩, .inr ⟨i, ((m.apply i).fixed (fix k)).symm⟩])
    (by rintro S _ (⟨a, p, rfl⟩ | ⟨i, rfl⟩) _ (⟨b, q, rfl⟩ | ⟨j, rfl⟩) u w; exacts [ρ.commutes_self.of_lies l l p q u w, c p j, (c q i).symm, comm i j])
  obtain ⟨φ, e⟩ := t A ρ l rfl fun a p => .inl ⟨a, p, rfl⟩
  choose q g k _ _ u w using fun i => s _ (.inr ⟨i, rfl⟩)
  refine ⟨χ.comp (lift φ q fun g i => w i (m.apply i) g).toAct, comp_toAct_apart p, by simpa, ?_, fun i => by simp [u, (m.apply i).fixed (fix (k i))]⟩
  convert e using 1; ext; simp

theorem Act.commute_apply [Nominal B] (ρ : Act A B) {a b : A} (h : a ⫫ ρ) (k : a ⫫ ρ b) : Commute (ρ a) (ρ b) := by
  obtain ⟨g, e, m⟩ := (apart_prod.2 ⟨h, k⟩).exists_away b
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff] at e
  exact MulAction.injective g (by simpa only [smul_mul', e] using (m.comm.map ρ).eq)

theorem Act.exists_algebra [HasConst Q] (ρ : Act A Q) (h : ρ ⫫ z) :
    ∃ (R : Type) (_ : NRing R) (χ : Act R Q) (φ : A →ᵣ R) (j : Q →ᵣ R), χ ⫫ z ∧ χ 1 = ρ 1 ∧ Injective χ ∧ j.Serves ∧ φ.range ⊔ j.range = ⊤ ∧
      (χ.comp φ.toAct).Agrees ρ ∧ ∀ b, b ⫫ χ → χ (j b) = b * χ 1 := by
  obtain ⟨β, k, o, t, -⟩ := exists_of_partial (· * ρ 1) h (fun g e a _ => by rw [smul_mul', ← smul_eq_iff.1 e, smul_one]) (by simp [add_mul])
    fun a b _ _ => by rw [(show ρ 1 ⫫ b by apart).comm.mul_mul_mul_comm, one_mul_apply]
  obtain ⟨R, _, χ, φ, j, p, i, top, e, f⟩ : ∃ (R : Type) (_ : NRing R) (χ : Act R Q) (φ : A →ᵣ R) (j : Q →ᵣ R), χ ⫫ z ∧ Injective χ ∧
      φ.range ⊔ j.range = ⊤ ∧ (χ.comp φ.toAct).Agrees ρ ∧ (χ.comp j.toAct).Agrees β := by
    obtain ⟨R, _, χ, φ, j, p, i, e⟩ := exists_joint₂ ρ β (by simpa using o) (commutes_of_apart (ρ, β) fun a b _ _ _ =>
      t b (by apart!) (by apart!) ▸ (show ρ a ⫫ b by apart!).comm.mul_right ((Commute.one_right a).map ρ)) h k
    let P := φ.range ⊔ j.range
    refine ⟨P, inferInstance, χ.comp P.incl.toAct, φ.codRestrict P fun a => le_sup_left (a := φ.range) ⟨a, rfl⟩,
      j.codRestrict P fun a => le_sup_right (b := j.range) ⟨a, rfl⟩, comp_toAct_apart p, i.comp Subtype.val_injective, eq_top_iff.2 (le_of_forall_ge fun N l x _ => ?_), e⟩
    rw [sup_le_iff] at l
    obtain ⟨y, e⟩ := sup_le (a := φ.range) (b := j.range) (c := (P.incl.comp N.incl).range) (fun _ ⟨a, e⟩ => ⟨⟨_, l.1 ⟨a, rfl⟩⟩, e⟩) (fun _ ⟨a, e⟩ => ⟨⟨_, l.2 ⟨a, rfl⟩⟩, e⟩) x.2
    exact (Subtype.ext e : y.1 = x) ▸ y.2
  have one : χ 1 = ρ 1 := by simpa using e.one
  have base (b) (m : b ⫫ χ) : χ (j b) = b * χ 1 := by
    obtain ⟨g, u, w⟩ := m.exists_away (χ, ρ, β)
    apply MulAction.injective g
    simp only [smul_mul', ← smul_eq_iff.1 u, ← map_smul j, smul_one]
    rw [f.apply_hom (by apart!) (by apart!), t _ (by apart!) (by apart!), one]
  refine ⟨R, _, χ, φ, j, p, one, i, NHom.serves_of_subring fun P b m x => (top ▸ sup_le ?_ fun _ ⟨a, e⟩ => e ▸ b a : ⊤ ≤ P) trivial, top, e, base⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨F, l⟩ := exists_frame χ
  obtain ⟨g, d⟩ := exists_apart_copy (φ a) F
  refine (P.smul_mem_iff (g := g) (a := φ a)).1 (m _ fun G => ?_)
  generalize g • φ a = r at d
  obtain ⟨g, u, w⟩ := d.exists_away G
  replace u : ∀ s ∈ range F, g s = s := forall_mem_range.2 (Frame.smul_eq_iff.1 u)
  obtain ⟨θ, n, o, s⟩ := HasConst.serves Q g _ (fun _ => χ r) (countable_range F) u
  have o := l.of_frame (apart_frame_iff.2 o)
  refine ⟨θ, _, n, w, i ?_⟩
  rw [map_mul, map_mul, base θ o, mul_assoc, one_mul_apply, (show θ ⫫ χ 1 by apart).comm.eq, ← mul_assoc, apply_mul_one, smul_eq_iff.1 (l.fixed u)]
  exact s 0

end QuaternionForms
