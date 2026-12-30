import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Operators
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.RuzsaCovering

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent MulOpposite
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {F E γ : Type} [OpField F] [VField E] [MulAction 𝔖 γ] {θ : Far.Pos} {δ δ' ε : ℝ} {B B' : (lin E).Sub Unit} {Z Z' P P' P'' : Set E} {w w' z : E} {S T : Set Site}

def Sits (S : Set Site) (X : Set F) : Prop := ∀ x ∈ X, Lies S x

namespace Sits
variable {X Y : Set F}

theorem mono (h : Sits S X) (l : S ⊆ T) : Sits T X := fun x m => (h x m).mono l
theorem union (h : Sits S X) (k : Sits S Y) : Sits S (X ∪ Y) := fun x m => m.elim (h x) (k x)
theorem mul (h : Sits S X) (k : Sits S Y) : Sits S (X * Y) := Set.forall_mem_image2.2 fun x m y n => lies_mul (h x m) (k y n)
theorem single {x : F} (h : Lies S x) : Sits S {x} := fun _ e => e ▸ h
theorem one : Sits S (1 : Set F) := single (.of_fixed smul_one)
theorem empty : Sits S (∅ : Set F) := nofun
theorem val (h : Sits S X) (f : X.Finite) : Lies S (Subtype.val : X → F) := (Dense.lies_val f.countable).2 h
theorem image {F' : Type} [OpField F'] (h : Sits S X) (φ : F →ₒ F') : Sits S (φ '' X) := Set.forall_mem_image.2 fun x m => (OpHom.lies_iff _).2 (h x m)

end Sits

theorem exists_sits {X : Set F} (f : X.Finite) : ∃ S : Set Site, S.Countable ∧ Sits S X :=
  have := f.to_subtype; (exists_lies (Subtype.val : X → F)).imp fun _ h => ⟨h.1, fun x m => h.2.apply ⟨x, m⟩⟩

theorem excess_top_sup_eq_mul (a : Lies S B) (b : Lies Sᶜ B') : exc ⊤ (B ⊔ B') = exc ⊤ B * exc ⊤ B' := by simp [exc, Indep.rk_sup ⟨S, a, b⟩]

theorem lies_sup (a : Lies S B) (b : Lies T B') : Lies (S ∪ T) (B ⊔ B') := (On (S ∪ T)).sup (a.mono Set.subset_union_left) (b.mono Set.subset_union_right)

theorem left_mul_le {b : E} (a : B ⫫ z) (l : ran b ≤ B) : ran (z * b) ≤ B := ran_le.2 (Converse.left_mem a (ran_le.1 l))

section
variable {A : Type} [Ring A] [Module A F] [SMulCommClass F A F] {X Y : Set F} {a b : F}

theorem mul_span {M : Submodule A F} (m : b ∈ span A Y) (h : ∀ y ∈ Y, a * y ∈ M) : a * b ∈ M := (span_le (p := M.comap (DistribSMul.toLinearMap A F a))).2 h m

theorem span_mul (m : a ∈ span A X) (n : b ∈ span A Y) (h : ∀ x ∈ X, Commute x b) : b * a ∈ span A (X * Y) :=
  mul_span m fun x k => (h x k).eq ▸ mul_span n fun _ l => subset_span (Set.mul_mem_mul k l)

end

variable (θ B w) in
def low : Submodule (𝒪 E)ᵐᵒᵖ E where
  carrier := {z | ∃ x b, ran b ≤ B ∧ θ.1 ≤ v (z - (b + w * x))}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨x, b, l, h⟩ ⟨y, c, m, k⟩ => ⟨x + y, b + c, ran_add_le l m, (le_v_add h k).trans_eq (congrArg _ (by noncomm_ring))⟩
  smul_mem' := fun c z ⟨x, b, l, h⟩ => ⟨x * c.unop, b * c.unop, (ran_mul_le ..).trans l, (h.trans (v_le_mul_right c.unop.v_nonneg _)).trans_eq
    (congrArg _ (by change _ = z * (c.unop : E) - _; noncomm_ring))⟩

theorem low_mono (h : w' ∣ w) : low θ B w ≤ low θ B w' := fun _ ⟨x, k⟩ => let ⟨c, e⟩ := h; ⟨c * x, by rwa [← mul_assoc, ← e]⟩

def Faint (θ : Far.Pos) (B : (lin E).Sub Unit) (δ : ℝ) (Z : Set E) : Prop := ∃ w : E, ‖w‖ ≤ δ * exc ⊤ B ∧ Z ⊆ low θ B w

namespace Faint

theorem mono (l : δ ≤ δ') (s : Z' ⊆ span (𝒪 E)ᵐᵒᵖ Z) : Faint θ B δ Z → Faint θ B δ' Z' :=
  .imp fun _ h => ⟨h.1.trans (mul_le_mul_of_nonneg_right l (exc_nonneg ..)), s.trans (span_le.2 h.2)⟩

theorem subset (h : Faint θ B δ Z) (s : Z' ⊆ Z) : Faint θ B δ Z' := h.mono le_rfl (s.trans subset_span)

theorem weaken (h : Faint θ B δ Z) (l : δ ≤ δ') : Faint θ B δ' Z := h.mono l subset_span

theorem empty : Faint θ B 0 ∅ := ⟨0, by simp⟩

theorem of_dvd (h : ∀ z ∈ Z, w ∣ z) : Faint θ ⊥ ‖w‖ Z := ⟨w, by simp [exc], fun z m => (h z m).imp fun x e => ⟨0, by simp [e]⟩⟩

theorem one : Faint θ B 1 Z := by
  obtain ⟨e, eq, h⟩ := Converse.exists_line B
  change ran e = B at eq
  have i : e * e = e := (h _).1 (ran_le.1 eq.le)
  exact ⟨1 - e, by simp [exc, ← eq, rank_one_sub i], fun z _ => ⟨z, e * z, (ran_mul_le ..).trans eq.le, by simp [sub_mul]⟩⟩

theorem union : Faint θ B δ Z → Faint θ B δ' Z' → Faint θ B (δ + δ') (Z ∪ Z') := fun ⟨w, n, h⟩ ⟨w', n', h'⟩ =>
  (Variety.exists_gcd w w').imp fun _ ⟨a, b, l⟩ => ⟨by linarith, Set.union_subset (h.trans (low_mono ⟨_, a.symm⟩)) (h'.trans (low_mono ⟨_, b.symm⟩))⟩

theorem add (h : Faint θ B δ Z) (k : Faint θ B δ' Z') : Faint θ B (δ + δ') (Z + Z') :=
  (h.union k).mono le_rfl (Set.add_subset_iff.2 fun _ m _ n => add_mem (subset_span (.inl m)) (subset_span (.inr n)))

theorem left (a : B ⫫ z) (i : 0 ≤ v z) : Faint θ B δ Z → Faint θ B δ ((z * ·) '' Z) := fun ⟨w, n, h⟩ => ⟨z * w, (rank_mul_le_right ..).trans n, Set.image_subset_iff.2 fun _ m =>
  let ⟨x, b, l, k⟩ := h m; ⟨x, z * b, left_mul_le a l, (k.trans (v_le_mul_left i _)).trans_eq (congrArg _ (by noncomm_ring))⟩⟩

theorem copy (g : 𝔖) : Faint θ B δ Z → Faint θ (g • B) δ ((g • ·) '' Z) := fun ⟨w, n, h⟩ => ⟨g • w, by simpa [exc, Converse.rk_smul] using n, Set.image_subset_iff.2 fun z m =>
  let ⟨x, b, l, k⟩ := h m; ⟨g • x, g • b, ran_le.2 (Converse.mem_smul.2 (by simpa [Pi.smul_def] using ran_le.1 l)), by rwa [← smul_mul', ← smul_add, ← smul_sub, v_smul]⟩⟩

theorem exists_apart {c : γ} (f : Z.Finite) (a : (B, (Subtype.val : Z → E)) ⫫ c) : Faint θ B δ Z →
    ∃ (w : E) (x b : Z → E), (w, x, b) ⫫ c ∧ ‖w‖ ≤ δ * exc ⊤ B ∧ ∀ z, ran (b z) ≤ B ∧ θ.1 ≤ v (z - (b z + w * x z)) := by
  rintro ⟨w, n, h⟩
  have := f.to_subtype
  choose x b l k using fun z : Z => h z.2
  obtain ⟨g, e, a⟩ := a.exists_copy (w, x, b)
  obtain ⟨(e : g • B = B), (e' : g • Subtype.val = _)⟩ := Prod.ext_iff.1 e
  refine ⟨g • w, g • x, g • b, a, by simpa, fun z => ⟨e ▸ ran_le.2 (Converse.mem_smul.2 (by simpa [Pi.smul_def] using ran_le.1 (l z))), ?_⟩⟩
  have := k z
  rwa [← v_smul g, smul_sub, show g • z.1 = z from congrFun e' z, smul_add, smul_mul'] at this

theorem mul (h : Faint θ B δ Z) (h' : Faint θ B' δ' Z') (f : Z.Finite) (f' : Z'.Finite) (i : Z ⊆ integers E) (i' : Z' ⊆ integers E) (o : Lies S B) (o' : Lies Sᶜ B')
    (s : Sits S Z) (s' : Sits Sᶜ Z') : Faint θ (B ⊔ B') (δ * δ') (Z * Z') := by
  have a : (B, (Subtype.val : Z → E)) ⫫ (B', (Subtype.val : Z' → E)) := ⟨S, lies_prod.2 ⟨o, s.val f⟩, lies_prod.2 ⟨o', s'.val f'⟩⟩
  obtain ⟨w, x, b, p, n, k⟩ := h.exists_apart f a
  obtain ⟨w', x', b', p', n', k'⟩ := h'.exists_apart f' p.symm
  simp only [prod_apart, apart_prod] at p'
  obtain ⟨⟨ww, -, bw⟩, ⟨wx, -, bx⟩, -⟩ := p'
  refine ⟨w * w', ?_, Set.mul_subset_iff.2 fun z m z' m' => ?_⟩
  · rw [(OpField.tensor ww.symm).2, excess_top_sup_eq_mul o o', mul_mul_mul_comm]; exact mul_le_mul n n' (norm_nonneg _) ((norm_nonneg _).trans n)
  lift z to Z using m; lift z' to Z' using m'
  have z0 := (EReal.coe_nonneg.2 θ.2.le).trans (k z).2
  refine ⟨x z * x' z', b z * (b' z' + w' * x' z') + b' z' * (w * x z), ran_add_le ((ran_mul_le ..).trans ((k z).1.trans le_sup_left)) ((ran_mul_le ..).trans ((k' z').1.trans le_sup_right)),
    (le_v_add ((k z).2.trans (v_le_mul_right (i' z'.2) _)) ((k' z').2.trans (v_le_mul_left ((integers E).sub_mem (i z.2) z0) _))).trans_eq (congrArg _ ?_)⟩
  rw [((bw.apply z').commute.mul_right ((bx.apply z').symm.apply z).symm.commute).eq, (wx.symm.apply z).symm.commute.mul_mul_mul_comm]; noncomm_ring

theorem widen (h : Faint θ B δ Z) (f : Z.Finite) (i : Z ⊆ integers E) (o : Lies S B) (o' : Lies Sᶜ B') (s : Sits S Z) : Faint θ (B ⊔ B') δ Z := by
  simpa using h.mul (one (Z := 1)) f Set.finite_one i (Set.one_subset.2 (integers E).one_mem) o o' s .one

end Faint

def Onto (θ : Far.Pos) (B : (lin E).Sub Unit) (δ : ℝ) (P : Set E) : Prop := ∃ o ∈ span (𝒪 E)ᵐᵒᵖ P, Faint θ B δ {1 - o}

theorem span_int (i : P ⊆ integers E) (m : z ∈ span (𝒪 E)ᵐᵒᵖ P) : z ∈ integers E := by
  induction m using Submodule.span_induction with
  | mem _ m => exact i m
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact mul_mem a c.unop.2

namespace Onto

theorem mono (l : δ ≤ δ') (s : P ⊆ span (𝒪 E)ᵐᵒᵖ P') : Onto θ B δ P → Onto θ B δ' P' := .imp fun _ h => ⟨span_le.2 s h.1, h.2.weaken l⟩

theorem none : Onto θ B 1 P := ⟨0, zero_mem _, .one⟩

theorem one : Onto θ B 0 1 := ⟨1, subset_span rfl, Faint.empty.mono le_rfl (by simp)⟩

theorem exists_off (f : P.Finite) (c : S.Countable) (o : Lies Sᶜ B) (s : Sits Sᶜ P) : Onto θ B δ P → ∃ o ∈ span (𝒪 E)ᵐᵒᵖ P, Lies Sᶜ o ∧ Faint θ B δ {1 - o} := by
  rintro ⟨z, m, h⟩
  obtain ⟨g, e, l⟩ := (lies_prod.2 ⟨o, s.val f⟩).exists_copy c (Nominal.lies z)
  obtain ⟨(e : g • B = B), (e' : g • Subtype.val = _)⟩ := Prod.ext_iff.1 e
  refine ⟨g • z, ?_, l, by simpa [e, smul_sub] using h.copy g⟩
  clear h l
  induction m using Submodule.span_induction with
  | mem z m => exact subset_span (Set.mem_of_eq_of_mem (congrFun e' ⟨z, m⟩) m)
  | zero => simp
  | add _ _ _ _ a b => rw [smul_add]; exact add_mem a b
  | smul c z _ a => exact Set.mem_of_eq_of_mem (smul_mul' g z c.unop) (Submodule.smul_mem _ (op (g • c.unop)) a)

theorem step (h : Onto θ B ε P) (h' : Onto θ B' δ P') (h'' : Onto θ B' δ' P'') (f : P.Finite) (f' : P'.Finite) (f'' : P''.Finite) (i : P ⊆ integers E) (i' : P' ⊆ integers E)
    (i'' : P'' ⊆ integers E) (c : S.Countable) (o : Lies Sᶜ B) (o' : Lies S B') (s : Sits Sᶜ P) (s' : Sits S P') (s'' : Sits S P'') : Onto θ (B ⊔ B') (δ + δ' * ε) (P * P' ∪ P'') := by
  obtain ⟨z, m, l, k⟩ := h.exists_off f c o s
  obtain ⟨T, sub, c, l⟩ := (lies_prod.2 ⟨l, lies_prod.2 ⟨o, s.val f⟩⟩).exists_countable
  rw [Set.subset_compl_comm] at sub
  simp only [lies_prod] at l
  replace o' := o'.mono sub
  obtain ⟨x, mx, lx, kx⟩ := h'.exists_off f' c o' (s'.mono sub)
  obtain ⟨y, my, ly, ky⟩ := h''.exists_off f'' c o' (s''.mono sub)
  have int {x : E} (h : x ∈ integers E) : {1 - x} ⊆ (integers E : Set E) := Set.singleton_subset_iff.2 (sub_mem (one_mem _) h)
  have on {S} {x : E} (h : Lies S x) : Sits S {1 - x} := .single (h.of fun g e => by simp [smul_sub, e])
  have a := kx.mul (.one (B := B) (Z := {z})) (by simp) (by simp) (int (span_int i' mx)) (by simpa using span_int i m) o' (by simpa using l.2.1) (on lx) (.single (by simpa using l.1))
  have b := ky.mul k (by simp) (by simp) (int (span_int i'' my)) (int (span_int i m)) o' (by simpa using l.2.1) (on ly) (on (by simpa using l.1))
  rw [sup_comm]; rw [mul_one] at a
  refine ⟨x * z + y * (1 - z), add_mem (Submodule.span_mono Set.subset_union_left (span_mul m mx fun p k => Apart.commute ⟨T, l.2.2.apply ⟨p, k⟩, lx⟩))
    (Submodule.smul_mem _ (op (𝒪.mk (1 - z) (int (span_int i m) rfl))) (Submodule.span_mono Set.subset_union_right my)), (a.add b).subset ?_⟩
  simp only [Set.singleton_mul_singleton, Set.singleton_add_singleton, Set.singleton_subset_singleton]; noncomm_ring

end Onto

end FormsAsCovers.Blur.Thick.Rules
