import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.RightIdeals

noncomputable section
namespace QuaternionForms.Green
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {α γ : Type*} [MulAction 𝔖 α] [MulAction 𝔖 γ] [Nominal α] {R R' R'' B E κ κ' : Type} [NRing R] [NRing R'] [NRing R''] [NRing B] [VField E]

def far : Filter α where
  sets := {s | ∃ z : Frame, ∀ a, a ⫫ z → a ∈ s}
  univ_sets := ⟨default, by simp⟩
  sets_of_superset h l := h.imp fun _ h a k => l (h a k)
  inter_sets := fun ⟨z, h⟩ ⟨w, k⟩ => (exists_frame (z, w)).imp fun _ l a m => (apart_prod.1 (l.of_frame m)).imp (h a) (k a)

omit [Nominal α] in
theorem far_of_lies {S} {z : γ} (l : Lies S z) : ∀ᶠ a : α in far, a ⫫ z := (Act.exists_frame_of_lies l).imp fun _ l _ => l.of_frame

omit [Nominal α] in
theorem far_apart [Nominal γ] (z : γ) : ∀ᶠ a : α in far, a ⫫ z := far_of_lies (Nominal.lies z)

theorem far_hom {p : R' → Prop} (h : ∀ᶠ a in far, p a) (φ : R →ᵣ R') : ∀ᶠ a in far, p (φ a) := Exists.imp (fun _ h _ k => h _ (φ.apart k)) h

theorem far_copy {p : α → Prop} (h : ∀ᶠ a in far, p a) (a : α) : ∃ g : 𝔖, p (g • a) :=
  let ⟨z, h⟩ := h; (exists_apart_copy a z).imp fun _ => h _

theorem far_one {p : R → Prop} (h : ∀ᶠ a in far, p a) : p 1 := by simpa using far_copy h 1

theorem far_induction (φ : R' →ᵣ R) (ψ : R'' →ᵣ R) (gen : ∀ Q : Subring R, (∀ a, φ a ∈ Q) → (∀ a, ψ a ∈ Q) → ∀ r, r ∈ Q) (Q : Subring R)
    (h : ∀ᶠ a in far, φ a ∈ Q) (k : ∀ᶠ a in far, ψ a ∈ Q) : ∀ᶠ r in far, r ∈ Q := by
  have f {A : Type} [NRing A] (φ : A →ᵣ R) : (∀ᶠ a in far, φ a ∈ Q) → ∀ᶠ r in far, r ∈ range φ → r ∈ Q := Exists.imp fun z h => by
    rintro _ p ⟨a, rfl⟩
    obtain ⟨b, e, p⟩ := φ.exists_preimage_apart p
    exact e ▸ h b p
  obtain ⟨z, h⟩ := (f φ h).and (f ψ k)
  refine ⟨z, fun r p => Subring.closure_le.2 (fun b m => m.1.elim (h b m.2).1 (h b m.2).2) (Act.mem_closure_apart (s := range φ ∪ range ψ) ?_
    (gen _ (fun a => Subring.subset_closure (by simp)) (fun a => Subring.subset_closure (by simp)) r) p)⟩
  rintro g _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  exacts [.inl ⟨g • a, by simp⟩, .inr ⟨g • a, by simp⟩]

structure Jets (ρ : Act R B⟦X⟧) (I : RIdeal B⟦X⟧) (τ : Act R B) (J : B⟦X⟧ →ₗ[Bᵐᵒᵖ] κ → B) : Prop where
  eq_zero (f) : J f = 0 ↔ f ∈ I
  onto (r : κ → B) : ∃ f, ∀ l, J f l = τ 1 * r l
  act : ∀ᶠ a in far, ∀ f l, J (ρ a * f) l = τ a * J f l

variable [Fintype κ] [Fintype κ']

def jet {I : RIdeal B⟦X⟧} {p : κ → B} {b} (h : IsBasisMod C I p b) (u : κ → κ → B) : B⟦X⟧ →ₗ[Bᵐᵒᵖ] κ → B := Mx.lin (.of fun l i => u i l) ∘ₗ remainderLinearMap h

theorem jet_apply {I : RIdeal B⟦X⟧} {p : κ → B} {b} (h : IsBasisMod C I p b) (u f l) : jet h u f l = ∑ i, u i l * h.rem f i := rfl

structure IsUnits [DecidableEq κ] (u : κ → κ → B) : Prop where
  mul (i j k l) : u i j * u k l = if j = k then u i l else 0
  sum : ∑ i, u i i = 1

theorem IsUnits.map [DecidableEq κ] {u : κ → κ → B} (h : IsUnits u) (φ : B →ᵣ R) : IsUnits fun i j => φ (u i j) :=
  ⟨by simp [← map_mul, h.mul, apply_ite φ], by rw [← map_sum, h.sum, map_one]⟩

theorem exists_units (k : Type) [OpField k] [Nominal γ] (m : ℕ) (z : γ) : ∃ u : Fin (m + 1) → Fin (m + 1) → k, IsUnits u ∧ u ⫫ z := by
  obtain ⟨d, i, r⟩ := exists_idempotent (R := k) (r := (m + 1 : ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by simp))
  obtain ⟨g, a⟩ := exists_apart_copy d z
  obtain ⟨x, y, ⟨h, o, e⟩, a⟩ := Act.exists_pieces (n := m + 1) (by rw [← smul_mul', i]) (by simp [r]; field_simp) a
  refine ⟨fun i j => x i * y j, ⟨fun i j k l => ?_, o⟩, a.of (by simp +contextual [funext_iff])⟩
  rw [mul_assoc, ← mul_assoc (y j), h]; split <;> simp [e]

theorem exists_jets [DecidableEq κ] {I : RIdeal B⟦X⟧} {p : κ → B} {b} (h : IsBasisMod C I p b) {u : κ → κ → B} (U : IsUnits u) (ρ : Act R B⟦X⟧) [ρ.Unital]
    (s : ∀ᶠ a in far, ρ a ∈ RIdeal.stab I) (k : (ρ, I, p, b) ⫫ u) : ∃ τ : Act R B, τ 1 = ∑ i, u i i * p i ∧ Jets ρ I τ (jet h u) := by
  obtain ⟨A, a, o, e⟩ := h.exists_act (by simp) (let ⟨z, s⟩ := s; Act.preserves_of_apart z s) k
  obtain ⟨τ, -, t⟩ := A.exists_packed U.mul a.symm apart_unit apart_unit
  have one : τ 1 = ∑ i, u i i * p i := by simp [t, o, Matrix.diagonal_apply]
  have c {x : B} (a : x ⫫ u) (i j k l y) : u i j * (x * (u k l * y)) = if j = k then u i l * (x * y) else 0 := by
    rw [((a.symm.apply k).apply l).symm.comm.left_comm, ← mul_assoc, U.mul, ite_mul, zero_mul]
  refine ⟨τ, one, fun f => ?_, fun r => ⟨comb b fun i => ∑ l, u l i * r l, fun l => ?_⟩, ?_⟩
  · rw [← h.rem_eq_zero]
    refine ⟨fun z => funext fun i => ?_, fun z => funext fun l => by simp [jet_apply, z]⟩
    have : ∑ l, u l i * jet h u f l = h.rem f i := by simp [jet_apply, Finset.mul_sum, ← mul_assoc, U.mul, ← Finset.sum_mul, U.sum]
    simp [← this, z]
  · have a i : p i ⫫ u := (prod_apart.1 (prod_apart.1 (prod_apart.1 k).2).2).1.apply i
    simp [jet_apply, rem_comb, Finset.mul_sum, c (a _), one, Finset.sum_mul, mul_assoc]
  · filter_upwards [s, far_of_lies k.exists_frame.choose_spec.2, far_apart τ, far_apart A, far_apart u] with x s h₁ h₂ h₃ h₄ f l
    have a i j : A x i j ⫫ u := (Act.apply_apart a h₄).entry i j
    simp only [jet_apply, h.rem_stab s, ← e x h₁ h₃, t x h₂ h₃ h₄, Finset.sum_mul, mul_assoc]
    simp [Finset.mul_sum, c (a _ _), Matrix.mulVec, dotProduct]

namespace Jets

variable {ρ : Act R (𝒪 E)⟦X⟧} {I I' : RIdeal (𝒪 E)⟦X⟧} {τ τ' : Act R (𝒪 E)} {J : (𝒪 E)⟦X⟧ →ₗ[(𝒪 E)ᵐᵒᵖ] κ → 𝒪 E} {J' : (𝒪 E)⟦X⟧ →ₗ[(𝒪 E)ᵐᵒᵖ] κ' → 𝒪 E}

omit [Fintype κ] in
theorem exists_vector (h : Jets ρ I τ J) : ∃ f, (∀ l, J f l = τ 1) ∧ ∀ᶠ a in far, ∀ l, J (ρ a * f) l = τ a :=
  (h.onto 1).imp fun f e => ⟨by simpa using e, h.act.mono fun a k l => by simp [k, e]⟩

omit [Fintype κ] in
theorem scalar [Nonempty κ] (h : Jets ρ I τ J) (φ : 𝒪 E →ᵣ R) (k : ∀ᶠ c in far, ρ (φ c) = C c) : ∀ᶠ c in far, τ (φ c) = c * τ 1 := by
  obtain ⟨f, o, e⟩ := h.exists_vector
  filter_upwards [k, far_hom e φ, far_apart f, far_apart (τ 1)] with c k e p q
  obtain ⟨l⟩ := ‹Nonempty κ›
  rw [← e l, k, (show C c ⫫ f by apart).comm, q.comm, ← o l, ← MulOpposite.unop_op c, ← op_smul, map_smul]; rfl

variable [ρ.Unital]

omit [Fintype κ] in
theorem one_mul (h : Jets ρ I τ J) (f l) : τ 1 * J f l = J f l := by simpa using (far_one h.act f l).symm

theorem len_eq (h : Jets ρ I τ J) : ∀ᶠ a in far, SLen ⊤ (I ⊔ img (ρ a)) = Fintype.card κ * len (τ.pad a : E) := h.act.mono fun a k => by
  have e : sub (I ⊔ img (ρ a)) = (Submodule.pi univ fun _ => img (τ a)).comap J := by
    ext f
    simp only [sup_comm I, mem_sub, mem_img_sup, ← h.eq_zero, Submodule.mem_comap, Submodule.mem_pi, mem_img, map_sub, sub_eq_zero, funext_iff, k]
    refine ⟨fun ⟨x, e⟩ l _ => ⟨_, e l⟩, fun e => ?_⟩
    choose r e using fun l => e l trivial
    exact (h.onto r).imp fun x i l => by simp [i, e, ← mul_assoc]
  have r : J.range = .pi univ fun _ => img (τ 1) := by
    refine le_antisymm ?_ fun r m => (h.onto r).imp fun f e => funext fun l => (e l).trans ((mem_img_idem (by simp)).1 (m l trivial))
    rintro _ ⟨f, rfl⟩ l -
    exact mem_img.2 ⟨_, (h.one_mul f l).symm⟩
  have c : RIdeal.colon (img (τ a)) (τ 1) = img (τ.pad a) := by
    refine le_antisymm (fun x m => ?_) (by simp)
    obtain ⟨y, e⟩ := mem_img.1 (RIdeal.mem_colon.1 m)
    exact mem_img.2 ⟨τ 1 * y + (1 - τ 1) * x, by simp only [mul_add, ← mul_assoc, mul_sub, Act.pad_mul_unit, ← e]; simp [Act.pad, sub_mul]⟩
  rw [along_eq, sub_top, e, ← Gauge.range_left, r, Gauge.pi]
  simp [Gauge.img_left, c]

theorem isUnit_pad [Nonempty κ] (h : Jets ρ I τ J) (k : Jets ρ I' τ' J') (o : τ'.measure ⟂ₘ τ.measure) :
    ∀ᶠ b in far, I' ≤ img (ρ b) ⊔ I → IsUnit (τ.pad b : E) := h.act.mono fun b e le => by
  classical
  obtain ⟨τ₁, τ₂, d, ⟨x, hx⟩, ⟨y, hy⟩, -⟩ := τ.exists_isSummandQuotient (f := τ b) (z := b) (by simp)
    (fun a p => ⟨τ a, by exact_mod_cast (p.comm.map τ).eq⟩) apart_unit apart_unit
  have z : τ₂ 1 * τ b = 0 := by ext; rw [𝒪.coe_mul, hx, ← mul_assoc, ← 𝒪.coe_mul, d.quot_mul_sub]; simp
  obtain ⟨l⟩ := ‹Nonempty κ›
  choose s hs using fun i => k.onto (Pi.single i 1)
  have row f : τ₂ 1 * J f l = ∑ i, τ₂ 1 * J (s i) l * J' f i := by
    obtain ⟨q, m⟩ := mem_img_sup.1 (le ((k.eq_zero (f - ∑ i, MulOpposite.op (J' f i) • s i)).1 (funext fun j => by simp [hs, Pi.single_apply, k.one_mul])))
    simpa [e, ← mul_assoc, z, mul_sub, sub_eq_zero, Finset.mul_sum] using congrArg (τ₂ 1 * · l) ((h.eq_zero _).2 m)
  have zero i : τ₂ 1 * J (s i) l = 0 := by
    have m : τ'.Maps τ₂ (τ₂ 1 * J (s i) l) := ⟨by simp [← mul_assoc], show ∀ᶠ a in far, _ by
      filter_upwards [h.act, k.act, show ∀ᶠ a in far, _ from d.quot.exists_frame] with a h k q
      rw [← mul_assoc, q, mul_assoc, ← h, row]; simp [k, hs, Pi.single_apply]⟩
    exact 𝒪.ext (m.gen.eq_zero (o.mono le_rfl (d.measure ▸ Measure.le_add_left le_rfl)))
  obtain ⟨f, one, -⟩ := h.exists_vector
  have : τ₂ 1 = 0 := by simpa [one, zero, d.quot.right] using row f
  have : τ₁ 1 = τ 1 := by simpa [this] using d.add
  refine isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm ?_)
  rw [Act.rank_pad, ← this, hy]; linarith [rank_mul_le_left (τ b : E) y]

end Jets
end QuaternionForms.Green
