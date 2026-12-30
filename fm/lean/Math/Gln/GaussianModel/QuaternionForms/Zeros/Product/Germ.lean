import Gln.GaussianModel.QuaternionForms.Rings.Tensor.Results
import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Main

noncomputable section
namespace QuaternionForms.Products
open GaussianFoundations.Laurent Set Function

variable {A A' R D D' D'' J : Type} [NRing A] [NRing A'] [NRing R] [NRing D] [NRing D'] [NRing D''] {γ : Type*} [MulAction 𝔖 γ] {z : γ} {g : 𝔖}

section
variable [Finite J] {α β : J → Type} [∀ j, MulAction 𝔖 (α j)] [∀ j, Nominal (α j)] [∀ j, MulAction 𝔖 (β j)] [∀ j, Nominal (β j)]
  {x y : ∀ j, α j}

theorem glue (p : Pairwise fun i j => x i ⫫ x j) (q : Pairwise fun i j => y i ⫫ y j) (e : ∀ j, ∃ g : 𝔖, y j = g • x j) :
    ∃ g : 𝔖, ∀ j, y j = g • x j := by
  choose g e using e
  obtain ⟨k, h⟩ := (separate_iff.2 p).exists_glue (g := g) (separate_iff.2 (by simpa only [e] using q))
  exact ⟨k, fun j => by rw [e, h]⟩

theorem spread (p : Pairwise fun i j => x i ⫫ x j) (w : ∀ j, β j) :
    ∃ g : J → 𝔖, (∀ j, g j • x j = x j) ∧ Pairwise fun i j => g i • w i ⫫ g j • w j := by
  obtain ⟨h, s, -⟩ := exists_separate_copies (fun j => (x j, w j)) ()
  have t := s.pairwise
  simp only [Pairwise, Prod.smul_mk, prod_apart, apart_prod] at t
  obtain ⟨k, e⟩ := glue (x := fun j => h j • x j) (fun i j n => (t n).1.1) p fun j => ⟨(h j)⁻¹, by simp⟩
  exact ⟨fun j => k * h j, fun j => by rw [mul_smul, ← e], fun i j n => by simpa [mul_smul] using (t n).2.2⟩

end

theorem fresh_off {α : Type*} [MulAction 𝔖 α] [Nominal α] {f : Frame} (l : Lies (range f) z) {n} {a : α} : fresh f n a ⫫ z :=
  l.of_frame (fresh_apart ..)

variable (A D) in
def agreeSetoid : Setoid {ρ : Act A D // ρ.Unital} := ⟨fun ρ τ => ρ.1.Agrees τ.1, fun _ => .refl _, .symm, .trans⟩

variable (A D) in
def Germ : Type := Quotient (agreeSetoid A D)

def germ (ρ : Act A D) [h : ρ.Unital] : Germ A D := ⟦⟨ρ, h⟩⟧

instance unital_smul (ρ : Act A D) [ρ.Unital] : (g • ρ).Unital := ⟨by simp [Act.smul_apply]⟩

variable {ρ τ : Act A D} [ρ.Unital] [τ.Unital]

theorem germ_eq : germ ρ = germ τ ↔ ρ.Agrees τ := Quotient.eq (r := agreeSetoid A D)
theorem germ_congr [Nominal γ] (z : γ) (h : ∀ a, a ⫫ z → ρ a = τ a) : germ ρ = germ τ := germ_eq.2 (Act.agrees_of_apart z h)

theorem germ_eq_frame : germ ρ = germ τ ↔ ∃ z : Frame, ∀ a, a ⫫ z → ρ a = τ a := by
  refine ⟨fun h => ?_, fun ⟨z, h⟩ => germ_congr z h⟩
  obtain ⟨f, l⟩ := exists_frame (ρ, τ)
  exact ⟨f, fun a p => germ_eq.1 h ((lies_prod.1 l).1.of_frame p) ((lies_prod.1 l).2.of_frame p)⟩

namespace Germ

@[elab_as_elim, induction_eliminator] theorem ind {P : Germ A D → Prop} (mk : ∀ (ρ : Act A D) [ρ.Unital], P (germ ρ)) (x) : P x :=
  Quotient.ind (s := agreeSetoid A D) (motive := P) (fun ρ => @mk ρ.1 ρ.2) x

instance : SMul 𝔖 (Germ A D) :=
  ⟨fun g => Quotient.map (sa := agreeSetoid A D) (sb := agreeSetoid A D) (fun ρ => have := ρ.2; ⟨g • ρ.1, inferInstance⟩)
    fun _ _ h => Act.Agrees.smul h g⟩

def map (Φ : D →ᵣ D') : Germ A D → Germ A D' :=
  Quotient.map (sa := agreeSetoid A D) (sb := agreeSetoid A D') (fun ρ => have := ρ.2; ⟨Φ.toAct.comp ρ.1, inferInstance⟩)
    fun _ _ h => Act.Agrees.comp_left h _

def comap (f : A' →ᵣ A) : Germ A D → Germ A' D :=
  Quotient.map (sa := agreeSetoid A D) (sb := agreeSetoid A' D) (fun ρ => have := ρ.2; ⟨ρ.1.comp f.toAct, inferInstance⟩)
    fun _ _ h => Act.Agrees.comp_right h NHom.toAct_apart NHom.toAct_apart

variable {Φ : D →ᵣ D'} {f : A' →ᵣ A} {x y : Germ A D}

theorem smul_germ : g • germ ρ = germ (g • ρ) := rfl
theorem map_germ : (germ ρ).map Φ = germ (Φ.toAct.comp ρ) := rfl
theorem comap_germ : (germ ρ).comap f = germ (ρ.comp f.toAct) := rfl

instance : MulAction 𝔖 (Germ A D) where
  one_smul x := by induction x; simp [smul_germ]
  mul_smul g h x := by induction x; simp [smul_germ, mul_smul]

theorem germ_apart (h : ρ ⫫ z) : germ ρ ⫫ z := h.of fun g e => by simp [smul_germ, e]

instance : Nominal (Germ A D) := ⟨fun x => by induction x with | _ ρ => exact (Nominal.lies ρ).of fun g e => by simp [smul_germ, e]⟩

@[simp] theorem map_copy : (g • x).map Φ = g • x.map Φ := by induction x; simp [smul_germ, map_germ]
@[simp] theorem comap_copy : (g • x).comap f = g • x.comap f := by induction x; simp [smul_germ, comap_germ]
@[simp] theorem comap_map : (x.map Φ).comap f = (x.comap f).map Φ := by induction x; rfl
@[simp] theorem map_map {Ψ : D' →ᵣ D''} : (x.map Φ).map Ψ = x.map (Ψ.comp Φ) := by induction x; rfl
@[simp] theorem map_id : x.map (.id D) = x := by induction x; rfl
@[simp] theorem comap_id : x.comap (.id A) = x := by induction x; rfl
theorem comap_comp {h : R →ᵣ A'} : x.comap (f.comp h) = (x.comap f).comap h := by induction x; rfl
theorem map_apart (h : x ⫫ z) : x.map Φ ⫫ z := h.of fun g e => by rw [← map_copy, e]
theorem comap_apart (h : x ⫫ z) : x.comap f ⫫ z := h.of fun g e => by rw [← comap_copy, e]

def of (φ : A →ᵣ D) : Germ A D := germ φ.toAct

@[simp] theorem copy_of {φ : A →ᵣ D} : g • of φ = of φ := by simp [of, smul_germ]
@[simp] theorem map_of {φ : A →ᵣ D} : (of φ).map Φ = of (Φ.comp φ) := rfl
@[simp] theorem comap_of {φ : A →ᵣ D} : (of φ).comap f = of (φ.comp f) := rfl
theorem of_apart [Nominal γ] {φ : A →ᵣ D} : of φ ⫫ z := .of_fixed fun _ => copy_of

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact Germ.of_apart | apply Germ.map_apart | apply Germ.comap_apart | apply Germ.germ_apart)

theorem exists_apart (h : x ⫫ z) : ∃ (ρ : Act A D) (_ : ρ.Unital), germ ρ = x ∧ ρ ⫫ z := by
  induction x with | _ ρ
  obtain ⟨g, e, p⟩ := h.exists_copy ρ
  exact ⟨g • ρ, inferInstance, e, p⟩

theorem exists_locus (x y : Germ R D) :
    ∃ Q : NSubring R, ∀ (A : Type) [NRing A] (f : A →ᵣ R), x.comap f = y.comap f ↔ ∀ a, f a ∈ Q := by
  induction x with | _ ρ
  induction y with | _ τ
  obtain ⟨w, l⟩ := exists_frame (ρ, τ)
  have key {a : R} {g : 𝔖} (p : a ⫫ (ρ, τ)) (q : g • a ⫫ (ρ, τ)) (e : ρ a = τ a) : ρ (g • a) = τ (g • a) := by
    obtain ⟨k, h, i⟩ := p.exists_glue (g := g) (h := 1) (by rwa [one_smul])
    simp only [one_smul, Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff] at i
    rw [← h, i.1, i.2, e]
  have any {a : R} {g h : 𝔖} (p : g • a ⫫ (ρ, τ)) (q : h • a ⫫ (ρ, τ)) (e : ρ (g • a) = τ (g • a)) : ρ (h • a) = τ (h • a) := by
    simpa [mul_smul] using key (g := h * g⁻¹) p (by simpa [mul_smul] using q) e
  refine ⟨⟨(ρ.toRingHom.comp (freshHom w 0)).eqLocus (τ.toRingHom.comp (freshHom w 0)), fun g a (e : ρ (fresh w 0 a) = τ (fresh w 0 a)) => ?_⟩,
    fun A _ f => ⟨fun h a => ?_, fun h => germ_congr (ρ, τ) fun a p => ?_⟩⟩
  · obtain ⟨h, i⟩ := exists_fresh_eq w 0 a
    obtain ⟨k, j⟩ := exists_fresh_eq w 0 (g • a)
    rw [← mul_smul] at j
    change ρ (fresh w 0 (g • a)) = τ (fresh w 0 (g • a))
    rw [j]; exact any (i ▸ fresh_off l) (j ▸ fresh_off l) (i ▸ e)
  · have p : fresh w 0 a ⫫ (ρ, τ) := fresh_off l
    have k : (ρ.comp f.toAct).Agrees (τ.comp f.toAct) := germ_eq.1 h
    change ρ (fresh w 0 (f a)) = τ (fresh w 0 (f a))
    simpa using @k (fresh w 0 a) (by apart!) (by apart!)
  · obtain ⟨k, i⟩ := exists_fresh_eq w 0 (f a)
    have e : ρ (fresh w 0 (f a)) = τ (fresh w 0 (f a)) := h a
    simpa using any (h := 1) (i ▸ fresh_off l) (by rw [one_smul]; exact f.apart p) (i ▸ e)

end Germ

variable {S : J → Type} [∀ j, NRing (S j)]

def Spans (β : A →ᵣ R) (f : ∀ j, S j →ᵣ R) : Prop := ∀ Q : NSubring R, (∀ a, β a ∈ Q) → (∀ j a, f j a ∈ Q) → ∀ a, a ∈ Q

def Spans₂ (β : A →ᵣ R) (f : A' →ᵣ R) : Prop := ∀ Q : NSubring R, (∀ a, β a ∈ Q) → (∀ a, f a ∈ Q) → ∀ a, a ∈ Q

variable {β : A →ᵣ R} {x y : Germ R D}

theorem spans_of_eq {f : ∀ j, S j →ᵣ R} (h : β.range ⊔ ⨆ j, (f j).range = ⊤) : Spans β f := fun Q p q _ =>
  (h ▸ sup_le (by rintro _ ⟨a, rfl⟩; exact p a) (iSup_le fun j => by rintro _ ⟨a, rfl⟩; exact q j a) : ⊤ ≤ Q) NSubring.mem_top

theorem spans_tensor (c : ∀ j, A →ᵣ S j) : Spans (RTensor.base c) (RTensor.inj c) := fun Q => RTensor.mem (Q := Q.toSubring)
theorem spans_tensor₂ (c : A →ᵣ R) (d : A →ᵣ A') : Spans₂ (RTensor₂.inl c d) (RTensor₂.inr c d) := fun Q => RTensor₂.mem (Q := Q.toSubring)

theorem Spans.ext {f : ∀ j, S j →ᵣ R} (h : Spans β f) (p : x.comap β = y.comap β) (q : ∀ j, x.comap (f j) = y.comap (f j)) : x = y := by
  obtain ⟨Q, e⟩ := x.exists_locus y
  simpa using (e R (.id R)).2 (h Q ((e ..).1 p) fun j => (e ..).1 (q j))

theorem Spans₂.ext {f : A' →ᵣ R} (h : Spans₂ β f) (p : x.comap β = y.comap β) (q : x.comap f = y.comap f) : x = y := by
  obtain ⟨Q, e⟩ := x.exists_locus y
  simpa using (e R (.id R)).2 (h Q ((e ..).1 p) ((e ..).1 q))

theorem Spans.apart [Finite J] [Nominal γ] {f : ∀ j, S j →ᵣ R} (h : Spans β f) (p : x.comap β ⫫ z) (q : ∀ j, x.comap (f j) ⫫ z) : x ⫫ z := by
  choose w a l using fun j => (q j).exists_frame
  exact p.of₂ (pi_apart.2 a) fun g e k => h.ext (by simpa) fun j => by
    simpa using (l j).fixed (g := g) (forall_mem_range.2 (Frame.smul_eq_iff.1 (congrFun k j)))

theorem Spans₂.apart {f : A' →ᵣ R} (h : Spans₂ β f) (p : x.comap β ⫫ z) (q : x.comap f ⫫ z) : x ⫫ z :=
  p.of₂ q fun g e k => h.ext (by simpa) (by simpa)

def Clears (ρ : Act R D) (a b : R) : Prop := ∀ g h : 𝔖, g • a ⫫ h • b → g • a ⫫ ρ → h • b ⫫ ρ → ρ (g • a) ⫫ ρ (h • b)

variable {ρ : Act R D} {a b : R}

theorem Clears.symm (h : Clears ρ a b) : Clears ρ b a := fun g k p q r => (h k g p.symm r q).symm
theorem Clears.apart (h : Clears ρ a b) : a ⫫ b → a ⫫ ρ → b ⫫ ρ → ρ a ⫫ ρ b := by simpa using h 1 1
theorem Clears.copy (h : Clears ρ a b) (g k : 𝔖) : Clears ρ (g • a) (k • b) := fun g' k' => by simpa [mul_smul] using h (g' * g) (k' * k)

theorem clears_of (p : a ⫫ b) (q : a ⫫ ρ) (r : b ⫫ ρ) (s : ρ a ⫫ ρ b) : Clears ρ a b := fun g h p' q' r' => by
  obtain ⟨k, i, j⟩ := r.exists_glue (g := h) (h := 1) (by rwa [one_smul])
  rw [one_smul] at j
  obtain ⟨m, e, f⟩ := (apart_prod.2 ⟨p, q⟩).exists_glue (g := g) (h := k) (by simpa [i, j] using ⟨p', q'⟩)
  simp only [Prod.smul_mk, Prod.mk.injEq, i, j, Act.smul_eq_iff] at f
  rwa [← e, ← f.1, f.2, f.2, smul_apart_smul]

theorem clears_iff {w : Frame} (l : Lies (range w) ρ) : Clears ρ a b ↔ ρ (fresh w 0 a) ⫫ ρ (fresh w 1 b) := by
  obtain ⟨g, i⟩ := exists_fresh_eq w 0 a
  obtain ⟨h, j⟩ := exists_fresh_eq w 1 b
  refine ⟨fun c => Clears.apart (by rw [i, j]; exact c.copy g h) (by apart) (fresh_off l) (fresh_off l), fun s => ?_⟩
  simpa [i, j] using (clears_of (by apart) (fresh_off l) (fresh_off l) s).copy g⁻¹ h⁻¹

theorem exists_clears (ρ : Act R D) [ρ.Unital] (b : R) : ∃ Q : NSubring R, ∀ a, a ∈ Q ↔ Clears ρ a b := by
  obtain ⟨w, l⟩ := exists_frame ρ
  exact ⟨⟨(apartFrom D (ρ (fresh w 1 b))).comap (ρ.toRingHom.comp (freshHom w 0)),
    fun g a h => (clears_iff l).1 (by simpa using ((clears_iff l).2 h).copy g 1)⟩, fun a => (clears_iff l).symm⟩

variable [ρ.Unital]

theorem Spans.clears {f : ∀ j, S j →ᵣ R} (h : Spans β f) {φ : R →ᵣ A'} {ρ : Act A' D} [ρ.Unital] {b} (p : ∀ a, Clears ρ (φ (β a)) b)
    (q : ∀ j a, Clears ρ (φ (f j a)) b) (a) : Clears ρ (φ a) b := by
  obtain ⟨Q, e⟩ := exists_clears ρ b
  simp only [← e] at *
  exact h (φ.preimage Q) p q a

theorem Spans₂.clears {f : D' →ᵣ R} (h : Spans₂ β f) {φ : R →ᵣ A'} {ρ : Act A' D} [ρ.Unital] {b} (p : ∀ a, Clears ρ (φ (β a)) b)
    (q : ∀ a, Clears ρ (φ (f a)) b) (a) : Clears ρ (φ a) b := by
  obtain ⟨Q, e⟩ := exists_clears ρ b
  simp only [← e] at *
  exact h (φ.preimage Q) p q a

theorem clears_of_germ {f : A' →ᵣ R} (h : (germ ρ).comap β ⫫ (germ ρ).comap f) (a b) : Clears ρ (β a) (f b) := by
  obtain ⟨σ, _, e, p⟩ := Germ.exists_apart h
  obtain ⟨τ, _, k, q⟩ := Germ.exists_apart p.symm
  obtain ⟨w, l⟩ := exists_frame (ρ, σ, τ)
  have r : fresh w 0 a ⫫ (ρ, σ, τ) := fresh_off l
  have s : fresh w 1 b ⫫ (ρ, σ, τ) := fresh_off l
  rw [clears_iff (lies_prod.1 l).1, ← map_fresh, ← map_fresh, (germ_eq.1 e.symm).apply_hom (by apart!) (by apart!),
    (germ_eq.1 k.symm).apply_hom (by apart!) (by apart!)]
  apart!

theorem Clears.map (h : Clears ρ a b) {f : R →ᵣ A'} {τ : Act A' D'} [τ.Unital] {Φ : D →ᵣ D'} (e : (germ τ).comap f = g • (germ ρ).map Φ) :
    Clears τ (f a) (f b) := by
  obtain ⟨w, l⟩ := exists_frame (τ, g • ρ)
  have r : fresh w 0 a ⫫ (τ, g • ρ) := fresh_off l
  have s : fresh w 1 b ⫫ (τ, g • ρ) := fresh_off l
  rw [← Germ.map_copy] at e
  have k : (τ.comp f.toAct).Agrees (Φ.toAct.comp (g • ρ)) := germ_eq.1 e
  rw [clears_iff (lies_prod.1 l).1, ← map_fresh, ← map_fresh, k.apply_hom (by apart!) (by apart!), k.apply_hom (by apart!) (by apart!)]
  refine Φ.apart (Φ.apart (.symm ?_)).symm
  obtain ⟨m, i⟩ := exists_fresh_eq w 0 a
  obtain ⟨n, j⟩ := exists_fresh_eq w 1 b
  have c := (h.copy m n).copy g⁻¹ g⁻¹
  rw [← i, ← j] at c
  exact (c.apart (.smul _ (by apart)) (by simpa using (apart_prod.1 r).2.smul g⁻¹) (by simpa using (apart_prod.1 s).2.smul g⁻¹)).smul g

end QuaternionForms.Products
