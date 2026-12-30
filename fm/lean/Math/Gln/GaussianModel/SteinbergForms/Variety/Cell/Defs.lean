import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.Area

noncomputable section

namespace SteinbergForms
open Maass Filter Topology MeasureTheory Set

abbrev Width := Fin 2 → ℝ

def Width.Pos (w : Width) : Prop := ∀ i, 0 < w i

def Width.least (w : Width) : ℝ := min (w 0) (w 1)

theorem Width.isOpen_pos : IsOpen {w : Width | w.Pos} := by
  simp only [Width.Pos, ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

structure DimGroup extends HaarGroup where
  m : ℕ
  m_pos : 0 < m

instance : CoeSort DimGroup Type := ⟨fun G => G.toHaarGroup.carrier⟩

instance : Coe DimGroup HaarGroup := ⟨DimGroup.toHaarGroup⟩

namespace DimGroup
variable (G : DimGroup)

def vol (w : Width) : ℝ := ∏ i, w i ^ G.m

def order : StieltjesFunction ℝ :=
  ⟨fun a => max a 0 ^ G.m, fun _ _ _ => by beta_reduce; gcongr, fun _ => Continuous.continuousWithinAt (by fun_prop)⟩

def orders : Measure Width := .pi fun _ => G.order.measure

def jets : Measure (G × Width) := volume.prod G.orders

end DimGroup

structure Cell (G : DimGroup) where
  carrier : Set (G × Width)
  isOpen' : IsOpen carrier
  bounded' : ∃ K, IsCompact K ∧ carrier ⊆ K
  pos' {u a} : (u, a) ∈ carrier → a.Pos
  lower' {u a} {b : Width} : (u, a) ∈ closure carrier → b.Pos → (∀ i, b i < a i) → (u, b) ∈ carrier

namespace Cell
variable {G : DimGroup} {ψ φ : Cell G} {u g : G} {a b t : Width} {p : G × Width} {c δ : ℝ}

instance : SetLike (Cell G) (G × Width) := ⟨carrier, by rintro ⟨⟩ ⟨⟩ h; congr⟩

instance : PartialOrder (Cell G) := .ofSetLike (Cell G) (G × Width)

@[ext] theorem ext (h : ∀ u a, (u, a) ∈ ψ ↔ (u, a) ∈ φ) : ψ = φ := SetLike.ext fun p => h p.1 p.2

theorem le_def : ψ ≤ φ ↔ ∀ u a, (u, a) ∈ ψ → (u, a) ∈ φ := ⟨fun h _ _ m => h m, fun h p => h p.1 p.2⟩

theorem isOpen (ψ : Cell G) : IsOpen (ψ : Set (G × Width)) := ψ.isOpen'

theorem isCompact (ψ : Cell G) : IsCompact (closure (ψ : Set (G × Width))) := let ⟨_, k, l⟩ := ψ.bounded'; k.closure_of_subset l

theorem pos (m : (u, a) ∈ ψ) : a.Pos := ψ.pos' m

theorem mem_of_lt (m : (u, a) ∈ closure (ψ : Set (G × Width))) (p : b.Pos) (l : ∀ i, b i < a i) : (u, b) ∈ ψ := ψ.lower' m p l

theorem exists_add_mem (m : (u, a) ∈ ψ) : ∃ δ > 0, (u, fun i => a i + δ) ∈ ψ :=
  ((Continuous.tendsto' (f := fun δ : ℝ => (u, fun i => a i + δ)) (by fun_prop) 0 (u, a) (by simp)).eventually_mem (ψ.isOpen.mem_nhds m)).exists_gt

theorem mem_of_le (m : (u, a) ∈ ψ) (p : b.Pos) (l : b ≤ a) : (u, b) ∈ ψ :=
  let ⟨_, d, h⟩ := exists_add_mem m; mem_of_lt (subset_closure h) p fun i => lt_add_of_le_of_pos (l i) d

instance instZero : Zero (Cell G) := ⟨∅, isOpen_empty, ⟨∅, by simp⟩, nofun, by simp⟩

instance : Max (Cell G) := ⟨fun ψ φ => ⟨ψ ∪ φ, ψ.isOpen.union φ.isOpen, ⟨_, ψ.isCompact.union φ.isCompact, union_subset_union subset_closure subset_closure⟩,
  fun h => h.elim pos pos, fun m p l => (closure_union.le m).imp (mem_of_lt · p l) (mem_of_lt · p l)⟩⟩

instance : Min (Cell G) := ⟨fun ψ φ => ⟨ψ ∩ φ, ψ.isOpen.inter φ.isOpen, ⟨_, ψ.isCompact, inter_subset_left.trans subset_closure⟩,
  fun h => pos h.1, fun m p l => (closure_inter_subset m).imp (mem_of_lt · p l) (mem_of_lt · p l)⟩⟩

instance : DistribLattice (Cell G) := SetLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl

instance : OrderBot (Cell G) := { bot := 0, bot_le _ _ := nofun }

def comap (ψ : Cell G) (e : G ≃ₜ G) (t : Width) (q : t.Pos) : Cell G :=
  let f : G × Width ≃ₜ G × Width := e.prodCongr (.piCongrRight fun i => .mulRight₀ (t i) (q i).ne')
  ⟨f ⁻¹' ψ, ψ.isOpen.preimage f.continuous, ⟨_, f.isCompact_preimage.2 ψ.isCompact, preimage_mono subset_closure⟩,
    fun m i => (mul_pos_iff_of_pos_right (q i)).1 (pos (ψ := ψ) m i), fun m p l => mem_of_lt (ψ := ψ) ((f.preimage_closure _).ge m)
      (fun i => mul_pos (p i) (q i)) fun i => mul_lt_mul_of_pos_right (l i) (q i)⟩

@[simp] theorem mem_comap {e q} : (u, a) ∈ ψ.comap e t q ↔ (e u, a * t) ∈ ψ := .rfl

instance instSMulCarrier : SMul G (Cell G) := ⟨fun g ψ => ψ.comap (.mulLeft g⁻¹) 1 fun _ => one_pos⟩

def about (ψ : Cell G) (g : G) : Cell G := ψ.comap (.mulRight g⁻¹) 1 fun _ => one_pos

def star (ψ : Cell G) : Cell G := ψ.comap (.inv G) 1 fun _ => one_pos

open Classical in
instance : SMul Width (Cell G) := ⟨fun t ψ => if q : t.Pos then ψ.comap (.refl G) t⁻¹ fun i => inv_pos.2 (q i) else 0⟩

instance : SMul ℝ (Cell G) := ⟨fun c ψ => (fun _ => c : Width) • ψ⟩

theorem real_smul (c : ℝ) (ψ : Cell G) : c • ψ = (fun _ => c : Width) • ψ := rfl

def lower (ψ : Cell G) (δ : ℝ) : Cell G where
  carrier := {p | p.2.Pos ∧ (p.1, fun i => p.2 i + max δ 0) ∈ ψ}
  isOpen' := (Width.isOpen_pos.preimage continuous_snd).and (ψ.isOpen.preimage (by fun_prop))
  bounded' := ⟨_, ψ.isCompact, fun _ h => subset_closure (mem_of_le h.2 h.1 fun _ => by simp)⟩
  pos' h := h.1
  lower' m p l := by
    have k := map_mem_closure (f := fun p : G × Width => (p.1, fun i => p.2 i + max δ 0)) (t := ψ) (by fun_prop) m fun _ h => h.2
    exact ⟨p, mem_of_lt k (fun i => add_pos_of_pos_of_nonneg (p i) le_sup_right) fun i => by simpa using l i⟩

instance instSub : Sub (Cell G) := ⟨fun C A =>
  { carrier := {p | p.2.Pos ∧ ∃ a : Width, a.Pos ∧ (p.1, a) ∉ A ∧ (p.1, a + p.2) ∈ C}
    isOpen' := isOpen_iff_eventually.2 fun p ⟨q, a, r, n, m⟩ => by
      obtain ⟨δ, d, h⟩ := exists_add_mem m
      have k : (p.1, fun i => a i + δ) ∉ closure (A : Set (G × Width)) := fun k => n (mem_of_lt k r (by simpa))
      filter_upwards [(Width.isOpen_pos.preimage continuous_snd).mem_nhds q,
        (isClosed_closure.isOpen_compl.preimage (f := fun p : G × Width => (p.1, fun i => a i + δ)) (by fun_prop)).mem_nhds (x := p) k,
        (C.isOpen.preimage (f := fun p : G × Width => (p.1, fun i => a i + p.2 i + δ)) (by fun_prop)).mem_nhds (x := p) h] with p q k h
      exact ⟨q, _, fun i => add_pos (r i) d, fun m => k (subset_closure m), by simpa [Pi.add_def, add_right_comm] using h⟩
    bounded' := ⟨_, C.isCompact, fun _ ⟨q, _, r, _, m⟩ => subset_closure (mem_of_le m q fun i => by simpa using (r i).le)⟩
    pos' h := h.1
    lower' {u a b} m p l := by
      have z := (C.isCompact.prod C.isCompact).inter_right (t := {z | z.1.1 = z.2.1 ∧ z.1.2 ≤ z.2.2 ∧
          (z.1.1, fun i => z.2.2 i - z.1.2 i + (a i - b i) / 2) ∉ A})
        ((isClosed_eq continuous_fst.fst continuous_snd.fst).and ((isClosed_le continuous_fst.snd continuous_snd.snd).and
          (A.isOpen.isClosed_compl.preimage (by fun_prop))))
      obtain ⟨⟨_, v, c⟩, ⟨⟨-, k⟩, e, s, n⟩, rfl⟩ := closure_minimal (by
        rintro ⟨v, e⟩ ⟨q, c, r, n, m⟩
        have s : e ≤ c + e := fun i => by simpa using (r i).le
        exact ⟨((v, e), v, c + e), ⟨⟨subset_closure (mem_of_le m q s), subset_closure m⟩, rfl, s,
          fun h => n (mem_of_le h r fun i => by simp only [Pi.add_apply]; linarith [l i])⟩, rfl⟩) (z.image continuous_fst).isClosed m
      obtain rfl : u = v := e
      have s (i) : a i ≤ c i := s i
      exact ⟨p, _, fun i => by dsimp; linarith [s i, l i], n,
        mem_of_lt k (fun i => by dsimp; linarith [s i, l i, p i]) fun i => by dsimp; linarith [l i]⟩ }⟩

def box (ψ : Fin 2 → Profile G) : Cell G where
  carrier := {p | p.2.Pos ∧ ∀ i, p.2 i < ψ i p.1}
  isOpen' := (Width.isOpen_pos.preimage continuous_snd).and (by
    rw [ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop))
  bounded' := ⟨_, IsCompact.prod (ψ 0).hasCompactSupport (isCompact_Icc (a := 0) (b := fun i => (ψ i).peak)), fun _ h =>
    ⟨subset_tsupport _ ((h.1 0).trans (h.2 0)).ne', fun i => (h.1 i).le, fun i => (h.2 i).le.trans ((ψ i).le_peak _)⟩⟩
  pos' h := h.1
  lower' m p l := ⟨p, fun i => (l i).trans_le
    (closure_minimal (t := {p : G × Width | p.2 i ≤ ψ i p.1}) (fun _ h => (h.2 i).le) (isClosed_le (by fun_prop) (by fun_prop)) m)⟩

def cube (ψ : Profile G) : Cell G := box fun _ => ψ

def simplex (ψ : Profile G) : Cell G where
  carrier := {p | p.2.Pos ∧ p.2 0 + p.2 1 < ψ p.1}
  isOpen' := (Width.isOpen_pos.preimage continuous_snd).and (isOpen_lt (by fun_prop) (by fun_prop))
  bounded' := ⟨_, (cube ψ).isCompact, fun _ h => subset_closure ⟨h.1, Fin.forall_fin_two.2 ⟨by linarith [h.1 1, h.2], by linarith [h.1 0, h.2]⟩⟩⟩
  pos' h := h.1
  lower' m p l := ⟨p, (add_lt_add (l 0) (l 1)).trans_le
    (closure_minimal (t := {p : G × Width | p.2 0 + p.2 1 ≤ ψ p.1}) (fun _ h => h.2.le) (isClosed_le (by fun_prop) (by fun_prop)) m)⟩

def area (ψ : Cell G) : ℝ := G.jets.real ψ

def peak (ψ : Cell G) : Width := fun i => ⨆ p : ψ, p.1.2 i

def supp (ψ : Cell G) : Set G := closure {u | ∃ a, (u, a) ∈ ψ}

@[simp] theorem bot_eq_zero : (⊥ : Cell G) = 0 := rfl

@[simp] theorem notMem_zero : p ∉ (0 : Cell G) := id

@[simp] theorem mem_sup : p ∈ ψ ⊔ φ ↔ p ∈ ψ ∨ p ∈ φ := .rfl

@[simp] theorem mem_inf : p ∈ ψ ⊓ φ ↔ p ∈ ψ ∧ p ∈ φ := .rfl

@[simp] theorem mem_translate : (u, a) ∈ g • ψ ↔ (g⁻¹ * u, a) ∈ ψ := mem_comap.trans (by simp)

@[simp] theorem mem_about : (u, a) ∈ ψ.about g ↔ (u * g⁻¹, a) ∈ ψ := mem_comap.trans (by simp)

@[simp] theorem mem_star : (u, a) ∈ ψ.star ↔ (u⁻¹, a) ∈ ψ := mem_comap.trans (by simp)

@[simp] theorem mem_scale : (u, a) ∈ t • ψ ↔ t.Pos ∧ (u, a / t) ∈ ψ := by
  classical
  change _ ∈ dite _ _ _ ↔ _; split
  exacts [(and_iff_right ‹_›).symm, by simp [*]]

@[simp] theorem mem_smul : (u, a) ∈ c • ψ ↔ 0 < c ∧ (u, fun i => a i / c) ∈ ψ := mem_scale.trans (by simp [Width.Pos, Pi.div_def])

@[simp] theorem mem_lower : (u, a) ∈ ψ.lower δ ↔ a.Pos ∧ (u, fun i => a i + max δ 0) ∈ ψ := .rfl

theorem mem_sub : (u, b) ∈ ψ - φ ↔ b.Pos ∧ ∃ a : Width, a.Pos ∧ (u, a) ∉ φ ∧ (u, a + b) ∈ ψ := .rfl

@[simp] theorem mem_box {ψ : Fin 2 → Profile G} : (u, a) ∈ box ψ ↔ a.Pos ∧ ∀ i, a i < ψ i u := .rfl

@[simp] theorem mem_cube {ψ : Profile G} : (u, a) ∈ cube ψ ↔ a.Pos ∧ ∀ i, a i < ψ u := .rfl

@[simp] theorem mem_simplex {ψ : Profile G} : (u, a) ∈ simplex ψ ↔ a.Pos ∧ a 0 + a 1 < ψ u := .rfl

def Inside (φ ψ : Cell G) : Prop := ∃ δ > 0, φ ≤ ψ.lower δ

def Margin (γ A E : Cell G) : Prop := ∀ u v c a, (u, c) ∈ γ → (v, a) ∈ A → (u * v, c + a) ∈ E

end Cell

def InGraphs {G : DimGroup} (ψ A B : Cell G) : Prop := ∀ u v a b, (u, a) ∈ A → (v, b) ∈ B → (v * u⁻¹, a + b) ∈ ψ

def DimGroup.thin (G : DimGroup) : Filter (Cell G) := comap Cell.supp (𝓝 1).smallSets ⊓ comap Cell.peak (𝓝 0) ⊓ 𝓟 {0}ᶜ

end SteinbergForms
