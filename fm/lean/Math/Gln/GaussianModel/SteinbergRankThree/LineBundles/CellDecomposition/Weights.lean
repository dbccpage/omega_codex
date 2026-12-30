import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.SectionRing
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Defs

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory

variable [Datum] (P Γ H P' Γ' H' I : Type) [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H'] [LeafAction P' Γ']

structure Fibred where
  p : Polarisation P Γ
  p' : Polarisation P' Γ'
  map : I → Map P Γ H P' Γ' H'
  tame (i : I) : ((map i).line (p'.line H')).Tame p
  depth : ℕ
  depth_pos : 0 < depth

namespace Fibred

variable {P Γ H P' Γ' H' I} (F : Fibred P Γ H P' Γ' H' I)

@[simps!] def pull (i : I) : Line.tame H' F.p' →+ LinePencilWeight H F.p I :=
  .mk' (fun μ => (⟨(F.map i).line μ, (F.map i).tame (F.tame i) μ.2⟩, 0)) fun _ _ => Prod.ext rfl (by simp)

def cone (i : I) : AddSubmonoid (LinePencilWeight H F.p I) := .closure (insert (.pencil i) (F.pull i '' {μ | μ.1.Nef}))

theorem pull_mem (i) {μ : Line.tame H' F.p'} (h : μ.1.Nef) : F.pull i μ ∈ F.cone i := AddSubmonoid.subset_closure (.inr ⟨μ, h, rfl⟩)

theorem pencil_mem (i) : .pencil i ∈ F.cone i := AddSubmonoid.subset_closure (.inl rfl)

def sec (μ : LinePencilWeight H F.p I) : Submodule ℚ (Scalars H F.p I) := .span ℚ {x | IsMonomial μ x}

variable [IsLamination P Γ H]

theorem exists_net {μ : Line.tame H F.p} (h : μ.1.Nef) : ∃ (n : ℕ) (s : Fin n → Scalars H F.p I), IsNet (μ, 0) s :=
  let ⟨_, _, _, a, b⟩ := h.exists_isUnitOn I μ.2; let ⟨n, _, h⟩ := exists_isNet a b; ⟨n, _, h⟩

theorem exists_multiples {ι : Type*} [Finite ι] {ν : Line.tame H F.p} {μ : ι → Line.tame H F.p} {x : ι → Scalars H F.p I} {A : ι → Set (H × P)}
    (h : ∀ a, IsUnitOn (x a) (μ a) (A a)) (k : ∀ z, ∃ a, z ∈ A a) (n : ∀ a, (ν - μ a).1.Nef) :
    ∃ (n : ℕ) (s : Fin n → Scalars H F.p I), IsNet (ν, 0) s ∧ ∀ c, ∃ a, ∃ y ∈ F.sec (ν - μ a, 0), x a * y = s c := by
  choose m y B u c using fun a => (n a).exists_isUnitOn I (ν - μ a).2
  obtain ⟨n, e, h⟩ := exists_isNet (μ := ν) (x := fun c : Σ a, Fin (m a) => x c.1 * y c.1 c.2) (A := fun c => A c.1 ∩ B c.1 c.2)
    (fun c => by simpa using (h c.1).mul (u c.1 c.2)) fun z => by simp [c, k]
  exact ⟨n, _, h, fun _ => ⟨_, _, Submodule.subset_span (u ..).isMonomial, rfl⟩⟩

variable [Finite I]

@[reducible] def weights : Curves.Weights where
  Λ := LinePencilWeight H F.p I
  nef := ⟨⟨{μ | μ.1.1.Nef ∧ 0 ≤ μ.2}, fun a b => ⟨a.1.add b.1, add_nonneg a.2 b.2⟩⟩, .zero, le_rfl⟩
  exists_nef μ := let ⟨ν, a, b⟩ := Line.Tame.exists_nef μ.1.2
    ⟨(⟨ν, tame_of_mem_powers a⟩, |μ.2|), ⟨a.1, abs_nonneg _⟩, (add_comm ν μ.1.1 ▸ b : (μ.1.1 + ν).Nef), fun i => add_abs_nonneg (μ.2 i)⟩
  S := Scalars H F.p I
  sec := F.sec
  one_mem := Submodule.subset_span (IsUnitOn.isMonomial (μ := 0) (A := univ) (by simpa using IsUnitOn.one (p := F.p) (I := I) (H := H) .zero fun _ _ => le_rfl))
  mul_mem a b := Submodule.span_mono (mul_subset_iff.2 fun _ a _ b => IsMonomial.mul a b) ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))
  IsNet := IsNet
  net_nef h := by classical cases h with | sectionSystem W => exact ⟨⟨W, rfl⟩, le_rfl⟩ | pencil => exact ⟨.zero, by simp⟩
  net_mem h c := Submodule.subset_span <| by
    cases h with
    | sectionSystem W t r => exact IsUnitOn.isMonomial ⟨_, r c, W.line_sect c, subset_rfl⟩
    | pencil i => exact .pencil i c
  nef_le μ h := by
    classical
    have := Fintype.ofFinite I
    rw [show μ = (μ.1, 0) + ∑ i, (μ.2 i).toNat • LinePencilWeight.pencil i from Prod.ext (by simp [Prod.fst_sum])
      (funext fun i => by simpa [Prod.snd_sum, Pi.single_apply] using h.2 i)]
    exact add_mem (AddSubmonoid.subset_closure (F.exists_net h.1)) (sum_mem fun i _ => nsmul_mem (AddSubmonoid.subset_closure (by exact ⟨_, _, .pencil i⟩)) _)
  Vert := verticalFunctions P Γ H
  wt := .mk' (fun δ => (⟨vert Γ δ.1, tame_vert ..⟩, 0)) fun δ ε => Prod.ext (Subtype.ext (vert_add δ.2 ε.2)) (by simp)
  one_mem_wt {δ} h := Submodule.subset_span (IsUnitOn.isMonomial (.one δ.2 h))
  coprime {δ ε} e := by
    obtain ⟨ν, m, n⟩ := exists_nef_add fun a => (tame_vert F.p (![δ, ε] a).1).neg
    obtain ⟨n, s, h, k⟩ := F.exists_multiples (ν := ⟨ν, tame_of_mem_powers m⟩) (μ := fun a => ⟨_, tame_vert F.p (![δ, ε] a).1⟩)
      (fun a => .one (![δ, ε] a).2 (show 0 ≤ ![δ, ε] a by fin_cases a <;> simp [← e])) (fun z => by
        have := congr(($e).1 z.1 z.2); simp at this ⊢; grind) n
    refine ⟨_, n, s, h, fun c => ?_⟩
    obtain ⟨a, y, m, e⟩ := k c
    fin_cases a
    exacts [Submodule.mem_sup_left (by simpa [← e] using m), Submodule.mem_sup_right (by simpa [← e] using m)]
  unit := ⟨fun _ _ => F.depth, .natCast _⟩
  unit_nonneg _ _ := Nat.cast_nonneg _
  unit_nef := ⟨.of_finite (fun _ : Unit => .const P Γ H F.depth) (fun _ => rfl) (by simp), le_rfl⟩
  le_unit δ := δ.2.exists_le.imp fun n h g z => (le_of_abs_le (h g z)).trans (by
    simpa using le_mul_of_one_le_right n.cast_nonneg (Nat.one_le_cast (α := ℝ).2 F.depth_pos))
  cones := range F.cone
  cone_le := by
    rintro _ ⟨i, rfl⟩
    exact AddSubmonoid.closure_mono (insert_subset ⟨F.pencil_mem i, _, _, .pencil i⟩
      (image_subset_iff.2 fun μ n => ⟨F.pull_mem i n, F.exists_net (μ := (F.pull i μ).1) ((F.map i).nef n)⟩))

theorem mem_nef {μ} : μ ∈ F.weights.nef ↔ μ.1.1.Nef ∧ 0 ≤ μ.2 := .rfl

variable {ι : Type*} [Finite ι] {x : ι → Scalars H F.p I} {A : ι → Set (H × P)}

theorem generates_of_nef {c : AddSubmonoid (LinePencilWeight H F.p I)} {ν} {μ : ι → Line.tame H F.p} (h : ∀ a, IsUnitOn (x a) (μ a) (A a)) (k : ∀ z, ∃ a, z ∈ A a)
    (m : (ν, 0) ∈ c) (n : ∀ a, (ν - μ a).1.Nef) : F.weights.Generates c (range fun a => (x a, μ a, 0)) := by
  obtain ⟨n, s, net, k⟩ := F.exists_multiples h k n
  refine ⟨forall_mem_range.2 fun a => Submodule.subset_span (h a).isMonomial, _, m, n, s, net, fun c => ?_⟩
  obtain ⟨a, y, m, e⟩ := k c
  rw [iSup_range]; exact Submodule.mem_iSup_of_mem a ⟨y, by simpa, e⟩

theorem generates {μ : ι → Line.tame H F.p} (h : ∀ a, IsUnitOn (x a) (μ a) (A a)) (k : ∀ z, ∃ a, z ∈ A a) :
    F.weights.Generates F.weights.nef (range fun a => (x a, μ a, 0)) :=
  let ⟨ν, m, n⟩ := exists_nef_add fun a => Line.Tame.neg (μ a).2; F.generates_of_nef (ν := ⟨ν, tame_of_mem_powers m⟩) h k ⟨m.1, le_rfl⟩ n

variable [IsLamination P' Γ' H'] (i : I)

theorem generates_cone {μ : ι → Line.tame H' F.p'} (h : ∀ a, IsUnitOn (x a) ((F.map i).line (μ a)) (A a)) (k : ∀ z, ∃ a, z ∈ A a) :
    F.weights.Generates (F.cone i) (range fun a => (x a, F.pull i (μ a))) :=
  let ⟨ν, m, n⟩ := exists_nef_add fun a => Line.Tame.neg (μ a).2
  F.generates_of_nef (μ := fun a => (F.pull i (μ a)).1) h k (F.pull_mem i (μ := ⟨ν, tame_of_mem_powers m⟩) m.1) fun a => (F.map i).nef (n a)

omit [IsLamination P Γ H] [Finite I] in
theorem pull_mem_closure (μ) : F.pull i μ ∈ AddSubgroup.closure (F.cone i : Set (LinePencilWeight H F.p I)) := by
  obtain ⟨ν, m, n⟩ := Line.Tame.exists_nef μ.2
  rw [← add_sub_cancel_left ⟨ν, tame_of_mem_powers m⟩ μ, map_sub]
  exact sub_mem (AddSubgroup.subset_closure (F.pull_mem i n)) (AddSubgroup.subset_closure (F.pull_mem i m.1))

end Fibred

end SteinbergRankThree.Bundles
