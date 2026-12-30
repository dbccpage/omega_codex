import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Defs
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Packing.BoundedFormula

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub Function
variable {L : Lin} {C : ℝ} {n R : ℕ} {ι Λ α β : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] [Finite α] [Finite β]

def spread (e : (Fin R → α) × (Fin R → β) ≃ ι) (i j : Fin R) (Z : L.Sub (α × β)) : L.Sub ι :=
  inter fun u : (Fin R → α) × (Fin R → β) => Z.comap (.pull fun p => e (update u.1 i p.1, update u.2 j p.2))

@[simp] theorem mem_spread {e : (Fin R → α) × (Fin R → β) ≃ ι} {i j} {Z : L.Sub (α × β)} {x} :
    x ∈ spread e i j Z ↔ ∀ u v, (fun p : α × β => x (e (update u i p.1, update v j p.2))) ∈ Z := by simp [spread]

variable [World L]

omit [Fintype Λ] [DecidableEq Λ] in
theorem SubspacePacking.related {S : Set Site} (P : SubspacePacking L ι Sᶜ) (D : Layout (L.Sub ι) Λ R) (H : ∀ π, On S (D.H π)) (l : ∀ ℓ i j, On S (D.link ℓ i j)) :
    D.Related (fun X Y => On S X ∧ P.pack X = Y) (D.map P.pack) :=
  ⟨by simp, by simp, fun x y => ⟨(On S).sup x.1 y.1, by rw [P.pack_sup (by simp [x]) (by simp [y]), x.2, y.2]⟩,
    fun x y => ⟨(On S).inf x.1 y.1, by rw [P.pack_inf, x.2, y.2]⟩, fun π => ⟨H π, rfl⟩, fun _ _ _ => ⟨l .., rfl⟩⟩

structure Links (h : HardFlag L C n) (ι Λ α β : Type) [Finite α] [Finite β] where
  index : (Fin h.R → α) × (Fin h.R → β) ≃ ι
  bond (ℓ : Λ) (i j : Fin h.R) : L.Sub Unit
  line (i j : Fin h.R) : L.Sub (α × β)
  S : Set Site
  sites : Bool × Option Λ × Fin h.R → Set Site
  apart (v) : Disjoint S (sites v)
  disjoint : Pairwise fun v w => Disjoint (sites v) (sites w)
  on_H (π) : On S (h.H π)
  on_F (u) : On S (h.F u)
  on_bond (ℓ i j) : On (sites (false, some ℓ, i) ∪ sites (true, some ℓ, j)) (bond ℓ i j)
  on_line (i j) : On (sites (false, none, i) ∪ sites (true, none, j)) (line i j)

namespace Links
variable {h : HardFlag L C n} (Z : Links h ι Λ α β)

def link : Option Λ → Fin h.R → Fin h.R → L.Sub ι
  | none, i, j => spread Z.index i j (Z.line i j)
  | some ℓ, i, j => (Z.bond ℓ i j).pow ι

@[simps] def layout : Layout (L.Sub ι) (Option Λ) h.R := ⟨fun π => (h.H π).pow ι, Z.link⟩

omit [Fintype Λ] [DecidableEq Λ] in
theorem on_link (ℓ i j) : On (Z.sites (false, ℓ, i) ∪ Z.sites (true, ℓ, j)) (Z.link ℓ i j) :=
  ℓ.rec ((On _).inter fun _ => (On _).comap (Z.on_line i j)) fun ℓ => (On _).pow (Z.on_bond ℓ i j)

omit [Fintype Λ] [DecidableEq Λ] in
theorem off (ℓ i j) : On Z.Sᶜ (Z.link ℓ i j) := On.compl (Z.on_link ℓ i j) (by simp [Z.apart])

def Within (S : Set Site) : Prop := ∀ i j, On S (Z.line i j) ∧ ∀ ℓ, On S (Z.bond ℓ i j)

omit [Finite ι] [DecidableEq Λ] in
theorem eventually_within : ∀ᶠ S in Site.large, Z.Within S := by simp [Within, Filter.eventually_all, eventually_on]

omit [DecidableEq Λ] in
theorem exists_packer [Nonempty ι] {S : Set Site} (c : S.Countable) (w : Z.Within S) :
    ∃ (P : SubspacePacking L ι Sᶜ) (T : Bool × Option Λ × Fin h.R → Set Site), (∀ v, ¬(T v).Countable) ∧ (∀ v, Disjoint (Z.S ∩ S) (T v)) ∧
      (Pairwise fun v w => Disjoint (T v) (T w)) ∧ (∀ ℓ i j, On (T (false, ℓ, i) ∪ T (true, ℓ, j)) (P.pack (Z.link ℓ i j))) ∧
      ∀ K ε, Simple K ε (fun i => Z.sites (false, none, i) ∩ S) (fun j => Z.sites (true, none, j) ∩ S) Z.line →
        (∀ ℓ, Simple K ε (fun i => Z.sites (false, some ℓ, i) ∩ S) (fun j => Z.sites (true, some ℓ, j) ∩ S) (Z.bond ℓ)) →
        ∀ ℓ, Simple (K + (1 + Nat.card β)) ε (fun i => T (false, ℓ, i)) (fun j => T (true, ℓ, j)) fun i j => P.pack (Z.link ℓ i j) := by
  obtain ⟨U, u, new, d⟩ := exists_rooms (Bool × Option Λ × Fin h.R) c
  obtain ⟨a, b⟩ := Z.index.nonempty
  have l (i) := have : Nonempty α := ⟨a i⟩; (SubspacePacking.nonempty L α (mt Set.Finite.countable (u (false, none, i)))).some
  have r (j) := have : Nonempty β := ⟨b j⟩; (SubspacePacking.nonempty L β (mt Set.Finite.countable (u (true, none, j)))).some
  obtain ⟨P, H⟩ := SubspacePacking.exists_positions Z.index l r (fun _ _ _ => d (by simpa)) (fun _ _ _ => d (by simpa)) (fun _ _ => d (by simp))
    (fun _ => new _) fun _ => new _
  have line (i j) : P.pack (Z.link none i j) = ((l i).prod (r j) (d (by simp))).pack (Z.line i j) :=
    Lin.Sub.ext fun y => P.mem_pack.trans (mem_spread.trans (H i j (by simpa using (w i j).1) y))
  have bond (ℓ i j) : P.pack (Z.link (some ℓ) i j) = Z.bond ℓ i j := P.pack_pow (by simpa using (w i j).2 ℓ)
  refine ⟨P, fun v => Z.sites v ∩ S ∪ U v, fun v k => u v (k.mono (by simp)), fun v => ?_, fun v v' n => ?_, ?_, fun K ε s s' => ?_⟩
  · have := Z.apart v; have := new v; grind
  · have := Z.disjoint n; have := d n; have := new v; have := new v'; grind
  · rintro (_ | ℓ) i j
    · exact line i j ▸ SubspacePacking.on_pack _ (by grind) (On.mono (On.inter (Z.on_line i j) (w i j).1) (by grind))
    · exact (bond ℓ i j).symm ▸ On.mono (On.inter (Z.on_bond ℓ i j) ((w i j).2 ℓ)) (by grind)
  · rintro (_ | ℓ)
    · simp only [line]; exact s.pack l r _ fun _ _ => Set.union_subset (new _) (new _)
    · simp only [bond]; exact (s' ℓ).mono (by simp) le_rfl (fun _ => Set.subset_union_left) fun _ => Set.subset_union_left

theorem grid (π) : ∑ r, (rk (Z.layout.word π r) - rk (Z.layout.rest π r)) = Nat.card ι := by
  cases isEmpty_or_nonempty ι
  · have (X : L.Sub ι) : rk X = 0 := le_antisymm (by simpa using rk_le_card X) (by simp)
    simp only [this]; simp
  obtain ⟨S, c, w, o⟩ := Site.exists_large (Z.eventually_within.and (q := fun S => (∀ π, On S (Z.layout.H π)) ∧ ∀ ℓ i j, On S (Z.link ℓ i j))
    (by simp [Filter.eventually_all, eventually_on]))
  obtain ⟨P, T, -, -, d, t, -⟩ := Z.exists_packer c w
  have r := P.related Z.layout o.1 o.2
  have e {X Y} (h : On S X ∧ P.pack X = Y) : rk X = Nat.card ι * rk Y := h.2 ▸ (P.rk_pack (by simpa using h.1)).symm
  simp only [e (r.word π _), e (r.rest π _), ← mul_sub, ← mul_sum]
  refine (congrArg _ (sum_rk_cells fun a b n => On.indep (t ..) (t ..) ?_)).trans (mul_one _)
  simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  and_intros <;> exact d (by simp_all [Prod.ext_iff])

@[simps toLayout S] def fibre : Fibre h ι (Option Λ) := ⟨Z.layout, Z.S, fun _ => rfl, Z.on_H, Z.on_F, Z.off, Z.grid⟩

structure Simple (K : ℕ) (ε : ℝ) : Prop where
  bond (ℓ) : Recording.Simple K ε (fun i => Z.sites (false, some ℓ, i)) (fun j => Z.sites (true, some ℓ, j)) (Z.bond ℓ)
  line : Recording.Simple K ε (fun i => Z.sites (false, none, i)) (fun j => Z.sites (true, none, j)) Z.line

end Links
end GaussianFoundations.Points.Construction.Recording
