import Gln.GaussianModel.RationalPoints.SquareVolumes.MixedVolumes

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub
variable {k : Type} [Field k] {ι κ μ α β : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α] [Finite β] {n : ℕ} {L : Lin}

section
variable [Module k L.M] [Linear k L] (f : Matrix (ι × κ) μ k)

def product (X : Fin n → L.Sub μ) : L.Sub (Fin n → μ) := inter fun j => inter fun s : Fin n → μ => (X j).comap (.pull (Function.update s j))

def joined (U : L.Sub (α × ι)) (V : L.Sub (β × κ)) : L.Sub (α × β × ι × κ) :=
  (inter fun b : β × κ => U.comap ((Mat.pull (b.1, ·, b.2)).right α)) ⊔ (inter fun i : ι => V.comap ((Mat.pull (i, ·)).right β)).right α

def unpacked (U : Fin n → L.Sub (α × ι)) (V : Fin n → L.Sub (β × κ)) : L.Sub (α × β × (Fin n → μ)) :=
  inter fun j => inter fun s : Fin n → μ => ((joined (U j) (V j)).scalarComap (kroneckerOneLeft α (kroneckerOneLeft β f))).comap (((Mat.pull (Function.update s j)).right β).right α)

theorem mem_joined {U : L.Sub (α × ι)} {V : L.Sub (β × κ)} {x} :
    x ∈ joined U V ↔ (fun p : (α × ι) × β × κ => x (p.1.1, p.2.1, p.1.2, p.2.2)) ∈ mixed (U : Set (α × ι → L.M)) V := by
  simp only [joined, Lin.Sub.mem_sup]
  constructor <;> rintro ⟨a, h, b, h', e⟩
  · exact ⟨fun p => a (p.1.1, p.2.1, p.1.2, p.2.2), by simpa using h, fun p => b (p.1.1, p.2.1, p.1.2, p.2.2), by simpa using h', e ▸ rfl⟩
  · exact ⟨fun p => a ((p.1, p.2.2.1), p.2.1, p.2.2.2), by simpa using h, fun p => b ((p.1, p.2.2.1), p.2.1, p.2.2.2), by simpa using h',
      funext fun _ => congrFun e _⟩

theorem mem_unpacked {U : Fin n → L.Sub (α × ι)} {V : Fin n → L.Sub (β × κ)} {x} : x ∈ unpacked f U V ↔ ∀ j s,
    (fun p : (α × ι) × β × κ => act f (fun a => x (p.1.1, p.2.1, Function.update s j a)) (p.1.2, p.2.2)) ∈ mixed (U j : Set (α × ι → L.M)) (V j) := by
  simp [unpacked, mem_joined]

end

variable [World L] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {Z : Flow} {c : Curve L Z} (F G : Axis c)

theorem put_inter_eq_inter_put (U : α → L.Sub (Fin F.n × ι)) : F.put (inter U) = inter fun a => F.put (U a) :=
  Finset.apply_inf_eq_inf_comp F.put (fun _ _ => F.place_inf₂) (by simpa using F.place_right_eq_self (X := (⊤ : L.Sub ι)) (Class.top _))

theorem put_scalarComap (f : Matrix ι κ k) (U : L.Sub (Fin F.n × ι)) : F.put (U.scalarComap (kroneckerOneLeft _ f)) = (F.put U).scalarComap f := by
  rw [Axis.put, Axis.put, ← F.packing.pack_kcomap]; congr 1; ext; simp

theorem rk_unpacked (f : Matrix (ι × κ) μ k) {U : Fin n → L.Sub (Fin F.n × ι)} {V : Fin n → L.Sub (Fin G.n × κ)} (u : ∀ j, On F.Sᶜ (U j))
    (v : ∀ j, On F.Sᶜ (V j)) (u' : ∀ j, On G.Sᶜ (F.put (U j))) (v' : ∀ j, On G.Sᶜ (V j)) :
    rk (unpacked f U V) = F.width * G.width * rk (product fun j => mix f (F.put (U j)) (G.put (V j))) := by
  have a (j) : F.put (joined (U j) (V j)) = ((F.put (U j)).left κ).right _ ⊔ inter fun i : ι => (V j).comap ((Mat.pull (i, ·)).right _) := by
    rw [joined, F.place_sup (by in_class) (by in_class), F.place_right_eq_self (by in_class)]
    congr 1; ext; simp [put_inter_eq_inter_put, F.factorSubspace_comap]
  have o (j) : On G.Sᶜ (F.put (joined (U j) (V j))) := by rw [a]; in_class
  have b (j) : G.put (F.put (joined (U j) (V j))) = (F.put (U j)).left κ ⊔ (G.put (V j)).right ι := by
    rw [a, G.place_sup (by in_class) (by in_class), G.place_right_eq_self (by in_class)]
    congr 1; ext; simp [put_inter_eq_inter_put, G.factorSubspace_comap]
  rw [← F.rank_place (by unfold unpacked joined; in_class), ← G.rank_place, mul_assoc]
  all_goals simp only [unpacked, put_inter_eq_inter_put, Axis.factorSubspace_comap, put_scalarComap, b, product, mix]
  in_class

end GaussianFoundations.Points.Square
