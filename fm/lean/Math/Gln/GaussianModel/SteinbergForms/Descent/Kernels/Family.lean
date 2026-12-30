import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Operations

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Filter

variable {Ω Ω' : Lin} {J I Λ : Type} [Preorder J] [DecidableEq I]

variable (Ω Λ) in
structure Form where
  α : Type
  [fintype : Fintype α]
  width : Λ → ℤ
  exp : α → Λ → ℤ
  sub : Ω.Sub α
  exp_nonneg (c) : 0 ≤ exp c
  exp_le (c) : exp c ≤ width

attribute [instance] Form.fintype

abbrev Form.line [DecidableEq Λ] (l : Λ) (v : ℕ) (g : Ω.Sub (Fin (v + 1))) : Form Ω Λ :=
  ⟨Fin (v + 1), Pi.single l v, fun c => Pi.single l (c : ℕ), g, by simp, fun c => Pi.single_le_single.2 (by omega)⟩

abbrev Form.map (s : Form Ω Λ) (φ : GaussianFoundations.Hom Ω Ω') : Form Ω' Λ := { s with sub := φ s.sub }

variable (Ω J Λ) in
structure Family where
  ι : Type
  [finite : Finite ι]
  d : Mat ι ι
  sub : (Λ → ℤ) → ℤ → J → Ω.Sub ι
  move : (Λ → ℤ) → ι → ι
  dd {M : Type} [AddCommGroup M] (x : ι → M) : d.app (d.app x) = 0
  mono (j n) : Monotone (sub j n)
  d_mem {j n S x} : x ∈ sub j n S → d.app x ∈ sub j (n + 1) S
  bounded (j) : ∀ᶠ n in cofinite, ∀ S, sub j n S = ⊥
  move_zero (i) : move 0 i = i
  move_add (a b i) : move (a + b) i = move a (move b i)
  d_move {M : Type} [AddCommGroup M] (a) (x : ι → M) (i) : d.app (fun i => x (move a i)) i = d.app x (move a i)
  move_mem {a j j' n S x} : 0 ≤ a → j + a ≤ j' → x ∈ sub j n S → (fun i => x (move a i)) ∈ sub j' n S

attribute [instance] Family.finite
attribute [simp] Family.dd Family.move_zero

namespace Family
variable (F F' : Family Ω J Λ) (s : Form Ω Λ) (j : Λ → ℤ)

abbrev twist : Cx Ω J := ⟨F.ι, F.d, F.sub j, F.dd, F.mono j, F.d_mem, F.bounded j⟩

abbrev t (a : Λ → ℤ) : Mat F.ι F.ι := .pull (F.move a)

theorem sub_mono {j j' : Λ → ℤ} (h : j ≤ j') (n S) : F.sub j n S ≤ F.sub j' n S := fun _ m => by
  simpa using F.move_mem le_rfl (by simpa using h) m

@[simps] def monomial {a j j' : Λ → ℤ} (h : 0 ≤ a) (l : j + a ≤ j') : (F.twist j).Hom (F.twist j') :=
  ⟨F.t a, fun x => by simpa [funext_iff] using F.d_move a x, fun m => by simpa using F.move_mem h l m⟩

structure Exact [DecidableEq Λ] (l : Λ) : Prop where
  sup (n S) : F.sub (j + Pi.single l 1) n S = F.sub j n S ⊔ (F.sub j n S).map (F.t (Pi.single l 1))
  inf (n S) : F.sub j n S = F.sub (j + Pi.single l 1) n S ⊓ (F.sub (j + Pi.single l 1) n S).comap (F.t (Pi.single l 1))

abbrev tens {α : Type} [Finite α] (g : Ω.Sub α) : Family Ω J Λ where
  ι := F.ι × α
  d := .of (fun x p => F.d.app (fun i => x (i, p.2)) p.1) fun g _ _ => by simp [Mat.app_natural]
  sub j n S := (F.sub j n S).tens g
  move a p := (F.move a p.1, p.2)
  dd x := by ext; simp
  mono j n _ _ l _ h := mem_tens.2 ⟨fun c => F.mono j n l ((mem_tens.1 h).1 c), (mem_tens.1 h).2⟩
  d_mem h := by simpa using ⟨fun c => F.d_mem ((mem_tens.1 h).1 c), app_mem F.d (mem_tens.1 h).2⟩
  bounded j := (F.bounded j).mono fun n h S => le_bot_iff.1 fun x m => by simp_all [funext_iff]
  move_zero := by simp
  move_add := by simp [F.move_add]
  d_move a x p := by simpa using F.d_move a (fun i => x (i, p.2)) p.1
  move_mem h l m := mem_tens.2 ⟨fun c => F.move_mem h l ((mem_tens.1 m).1 c), fun i => (mem_tens.1 m).2 (F.move _ i)⟩

@[simps] def hom : ((F.tens s.sub).twist (j - s.width)).Hom (F.twist j) where
  mat := .of fun x i => ∑ c, x (F.move (s.exp c) i, c)
  comm x := by
    ext i
    simp only [Mat.of_app, ← Finset.sum_fn, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => F.d_move _ (fun i => x (i, c)) i
  mem h := by
    simp only [Mat.of_app, ← Finset.sum_fn]
    exact sum_mem fun c _ => F.move_mem (s.exp_nonneg c) (by grw [s.exp_le c]; simp) ((mem_tens.1 h).1 c)

section
variable (F : Family Ω (Finset I) Λ) (k : I)

@[simps] def arrow : (((F.tens s.sub).twist (j - s.width)).comap (·.erase k) fun _ _ => Finset.erase_subset_erase k).Hom
    ((F.twist j).comap (insert k) fun _ _ => Finset.insert_subset_insert k) :=
  ⟨(F.hom s j).mat, (F.hom s j).comm, fun h => F.mono _ _ ((Finset.erase_subset ..).trans (Finset.subset_insert ..)) ((F.hom s j).mem h)⟩

abbrev coin : Family Ω (Finset I) Λ where
  ι := F.ι × s.α ⊕ F.ι
  d := (F.arrow s 0 k).cone.d
  sub j := (F.arrow s j k).cone.sub
  move a := Sum.map (fun p => (F.move a p.1, p.2)) (F.move a)
  dd := (F.arrow s 0 k).cone.dd
  mono j := (F.arrow s j k).cone.mono
  d_mem {j} := (F.arrow s j k).cone.d_mem
  bounded j := (F.arrow s j k).cone.bounded
  move_zero := by simp
  move_add := by simp [F.move_add]
  d_move a x := by
    rintro (p | i)
    · simpa using F.d_move a (fun i => x (.inl (i, p.2))) p.1
    · simpa [← F.move_add, add_comm a] using F.d_move a (fun i => x (.inr i)) i
  move_mem h l m := mem_prod.2 ⟨(F.tens s.sub).move_mem h (by grw [← l]; rw [add_sub_right_comm]) (mem_prod.1 m).1, F.move_mem h l (mem_prod.1 m).2⟩

theorem twist_coin : (F.coin s k).twist j = (F.arrow s j k).cone := rfl

end

structure Iso where
  e : F'.ι ≃ F.ι
  sign : F'.ι → ℤˣ
  comm {M : Type} [AddCommGroup M] (x : F.ι → M) (i) : F'.d.app (fun i => sign i • x (e i)) i = sign i • F.d.app x (e i)
  mem_iff {j n S x} : (fun i => sign i • x (e i)) ∈ F'.sub j n S ↔ x ∈ F.sub j n S
  e_move (a i) : e (F'.move a i) = F.move a (e i)
  sign_move (a i) : sign (F'.move a i) = sign i

variable {F F'}

@[simps] def Iso.hom (f : F.Iso F') (j : Λ → ℤ) : (F.twist j).Hom (F'.twist j) :=
  ⟨.of (fun x i => f.sign i • x (f.e i)) (by simp [Units.smul_def]), fun x => by simpa [funext_iff] using f.comm x, fun h => by simpa using f.mem_iff.2 h⟩

end Family
end SteinbergForms.Descent
