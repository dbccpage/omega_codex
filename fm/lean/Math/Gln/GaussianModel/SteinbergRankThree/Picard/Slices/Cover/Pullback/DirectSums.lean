import Gln.GaussianModel.Foundations.Classes.GraphMaps
import Gln.GaussianModel.Foundations.Ultralimits.Subquotient

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Power
open GaussianFoundations Lin.Sub

variable {L : Lin} {α ι κ : Type} [Finite α]

def curry : (ι × α → L.M) →+ (ι → α → L.M) := .mk' Function.curry fun _ _ => rfl

theorem curry_mat (f : Mat ι κ) (x : ι × α → L.M) : curry ((Subquot.mat α f).app x) = f.app (curry x) := by
  rw [Subquot.mat_app]; ext k a; exact f.app_natural (Pi.evalAddMonoidHom _ a) (curry x) k

theorem comap_map (f : Mat ι κ) (A : AddSubgroup (ι → α → L.M)) : (A.map f.app).comap curry = (A.comap curry).map (Subquot.mat α f).app := by
  ext y
  refine ⟨fun ⟨x, m, e⟩ => ⟨Function.uncurry x, m, Function.curry_injective ((curry_mat f _).trans e)⟩, ?_⟩
  rintro ⟨x, m, rfl⟩; exact ⟨curry x, m, (curry_mat f x).symm⟩

theorem comap_comap (f : Mat ι κ) (A : AddSubgroup (κ → α → L.M)) :
    (A.comap f.app).comap curry = (A.comap curry).comap (Subquot.mat α f).app := by
  ext y; simp only [AddSubgroup.mem_comap, curry_mat]

variable [Finite ι] [Finite κ]

variable (L α) in
abbrev lin : Lin where
  M := α → L.M
  IsSub A := L.IsSub (A.comap curry)
  top := L.top
  inf h k := L.inf h k
  map f A h := comap_map f A ▸ L.map _ h
  comap f A h := comap_comap f A ▸ L.comap _ h

def flat {ι : Type} : (lin L α).Sub ι ≃o L.Sub (ι × α) where
  toFun X := ⟨X.group.comap curry, X.isSub⟩
  invFun X := ⟨X.group.comap (.mk' Function.uncurry fun _ _ => rfl), X.isSub⟩
  map_rel_iff' := ⟨fun h x m => h (x := Function.uncurry x) m, fun h _ m => h m⟩

@[simp] theorem mem_flat {ι : Type} {X : (lin L α).Sub ι} {x} : x ∈ flat X ↔ (fun i a => x (i, a)) ∈ X := .rfl

@[simp] theorem mem_flat_symm {ι : Type} {X : L.Sub (ι × α)} {x} : x ∈ flat.symm X ↔ (fun p => x p.1 p.2) ∈ X := .rfl

def sum (X : α → L.Sub ι) : (lin L α).Sub ι := flat.symm ((pi X).reindex (.prodComm ..))

@[simp] theorem mem_sum {X : α → L.Sub ι} {x} : x ∈ sum X ↔ ∀ a, (x · a) ∈ X a := by simp [sum]

theorem sum_inf (X Y : α → L.Sub ι) : sum X ⊓ sum Y = sum fun a => X a ⊓ Y a := by ext; simp [forall_and]

def matrix [Fintype α] (f : α → α → L.Map ι κ) : (lin L α).Map ι κ :=
  ⟨fun x k b => ∑ a, f b a (x · a) k,
    flat.symm ((Lin.Map.matrix f).graph.comap (.pull (Sum.elim (fun p => (.inl p.2, p.1)) fun p => (.inr p.2, p.1)))), fun x y => by
      simpa [Lin.Sub.Rel, Lin.Map.mem_graph, funext_iff] using forall_comm⟩

theorem matrix_apply [Fintype α] (f : α → α → L.Map ι κ) (x b) : (matrix f x · b) = ∑ a, f b a (x · a) :=
  funext fun _ => by rw [Finset.sum_apply]; rfl

variable [Ranked L] [Nonempty α]

instance : Ranked (lin L α) :=
  have p : (0 : ℝ) < Nat.card α := mod_cast Nat.card_pos
  .of (fun X => rk (flat X) / Nat.card α) (by simpa using div_self p.ne')
    (fun f X => by
      rw [← add_div, ← rk_exact (Subquot.mat α f) (flat X), show flat (X ⊓ ker f) = flat X ⊓ flat (ker f) from rfl]
      congr 3
      · congr 1; ext x; exact (SetLike.ext_iff.1 (comap_comap f ⊥) x).trans (map_eq_zero_iff (curry (L := L)) Function.curry_injective)
      · ext x; exact SetLike.ext_iff.1 (comap_map f X.group) x)
    (by intro ι _ X Y h; exact div_lt_div_of_pos_right (rk_strictMono (α := L.Sub (ι × α)) (flat.strictMono h)) p)

theorem rk_eq (X : (lin L α).Sub ι) : rk X = rk (flat X) / Nat.card α := by classical exact dite_eq_left ‹Finite ι›

theorem rk_sum [Fintype α] (X : α → L.Sub ι) : rk (sum X) = (∑ a, rk (X a)) / Nat.card α :=
  (rk_eq _).trans (by rw [sum, OrderIso.apply_symm_apply, rk_reindex, rk_pi])

theorem excess_sum₂ [Fintype α] (X Y : α → L.Sub ι) : exc (sum X) (sum Y) = (∑ a, exc (X a) (Y a)) / Nat.card α := by
  simp only [excess_eq_rank_sub_rank_inf₂, sum_inf, rk_sum, Finset.sum_sub_distrib, sub_div]

theorem excess_le_of_coordinates {A B : (lin L α).Sub ι} {G : α → Prop} {A' B' : α → L.Sub ι} {ε} (o : 0 ≤ ε) (h : ∀ a, G a → exc (A' a) (B' a) ≤ ε)
    (p : ∀ f ∈ A, ∀ a, G a → (f · a) ∈ A' a) (q : ∀ f ∈ A, (∀ a, G a → (f · a) ∈ B' a) → f ∈ B) : exc A B ≤ ε := by
  classical
  have := Fintype.ofFinite α
  let F (Z : α → L.Sub ι) := sum fun a => if G a then Z a else ⊤
  have M {Z f} : f ∈ F Z ↔ ∀ a, G a → (f · a) ∈ Z a := mem_sum.trans (forall_congr' fun a => by by_cases g : G a <;> simp [g])
  calc exc A B ≤ exc A (A ⊓ F B') := excess_mono₃ le_rfl fun f m => q f m.1 (M.1 m.2)
    _ = exc A (F B') := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_left_idem]
    _ ≤ exc (F A') (F B') := excess_mono₃ (fun f m => M.2 (p f m)) le_rfl
    _ ≤ ε := (excess_sum₂ ..).trans_le <| div_le_of_le_mul₀ (by positivity) o <|
      (Finset.sum_le_card_nsmul _ _ ε fun a _ => by by_cases g : G a <;> simp [g, h, o]).trans (by simp [mul_comm])

end SteinbergRankThree.Picard.Slices.Power
