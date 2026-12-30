import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.Basic

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {S T Q : Set Site} {M Y : K.Mod (α × ι)}
  {B : K.Mod κ} {J : K.Sub (ι × κ)} {X : α → K.Mod ι} {r δ θ : ℝ}

def term (Y : K.Mod (α × ι)) (a : α) : K.Mod ι := Y.map (.pull (a, ·))

def contract : Mat ((α × ι) × α × κ) (ι × κ) := .of fun x p => ∑ a, x ((a, p.1), a, p.2)

theorem le_pi_iff_term : Y ≤ .pi X ↔ ∀ a, term Y a ≤ X a :=
  ⟨fun h a => by rintro _ ⟨x, m, rfl⟩; simpa using mem_pi.1 (h m) a, fun h x m => mem_pi.2 fun a => h a ⟨x, m, by simp [funext_iff]⟩⟩

@[simp] theorem term_pi (X : α → K.Mod ι) : term (.pi X) = X := funext fun a => (le_pi_iff_term.1 le_rfl a).antisymm fun x m => by
  classical
  exact ⟨fun p => (Pi.single a x : α → _) p.1 p.2, mem_pi.2 fun b => by by_cases h : b = a <;> simp [h, m, ← Pi.zero_def], by simp [funext_iff]⟩

theorem term_mono (l : Y ≤ M) (a) : term Y a ≤ term M a := by unfold term; gcongr

theorem twist_term_le (l : twist θ M ≤ Y) (a) : twist θ (term M a) ≤ term Y a := (Hom.map_map ..).trans_le (term_mono l a)

theorem twist_terms_le (l : twist θ M ≤ Y) : twist θ (Finset.univ.sup (term M)) ≤ Finset.univ.sup (term Y) :=
  twist_le_iff.2 (Finset.sup_le fun a m => twist_le_iff.1 ((twist_term_le l a).trans (Finset.le_sup m)))

theorem lies_terms (y : Lies S Y) (s : Finset α) : Lies S (s.sup (term Y)) := Class.finsetSup _ fun _ _ => Class.map _ y

theorem map_contract (y : Lies Tᶜ Y) (b : Lies T B) : (Y ⊡ B.right α).map contract = Finset.univ.sup (term Y) ⊡ B := by
  classical
  let i (a : α) : Mat κ (α × κ) := .of (fun x p => if p.1 = a then x p.2 else 0) fun f x p => by split_ifs <;> simp
  have e : B.right α = Finset.univ.sup fun a => B.map (i a) := by
    refine le_antisymm (fun x m => ?_) (Finset.sup_le fun a _ => ?_)
    · rw [show x = ∑ a, (i a).app fun k => x (a, k) by ext; simp [i]]
      exact sum_mem fun a h => Finset.le_sup (f := fun a => B.map (i a)) h ⟨_, mem_right.1 m a, rfl⟩
    · rintro _ ⟨x, m, rfl⟩; exact mem_right.2 fun b => by by_cases h : b = a <;> simp [i, h, ← Pi.zero_def]; exact m
  rw [e]
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    have := lies_terms y s
    have : Lies T (s.sup fun a => B.map (i a)) := Class.finsetSup _ fun _ _ => Class.map _ b
    rw [Finset.sup_insert, Finset.sup_insert, term, product_sup, Lin.Sub.map_sup, ih, sup_product, product_map _, map_product _, Lin.Sub.map_map]
    congr 2; ext; simp [i, contract]

structure Packs (T Q : Set Site) (π : K.Map (α × κ) Unit) (C : K.Sub Unit) (B : K.Mod κ) (J : K.Sub (ι × κ)) : Prop where
  disjoint : Disjoint T Q
  on_map : On Q π.graph
  on_ker : On Q C
  ker : π.ker = C.pow _
  lies : Lies T B
  off : On Qᶜ J

namespace Packs
variable {π : K.Map (α × κ) Unit} {C : K.Sub Unit} (h : Packs T Q π C B J)
include h

theorem len_eq (m : Lies (T ∪ Q)ᶜ M) (y : Lies (T ∪ Q)ᶜ Y) (w : M ≲ Y) :
    len (π.act (B.right α) • M) (π.act (B.right α) • Y ⊔ sub ((along π _).image (J.comap contract))) =
      exc ⊤ C * len (Finset.univ.sup (term M) ⊡ B) (Finset.univ.sup (term Y) ⊡ B ⊔ sub J) := by
  have ⟨_, _, _, k, b, _⟩ := h
  have v : M ⊡ B.right α ≲ Y ⊡ B.right α := w.product .rfl
  have e : (along π (α × ι)).ker = C.pow _ := by
    ext x
    simpa [along, funext_iff, Unique.forall_iff] using forall_congr' fun i : α × ι => SetLike.ext_iff.1 k fun j => x (i, j)
  have l := len_act_sup (.ofMat contract) _ _ J v
  rw [act_ofMat, act_ofMat, map_contract (by sites) b, map_contract (by sites) b, Lin.Map.preimage_ofMat] at l
  have o : Lies Qᶜ (M ⊡ B.right α) ∧ Lies Qᶜ (Y ⊡ B.right α ⊔ sub (J.comap contract)) := ⟨by sites, by sites⟩
  replace v := v.trans_le (le_sup_left (b := sub (J.comap contract)))
  rw [l, ← act_along π M _, ← act_along π Y _, ← act_sub, ← act_sup]
  generalize M ⊡ B.right α = U, Y ⊡ B.right α ⊔ sub (J.comap contract) = V at *
  have ⟨_, _⟩ := o
  have a := len_smul_right (lat C) U V
  rw [lat_smul, lat_smul, fibreRank_lat, len_inf_of_le inf_le_right] at a
  have d := len_split ((sub C).pow _) (le_sup_right : V ≤ U ⊔ V)
  rw [← lat_smul, smul_sup_eq, len_sup_of_le (smul_le_self (lat_le_ball C)), lat_smul, len_sup, len_sup_of_le le_sup_left] at d
  rw [len_act_act _ U V, e, Lax.map_pow, excess_of_ge₂ le_top, rk_top, Nat.card_unique]
  linear_combination d - a

theorem stable (s : Semistable T B J r δ θ X) (x : ∀ a, Lies (T ∪ Q)ᶜ (X a)) (p : 0 ≤ r) :
    Stable (T ∪ Q) (π.act (B.right α)) ((along π _).image (J.comap contract)) (exc ⊤ C * r) (exc ⊤ C * δ) θ (.pi X) := fun Y i y l => by
  have t := twist_term_le l
  have u := twist_terms_le l
  have j := term_mono i
  rw [term_pi] at t u j
  have a := s _ (Finset.sup_mono_fun fun a _ => j a) (lies_terms (by sites) _) u
  have w (a) : X a ≲ Finset.univ.sup (term Y) := ⟨_, (t a).trans (Finset.le_sup (Finset.mem_univ a))⟩
  have b := len_mono_right (.pi X) (le_pi_iff_term (X := fun _ => Finset.univ.sup (term Y)).2 fun a => Finset.le_sup (Finset.mem_univ a))
  rw [len_pi _ _ w] at b
  rw [h.len_eq (Class.pi _ x) y ⟨_, l⟩, term_pi]
  have := exc_nonneg ⊤ C
  linear_combination exc ⊤ C * (a + r * b)

theorem semistable (s : Stable (T ∪ Q) (π.act (B.right α)) ((along π _).image (J.comap contract)) (exc ⊤ C * r) (exc ⊤ C * δ) θ M)
    (m : Lies (T ∪ Q)ᶜ M) (c : T.Countable) (q : Q.Countable) (p : 0 ≤ r) (t : 0 ≤ θ) (pos : 0 < exc ⊤ C) : Semistable T B J r δ θ (term M) := by
  intro Y _ y l
  obtain ⟨g, f, e, off⟩ := exists_move_avoiding c q (M.prod (sub J)) (by sites [h.off]) y
  rw [Lax.map_prod, prod_inj] at e
  have one (a) : move g (term M a) = term M a := by rw [term, Hom.map_map, e.1]
  have all : move g (Finset.univ.sup (term M)) = Finset.univ.sup (term M) := by simp [Hom.map_finsetSup, one]
  rw [← len_move g, Hom.map_sup, move_product, move_product, all, e.2, Lies.fixed h.lies f]
  simp only [← len_move g (term M _) Y, one]
  rw [← move_le_move_iff (g := g), move_twist, all] at l
  generalize move g Y = Y at *
  have l (a) : twist θ (term M a) ≤ Y := ((twist θ).mono (Finset.le_sup (Finset.mem_univ a))).trans l
  have i : twist θ M ≤ M ⊓ .pi fun _ => Y := le_inf (ValuedField.twist_le _ t) (le_pi_iff_term.2 fun a => (Hom.map_map ..).ge.trans (l a))
  have o : Lies (T ∪ Q)ᶜ (M ⊓ .pi fun _ => Y) := Class.inf _ m (Class.pi _ fun _ => off)
  have a := s _ inf_le_left o i
  rw [h.len_eq m o ⟨_, i⟩, len_inf] at a
  have b := len_mono_left (le_pi_iff_term (Y := M).2 fun _ => le_rfl) (.pi fun _ => Y) (.pi fun a => ⟨_, l a⟩)
  rw [len_pi _ _ fun a => ⟨_, l a⟩] at b
  have j : Finset.univ.sup (term (M ⊓ .pi fun _ => Y)) ≤ Y := Finset.sup_le fun a _ => le_pi_iff_term (X := fun _ => Y).1 inf_le_right a
  have w : _ ≲ _ := ⟨_, twist_terms_le i⟩
  have := h.lies; have o := lies_terms o .univ; have m := lies_terms m .univ
  generalize Finset.univ.sup (term (M ⊓ .pi fun _ => Y)) = V, Finset.univ.sup (term M) = U at *
  have d := len_mono_right (U ⊡ B) (sup_le_sup_right (product_mono_left (Z := B) j) (sub J)) ((w.product (Z := B) .rfl).trans_le le_sup_left)
  refine le_of_mul_le_mul_left ?_ pos
  linear_combination a + exc ⊤ C * (d + r * b)

end Packs
end RankTwoForms.Integers.Frames
