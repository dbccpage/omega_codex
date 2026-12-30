import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.FormulaPreservation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.DefinableSpanApproximation

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Products.Union

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {s : ℚ≥0} {E : Stage F} {e g : Point}
  (K : Rounding F.first) (K' : Rounding F.second) (m : Mult ι)

def twice (E : Stage F) : Family (K.on (E.pow m)) := { K.family (E.pow m) with Op := fun e u => ∃ v : E.Endo e, (v.pow _).pow _ = u }

theorem formula_inner {N} (h : (K.family E).Formula g N) : (twice K m E).Formula g (N.inner m) := by
  have base : (K.family E).base.inner m = (twice K m E).base := K.inner_rel m
  induction h with
  | top p => rw [Sub.inner_top]; exact .top p
  | base p => rw [base]; exact .base p
  | sup _ _ h k => rw [Sub.inner_sup]; exact h.sup k
  | inf _ _ h k => rw [Sub.inner_inf]; exact h.inf k
  | push z o _ h => obtain ⟨v, rfl⟩ := o; rw [Sub.inner_sup, base, Endo.inner_push]; exact h.push z ⟨v, rfl⟩
  | pull z o p _ h => obtain ⟨v, rfl⟩ := o; rw [Endo.inner_pull]; exact h.pull z ⟨v, rfl⟩ p
  | @solve _ _ _ _ _ s _ _ _ _ _ y _ _ h k =>
    rw [Sub.inner_sup, base]
    let t n : System _ _ ((K.on (E.pow m)).M n) := ⟨(s n).a, (s n).b, fun j i => ⟨fun a b => innerMap (((s n).u j i).app a b),
      fun _ _ _ _ h k x v => funext₂ fun l r => congrFun (((s n).u j i).comm h k x (v · r)) l⟩⟩
    convert Family.Formula.solve (𝒟 := twice K m E) (s := t) ⟨y.left, y.right, y.zero, fun j i => (y.op j i).imp
        (fun z n => by simp only [t, z n]; rfl) fun ⟨e, _, ⟨v, q⟩, z⟩ => ⟨e, _, ⟨v, rfl⟩, fun n => by cases q; exact ⟨(z n).1, by simp only [t, ← (z n).2]; rfl⟩⟩⟩ h k using 2
    have sum {α : Type} [Fintype α] {n a} (v : α → (((E.pow m).pow K.toMult).M n).obj a) (r) : ((∑ i, v i) · r) = ∑ i, (v i · r) :=
      funext fun l => (congrFun (Finset.sum_apply l ..) r).trans ((Finset.sum_apply ..).trans (Finset.sum_apply l _ fun i => (v i · r)).symm)
    refine le_antisymm (fun n a v x => ?_) fun n a _ ⟨w, x, e⟩ => Sub.mem_inner.2 fun r =>
      ⟨fun i => (w i · r), ⟨fun i => Sub.mem_inner.1 (x.1 i) r, fun j => Set.mem_of_eq_of_mem (sum (fun i => ((t n).u j i).app _ _ (w i)) r).symm (Sub.mem_inner.1 (x.2 j) r)⟩, e ▸ rfl⟩
    choose w x e using Sub.mem_inner.1 x
    exact ⟨fun i l r => w r i l, ⟨fun i => Sub.mem_inner.2 (x · |>.1 i), fun j => Sub.mem_inner.2 fun r => Set.mem_of_eq_of_mem (sum _ r) ((x r).2 j)⟩,
      funext₂ fun l r => congrFun (e r) l⟩

theorem def_kind {I} (h : (K.both K' E).Def g I) : (kind s E _ _).Def g I := by
  have image {g e} (u : Fin (d + 1) → (K.on (K'.on E)).Endo e) (k : ∀ l, ∃ u', IsKind s (u l) u') (z : e .slow = 0) (p : ∃ g₀ : Point, g₀.Pos ∧ g₀ + e = g) :
      (kind s E _ _).Formula g (Finset.univ.sup fun l => (u l).push ⊤) := by
    obtain ⟨g, p, rfl⟩ := p
    exact Finset.sup_induction (.base (p.add e)) (fun _ a _ => a.sup) fun l _ => sup_bot_eq ((u l).push ⊤) ▸ Family.Formula.push (𝒟 := kind s E _ _) z (k l) (.top p)
  have one {g} := image (g := g) (K.endo _) (⟨_, isKind_first K ·⟩) (by simp)
  have two {g} (p : (K.both K' E).Has g) : (kind s E _ _).Def g (K.both K' E).bot := Family.Formula.isDef <|
    (one (p.exists_add (le_add_right (Pi.single_le_single.2 K.e_le)))).sup <| by
      rw [Rounding.pow_rel]; exact image _ (⟨_, isKind_second K' ·⟩) (by simp) (p.exists_add (le_add_left (Pi.single_le_single.2 K'.e_le)))
  refine add_zero g ▸ h.imp 0 (two · |>.add 0) bot_le (fun ⟨v, e⟩ => e ▸ ⟨_, isKind_pow v⟩) fun p a => .sup ?_ ((two p).add 0)
  obtain ⟨J, _, _, _, _, rfl, -, -, -, -, h⟩ := a
  exact Family.Def.imp (𝒟 := twice K K'.toMult E) (.of_frequently ((tendsto_image (Sub.inner_mono _ _) J).frequently (h.isDef.frequently.mono fun _ k => (formula_inner K _ k).isDef)))
    0 (fun p => (one (p.exists_add (Pi.single_le_single.2 K.e_le))).isDef.add 0) bot_le (fun ⟨v, e⟩ => e ▸ ⟨_, isKind_pow v⟩) fun _ => False.elim

theorem lowers : Lowers (K.both K' E) := by
  rintro _ _ - ⟨J, J₀, g, δ, U, rfl, rfl, pos, le, k, h⟩
  refine ⟨_, ((U.inner _).isDef h.le).sup ((K.isFine (by simp) (K'.on E)).plain (.bot h.isDef.has)), h.inner _, (eventually_lt_nhds pos).mono fun t l => ?_⟩
  obtain ⟨J, h⟩ := k.exists_add (lower δ t)
  rw [show lower (g + δ) t = g + lower δ t from funext fun i => add_tsub_assoc_of_le (by cases i <;> simp [l.le]) _]
  exact ⟨_, ⟨J, J₀, g, _, U, rfl, rfl, by simpa [lower], fun i => by cases i <;> simp [lower]; exact le .two, k, h⟩, h.inner _⟩

theorem _root_.FormsAsCovers.Summit.Products.Lat.Rounding.trims (E : Stage F) : (K.both K' E).Trims := Bridges.trims (K.isFine_both K' E) (lowers K K')

end FormsAsCovers.Summit.Products.Bridges
