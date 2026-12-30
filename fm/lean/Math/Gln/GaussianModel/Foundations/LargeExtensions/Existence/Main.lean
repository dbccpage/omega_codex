import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Limits

noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub Set
variable {L : Lin} [World L] {m m' : Extension L}

def El.map (φ : Ext m.N m'.N) (a : El m) : El m' := ⟨fun n => φ (a.sub n), φ.div a.div⟩

theorem El.get_map (φ : Ext m.N m'.N) (a : El m) (ι : Type) [Finite ι] : (a.map φ).get ι = φ (a.get ι) := (φ.map_reindex ..).symm

theorem holds_ext (φ : Ext m.N m'.N) (k : φ.Keeps) (p : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), φ (m.base X) = m'.base X)
    (q : ∀ D, φ.div (m.base.div D) = m'.base.div D) {n} (r : Symbol L n) (x : Fin n → El m) : r.Holds (fun i => (x i).map φ) ↔ r.Holds x := by
  cases r with
  | ht n r => exact (and_congr_left' φ.bdl_iff).trans (and_congr_right fun b => by simp only [El.map, φ.ht_eq b])
  | bound n w a c l => exact ⟨bound_of_ext φ, k l⟩
  | _ => simp only [Symbol.Holds, El.map, ← φ.map_inf, ← φ.map_map, ← φ.map_comap, ← φ.map_perm, ← p, ← q, φ.eq_iff, φ.rk_eq, φ.dist_eq,
      φ.vol_eq, divisorDegree_abs_div, ← φ.div.map_smul, ← φ.div.map_add, ← φ.div_sup, Same.div_iff]

theorem exists_large {P : Type} [Infinite P] (π : PrimeDivisors L P) (s : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Keeps ∧ Integers.Large L' := by
  obtain ⟨m, A, h⟩ := exists_generic_above s
  let B := h.rich.part (.id _) h.rich.representedDivisors h.rich.sup_mem fun _ => id
  obtain ⟨ψ, keeps, p, q⟩ := B.exists_ext m.base m.keeps (fun _ _ => h.rich.base) h.rich.div
  let m₀ : Extension L := ⟨_, ψ, keeps, B.hasSwaps m.swaps⟩
  refine ⟨_, _, ψ, keeps, m₀.swaps, fun φ k s σ _ X V Y => ?_⟩
  replace k := k.keeps (ψ.weak.primes π)
  let m' := m₀.further φ k s
  have (a) (ha : a ∈ A) : ∃ b : El m₀, b.map B.ext' = a :=
    ⟨⟨fun n => h.rich.cls.toLin _ (h.rich.cls_sub ha n), _, _, ⟨a, ha, .refl _⟩, rfl⟩, rfl⟩
  choose! down up using this
  have low : Keeps A down := fun _ r x hx H =>
    (holds_ext (m := m₀) B.ext' B.keeps p q r fun i => down (x i)).1 (by simp only [up _ (hx _)]; exact H)
  let f (a : El m) : El m' := (down a).map φ
  choose a ha e using fun n => B.up_mem (X n)
  choose d hd same using fun n => B.div_mem (V n)
  have fa n : (f (a n)).get (σ n) = φ (X n) := (El.get_map (m := m₀) (m' := m') φ _ (σ n)).trans <| φ.eq_iff.2 <| B.ext'.eq_iff.1 <|
    (El.get_map (m := m₀) (m' := m) B.ext' _ (σ n)).symm.trans ((congrArg (El.get · (σ n)) (up _ (ha n))).trans (e n))
  have fd n : Same (f (d n)).div (φ.div (V n)) := (Same.div_iff φ).2 <| (Same.div_iff B.ext').1 <| by
    have := same n; rw [← up _ (hd n)] at this; exact this
  obtain ⟨t, g, l, r, k', mem, back⟩ := h m' f (fun _ r x hx H => (holds_ext (m := m₀) (m' := m') φ k (fun _ _ _ => rfl) (fun _ => rfl) r _).2 (low r x hx H)) _
    (((countable_range fun n => f (a n)).union (countable_range fun n => f (d n))).union (countable_range fun n => El.of (m := m') (Y n)))
  simp only [union_subset_iff, range_subset_iff] at l
  obtain ⟨P, _, i, j, s, ki, kj, H⟩ := r.exists_embedding_of_preserves_relations (m' := m₀) (g := fun b => down (g b)) (fun _ r x hx H => low r _ (fun _ => mem _) (k' r x hx H)) φ
  refine ⟨P, _, i, j, s, ki.slopes, kj.slopes, fun n => ⟨((H _ (l.2 n)).1 (σ n)).imp fun _ h => h.1.trans (El.get_of _),
    ((H _ (l.1.1 n)).1 (σ n)).imp fun _ h => ⟨h.1.trans (fa n), h.2.trans (φ.eq_iff.1 ?_)⟩, (H _ (l.1.2 n)).2 _ (fd n) ((Same.div_iff φ).1 ?_)⟩⟩
  · have := fd n; rw [← back _ (l.1.2 n) ⟨_, hd n, rfl⟩] at this; exact this
  · exact (El.get_map (m := m₀) (m' := m') φ _ (σ n)).symm.trans ((congrArg (El.get · (σ n)) (back _ (l.1.1 n) ⟨_, ha n, rfl⟩)).trans (fa n))

end GaussianFoundations.Large
