import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Main

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Set GaussianFoundations.Large

structure Twisted (L : Lin) [World L] where
  ι : Type
  [finite : Finite ι]
  X : L.Sub ι
  D : ι → Option L.Div

attribute [instance] Twisted.finite

def CopiesDivisors (L : Lin) [World L] : Prop := ∀ {L' : Lin} [World L'] (φ : Ext L L'), φ.Keeps → (Neutral : Class L').HasSwaps →
  ∀ (U : L'.Div) {α : Type} [Countable α] (T : α → Twisted L), ∃ V, ∀ n,
    vol (fun i => ((T n).D i).elim V id) (T n).X = vol (fun i => ((T n).D i).elim U φ.div) (φ (T n).X)

theorem exists_large {L : Lin} [World L] {P : Type} [Infinite P] (π : PrimeDivisors L P) (s : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Keeps ∧ Integers.Large L' ∧ CopiesDivisors L' := by
  obtain ⟨m, A, h⟩ := exists_generic_above s
  let B := h.rich.part (.id _) h.rich.representedDivisors h.rich.sup_mem fun _ => id
  obtain ⟨ψ, keeps, p, q⟩ := B.exists_ext m.base m.keeps (fun _ _ => h.rich.base) h.rich.div
  let m₀ : Extension L := ⟨_, ψ, keeps, B.hasSwaps m.swaps⟩
  have (a) (ha : a ∈ A) : ∃ b : El m₀, b.map B.ext' = a :=
    ⟨⟨fun n => h.rich.cls.toLin _ (h.rich.cls_sub ha n), _, _, ⟨a, ha, .refl _⟩, rfl⟩, rfl⟩
  choose! down up using this
  have low : Keeps A down := fun _ r x hx H =>
    (holds_ext (m := m₀) B.ext' B.keeps p q r fun i => down (x i)).1 (by simp only [up _ (hx _)]; exact H)
  have sub {ι : Type} [Finite ι] (X : m₀.N.Sub ι) : ∃ a ∈ A, (down a).get ι = X := (B.up_mem X).imp fun a ⟨ha, e⟩ =>
    ⟨ha, B.ext'.eq_iff.1 <| (El.get_map (m := m₀) (m' := m) B.ext' _ ι).symm.trans ((congrArg (El.get · ι) (up _ ha)).trans e)⟩
  have div (V : m₀.N.Div) : ∃ a ∈ A, Same (down a).div V := (B.div_mem V).imp fun a ⟨ha, e⟩ =>
    ⟨ha, (Same.div_iff B.ext').1 (by rw [← up _ ha] at e; exact e)⟩
  choose d hd same using div
  refine ⟨_, _, ψ, keeps, ⟨m₀.swaps, fun φ k s σ _ X V Y => ?_⟩, fun φ k s U α _ T => ?_⟩
  on_goal 1 => replace k := k.keeps (ψ.weak.primes π)
  all_goals
    let m' := m₀.further φ k s
    let f (a : El m) : El m' := (down a).map φ
    have high : Keeps A f := fun _ r x hx H => (holds_ext (m := m₀) (m' := m') φ k (fun _ _ _ => rfl) (fun _ => rfl) r _).2 (low r x hx H)
    have fd V : Same (f (d V)).div (φ.div V) := (Same.div_iff φ).2 (same V)
    have get a (ι : Type) [Finite ι] : (f a).get ι = φ ((down a).get ι) := El.get_map (m := m₀) (m' := m') φ _ ι
  · choose a ha e using fun n => sub (X n)
    have fa n : (f (a n)).get (σ n) = φ (X n) := (get ..).trans (congrArg (φ ·) (e n))
    obtain ⟨t, g, l, r, k', mem, back⟩ := h m' f high _
      (((countable_range fun n => f (a n)).union (countable_range fun n => f (d (V n)))).union (countable_range fun n => El.of (m := m') (Y n)))
    simp only [union_subset_iff, range_subset_iff] at l
    obtain ⟨P, _, i, j, s, ki, kj, H⟩ := r.exists_embedding_of_preserves_relations (m' := m₀) (g := fun b => down (g b)) (fun _ r x hx H => low r _ (fun _ => mem _) (k' r x hx H)) φ
    refine ⟨P, _, i, j, s, ki.slopes, kj.slopes, fun n => ⟨((H _ (l.2 n)).1 (σ n)).imp fun _ h => h.1.trans (El.get_of _),
      ((H _ (l.1.1 n)).1 (σ n)).imp fun _ h => ⟨h.1.trans (fa n), h.2.trans (φ.eq_iff.1 ?_)⟩, (H _ (l.1.2 n)).2 _ (fd _) ((Same.div_iff φ).1 ?_)⟩⟩
    · have := fd (V n); rw [← back _ (l.1.2 n) ⟨_, hd _, rfl⟩] at this; exact this
    · exact (get ..).symm.trans ((congrArg (El.get · (σ n)) (back _ (l.1.1 n) ⟨_, ha n, rfl⟩)).trans (fa n))
  · choose a ha e using fun n => sub (T n).X
    let b (x : Σ n, (T n).ι) : El m' := ((T x.1).D x.2).elim ⟨⊥, U⟩ fun V => f (d V)
    obtain ⟨t, g, l, -, k', mem, back⟩ := h m' f high _ ((countable_range fun n => f (a n)).union (countable_range b))
    simp only [union_subset_iff, range_subset_iff] at l
    have K : Keeps t fun x => f (g x) := fun _ r x hx H => high r _ (fun _ => mem _) (k' r x hx H)
    refine ⟨(down (g ⟨⊥, U⟩)).div, fun n => ?_⟩
    have := K.vol_eq (l.1 n) (d := fun i => b ⟨n, i⟩) fun _ => l.2 _
    rw [back _ (l.1 n) ⟨_, ha n, rfl⟩, get, e] at this
    refine (φ.vol_eq ..).symm.trans (((Same.vol_eq (fun i => ?_) _).symm.trans this).trans (Same.vol_eq (fun i => ?_) _))
    · have := l.2 ⟨n, i⟩
      dsimp only [b] at this ⊢
      generalize (T n).D i = V at this
      cases V
      exacts [.refl _, (congrArg (Same ·.div _) (back _ this ⟨_, hd _, rfl⟩)).mpr (fd _)]
    · dsimp only [b]
      cases (T n).D i
      exacts [.refl _, fd _]

end GaussianFoundations.Motives.GaloisCurveConstruction
