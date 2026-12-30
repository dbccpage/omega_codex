import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.Foundations.Sites.Independence

namespace SteinbergRankThree.Gauss.Monomials
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {K L L' : Lin} [Tensor K] [Tensor L] [Tensor L'] {k : SubField K} {Q ι κ : Type} [Finite ι] [Finite κ]
  (j : SitedFieldEmbedding K L) (c : Maass.PPoint k L') (A : Q → L.Sub Unit) (Y : Q → L'.Sub Unit)

structure Special : Prop where
  rk_eq (q) : rk (Y q) = rk (A q)
  le {α : Type} [Finite α] (g : α → Q) {X} : k X → rk (.pi (A ∘ g) ⊓ j X) ≤ rk (.pi (Y ∘ g) ⊓ c X)

def Cut (U : L.Sub ι) (V : L'.Sub ι) : Prop := ∃ (α : Type) (_ : Finite α) (g : α → Q) (f : Mat ι (α × Unit)) (X : K.Sub ι),
  k X ∧ U = j X ⊓ (pi (A ∘ g)).comap f ∧ c X ⊓ (pi (Y ∘ g)).comap f ≤ V

inductive Sums (T : Set Site) : L.Sub Unit → L'.Sub Unit → Prop
  | one {U V} : Cut j c A Y U V → rk V = rk U → On T U → On T V → Sums T U V
  | sup {U V U' V'} : Sums T U V → Sums T U' V' → Sums T (U ⊔ U') (V ⊔ V')

variable {j c A Y}

theorem rk_pi_congr {X : ι → L.Sub κ} {X' : ι → L'.Sub κ} (h : ∀ i, rk (X i) = rk (X' i)) : rk (pi X) = rk (pi X') := by
  have := Fintype.ofFinite ι
  simp [h]

theorem excess_comap_eq (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) : exc X (Z.comap f) = exc (X.map f) Z := by
  have := rk_exact f (X ⊓ Z.comap f)
  rw [map_inf_comap, inf_assoc, inf_of_le_right (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

namespace Cut
variable {U U' : L.Sub ι} {V V' : L'.Sub ι}

theorem const {X : K.Sub ι} (m : k X) : Cut j c A Y (j X) (c X) :=
  ⟨Empty, inferInstance, Empty.elim, 0, X, m, by ext; simp, inf_le_left⟩

theorem var (q) : Cut j c A Y (A q) (Y q) :=
  ⟨Unit, inferInstance, fun _ => q, .pull Prod.snd, ⊤, k.top, by ext; simp, fun x => by simp⟩

theorem inf : Cut j c A Y U V → Cut j c A Y U' V' → Cut j c A Y (U ⊓ U') (V ⊓ V') := by
  rintro ⟨α, _, g, f, X, m, rfl, l⟩ ⟨β, _, g', f', X', m', rfl, l'⟩
  let F := (Mat.pull (Equiv.sumProdDistrib α β Unit)).comp (f.pair f')
  have e {L : Lin} (A : Q → L.Sub Unit) : (pi (A ∘ Sum.elim g g')).comap F = (pi (A ∘ g)).comap f ⊓ (pi (A ∘ g')).comap f' := by
    ext; simp [F]
  refine ⟨α ⊕ β, inferInstance, Sum.elim g g', F, _, k.inf m m', by rw [e, j.map_inf, inf_inf_inf_comm], ?_⟩
  grw [e, c.inf_le m m', inf_inf_inf_comm]; exact inf_le_inf l l'

theorem comap (p : Mat κ ι) : Cut j c A Y U V → Cut j c A Y (U.comap p) (V.comap p) := by
  rintro ⟨α, _, g, f, X, m, rfl, l⟩
  refine ⟨α, ‹_›, g, f.comp p, X.comap p, k.comap m, by simp [comap_inf, comap_comap], ?_⟩
  grw [← l, comap_inf, comap_comap, c.comap_le p m]

theorem rk_le (s : Special j c A Y) : Cut j c A Y U V → rk U ≤ rk V := by
  rintro ⟨α, _, g, f, X, m, rfl, l⟩
  have : exc (c X) ((pi (Y ∘ g)).comap f) ≤ exc (j X) ((pi (A ∘ g)).comap f) := by
    grw [excess_comap_eq, excess_comap_eq, c.map_le f m, ← j.map_map, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, c.rk_eq (k.map m), j.rk_eq, inf_comm (j _),
      s.le g (k.map m), inf_comm]
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, c.rk_eq m, j.rk_eq] at this
  linarith [rk_mono l]

end Cut

namespace Sums
variable {T T' : Set Site} {U U' : L.Sub Unit} {V V' : L'.Sub Unit}

theorem on (h : Sums j c A Y T U V) : On T U ∧ On T V := by
  induction h with
  | one _ _ u v => exact ⟨u, v⟩
  | sup _ _ a b => exact ⟨(On T).sup a.1 b.1, (On T).sup a.2 b.2⟩

theorem mono (h : Sums j c A Y T U V) (l : T ⊆ T') : Sums j c A Y T' U V := by
  induction h with
  | one h r u v => exact one h r (On.mono u l) (On.mono v l)
  | sup _ _ a b => exact a.sup b

theorem inf (h : Sums j c A Y T U V) (h' : Sums j c A Y T' U' V') (d : Disjoint T T') : Sums j c A Y (T ∪ T') (U ⊓ U') (V ⊓ V') := by
  induction h with
  | sup p q a b =>
    rw [(On.indep p.on.1 h'.on.1 d).sup_inf (On.indep q.on.1 h'.on.1 d), (On.indep p.on.2 h'.on.2 d).sup_inf (On.indep q.on.2 h'.on.2 d)]
    exact a.sup b
  | one h r u v => induction h' with
    | sup p q a b =>
      rw [(On.indep u p.on.1 d).inf_sup (On.indep u q.on.1 d), (On.indep v p.on.2 d).inf_sup (On.indep v q.on.2 d)]
      exact a.sup b
    | one h' r' u' v' =>
      exact one (h.inf h') (by rw [(On.indep u u' d).rk_inf, (On.indep v v' d).rk_inf, r, r']) ((On _).inf (On.inl u) (On.inr u'))
        ((On _).inf (On.inl v) (On.inr v'))

theorem exists_map (h : Sums j c A Y T U V) : ∃ (ι : Type) (_ : Finite ι) (f : Mat ι Unit) (X : L.Sub ι) (Z : L'.Sub ι),
    Cut j c A Y X Z ∧ rk Z = rk X ∧ U = X.map f ∧ V = Z.map f := by
  induction h with
  | one h r => exact ⟨Unit, inferInstance, 1, _, _, h, r, by simp, by simp⟩
  | sup _ _ a b =>
    obtain ⟨ι, _, f, X, Z, h, r, rfl, rfl⟩ := a
    obtain ⟨κ, _, f', X', Z', h', r', rfl, rfl⟩ := b
    have e {L : Lin} (X : L.Sub ι) (X' : L.Sub κ) : X.map f ⊔ X'.map f' = (X.prod X').map (f.comp .fst + f'.comp .snd) := by
      ext x; simp only [mem_sup, mem_map, mem_prod]
      refine ⟨?_, fun ⟨a, m, e⟩ => ⟨_, ⟨_, m.1, rfl⟩, _, ⟨_, m.2, rfl⟩, by simpa using e⟩⟩
      rintro ⟨_, ⟨a, m, rfl⟩, _, ⟨b, n, rfl⟩, rfl⟩
      exact ⟨Sum.elim a b, ⟨m, n⟩, by simp⟩
    exact ⟨_, inferInstance, _, X.prod X', Z.prod Z', (h.comap _).inf (h'.comap _), by simp [r, r'], e .., e ..⟩

theorem rk_le (h : Sums j c A Y T U V) (s : Special j c A Y) : rk V ≤ rk U := by
  obtain ⟨ι, _, f, X, Z, t, r, rfl, rfl⟩ := h.exists_map
  have b : Cut j c A Y (⊥ : L.Sub Unit) ⊥ := by simpa using Cut.const (j := j) (c := c) (A := A) (Y := Y) (ι := Unit) k.bot
  linarith [(t.inf (b.comap f)).rk_le s, rk_exact f X, rk_exact f Z]

end Sums
end SteinbergRankThree.Gauss.Monomials
