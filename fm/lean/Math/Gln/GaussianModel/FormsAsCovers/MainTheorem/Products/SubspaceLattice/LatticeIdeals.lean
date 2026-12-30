import Mathlib.Tactic
import Mathlib.Order.Ideal
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section

namespace FormsAsCovers.Summit.Products.Union

open Order Filter Topology

variable {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L'] {I J : Order.Ideal L} {x y : L} {l : L → L'} {u : L' → L}

def image (h : Monotone l) (I : Order.Ideal L) : Order.Ideal L' where
  carrier := {y | ∃ x ∈ I, y ≤ l x}
  lower' := fun _ _ k ⟨x, m, e⟩ => ⟨x, m, k.trans e⟩
  nonempty' := ⟨⊥, ⊥, I.bot_mem, bot_le⟩
  directed' := fun _ ⟨x, m, e⟩ _ ⟨y, n, f⟩ => ⟨_, ⟨_, Ideal.sup_mem m n, le_rfl⟩, e.trans (h le_sup_left), f.trans (h le_sup_right)⟩

theorem mem_image (h : Monotone l) (m : x ∈ I) : l x ∈ image h I := ⟨x, m, le_rfl⟩

theorem image_le (h : Monotone l) {J : Order.Ideal L'} : image h I ≤ J ↔ ∀ x ∈ I, l x ∈ J :=
  ⟨fun k _ m => k (mem_image h m), fun k _ ⟨x, m, e⟩ => J.lower e (k x m)⟩

theorem gc (h : GaloisConnection l u) : GaloisConnection (image h.monotone_l) (image h.monotone_u) := fun _ J =>
  (image_le _).trans ⟨fun k x m => ⟨_, k x m, h.le_u_l x⟩, fun k _ m => let ⟨_, n, e⟩ := k m; J.lower (h.l_le e) n⟩

theorem image_principal (h : Monotone l) (x : L) : image h (.principal x) = .principal (l x) :=
  le_antisymm ((image_le h).2 fun _ m => h m) fun _ m => ⟨x, le_rfl, m⟩

theorem image_image {L'' : Type*} [Lattice L''] [BoundedOrder L''] {k : L' → L''} (h : Monotone l) (h' : Monotone k) (I) :
    image h' (image h I) = image (h'.comp h) I :=
  le_antisymm (fun _ ⟨_, ⟨x, m, a⟩, b⟩ => ⟨x, m, b.trans (h' a)⟩) fun _ ⟨_, m, e⟩ => ⟨_, mem_image h m, e⟩

def large (I : Order.Ideal L) : Filter L where
  sets := {s | ∃ x ∈ I, ∀ y ∈ I, x ≤ y → y ∈ s}
  univ_sets := ⟨⊥, I.bot_mem, by simp⟩
  sets_of_superset := fun ⟨x, m, h⟩ k => ⟨x, m, fun y a b => k (h y a b)⟩
  inter_sets := fun ⟨_, m, h⟩ ⟨_, n, k⟩ => ⟨_, Ideal.sup_mem m n, fun y a b => ⟨h y a (le_sup_left.trans b), k y a (le_sup_right.trans b)⟩⟩

instance : (large I).NeBot := ⟨fun h => let ⟨x, m, k⟩ := empty_mem_iff_bot.2 h; k x m le_rfl⟩

theorem eventually_mem (I : Order.Ideal L) : ∀ᶠ x in large I, x ∈ I := ⟨⊥, I.bot_mem, fun _ m _ => m⟩

theorem eventually_ge (m : x ∈ I) : ∀ᶠ y in large I, x ≤ y := ⟨x, m, fun _ _ h => h⟩

theorem frequently_iff {p : L → Prop} : (∃ᶠ x in large I, p x) ↔ ∀ x ∈ I, ∃ y ∈ I, x ≤ y ∧ p y :=
  ⟨fun h _ m => ((eventually_mem I).and_frequently ((eventually_ge m).and_frequently h)).exists,
    fun h ⟨x, m, k⟩ => let ⟨y, a, b, c⟩ := h x m; k y a b c⟩

theorem tendsto_large {α : Type*} {F : Filter α} {f : α → L} : Tendsto f F (large I) ↔ (∀ᶠ a in F, f a ∈ I) ∧ ∀ x ∈ I, ∀ᶠ a in F, x ≤ f a :=
  ⟨fun h => ⟨h (eventually_mem I), fun _ m => h (eventually_ge m)⟩, fun h _ ⟨x, m, k⟩ => (h.1.and (h.2 x m)).mono fun _ a => k _ a.1 a.2⟩

theorem tendsto_image (h : Monotone l) (I) : Tendsto l (large I) (large (image h I)) :=
  tendsto_large.2 ⟨(eventually_mem I).mono fun _ => mem_image h, fun _ ⟨_, m, e⟩ => (eventually_ge m).mono fun _ k => e.trans (h k)⟩

theorem large_principal (x : L) : large (.principal x) = pure x :=
  (NeBot.le_pure_iff inferInstance).1 (le_pure_iff.2 ⟨x, le_rfl, fun _ a b => le_antisymm a b⟩)

variable {α : Type*} {F : Filter α} {f g : α → L}

theorem tendsto_sup (h : Tendsto f F (large I)) (k : Tendsto g F (large J)) : Tendsto (fun a => f a ⊔ g a) F (large (I ⊔ J)) := by
  rw [tendsto_large] at *
  exact ⟨(h.1.and k.1).mono fun _ m => ⟨_, m.1, _, m.2, le_rfl⟩,
    fun _ ⟨x, m, y, n, e⟩ => ((h.2 x m).and (k.2 y n)).mono fun _ l => e.trans (sup_le_sup l.1 l.2)⟩

theorem tendsto_inf (h : Tendsto f F (large I)) (k : Tendsto g F (large J)) : Tendsto (fun a => f a ⊓ g a) F (large (I ⊓ J)) := by
  rw [tendsto_large] at *
  exact ⟨(h.1.and k.1).mono fun _ m => ⟨I.lower inf_le_left m.1, J.lower inf_le_right m.2⟩,
    fun x m => ((h.2 x m.1).and (k.2 x m.2)).mono fun _ l => le_inf l.1 l.2⟩

theorem frequently_iSup {κ : Sort*} [Nonempty κ] {I : κ → Order.Ideal L} {p : L → Prop} (sup : ∀ {x y}, p x → p y → p (x ⊔ y))
    (h : ∀ k, ∃ᶠ x in large (I k), p x) : ∃ᶠ x in large (⨆ k, I k), p x := by
  have k i (x) (m : x ∈ I i) : ∃ y ∈ ⨆ k, I k, x ≤ y ∧ p y := (frequently_iff.1 (h i) x m).imp fun _ a => ⟨le_iSup I i a.1, a.2⟩
  let J : Order.Ideal L := ⟨⟨{x | ∃ y ∈ ⨆ k, I k, x ≤ y ∧ p y}, fun _ _ l ⟨y, a, b, c⟩ => ⟨y, a, l.trans b, c⟩⟩,
    ⟨⊥, k (Classical.arbitrary κ) ⊥ (Ideal.bot_mem _)⟩, fun _ ⟨y, a, b, c⟩ _ ⟨z, d, e, f⟩ =>
      ⟨_, ⟨_, Ideal.sup_mem a d, le_rfl, sup c f⟩, b.trans le_sup_left, e.trans le_sup_right⟩⟩
  exact frequently_iff.2 (iSup_le (a := J) k)

def value (f : L → ℝ) (I : Order.Ideal L) : ℝ := sSup (f '' I)

variable {v : L → ℝ} (h : Monotone v)
include h

theorem le_value (m : x ∈ I) : v x ≤ value v I := le_csSup ⟨v ⊤, Set.forall_mem_image.2 fun _ _ => h le_top⟩ ⟨x, m, rfl⟩

theorem tendsto_value (I) : Tendsto v (large I) (𝓝 (value v I)) :=
  tendsto_order.2 ⟨fun _ l => by
    obtain ⟨_, ⟨x, m, rfl⟩, k⟩ := exists_lt_of_lt_csSup (I.nonempty.image v) l
    exact (eventually_ge m).mono fun _ e => k.trans_le (h e), fun _ l => (eventually_mem I).mono fun _ m => (le_value h m).trans_lt l⟩

theorem value_mono : Monotone (value v) := fun I _ l => le_of_tendsto (tendsto_value h I) ((eventually_mem I).mono fun _ m => le_value h (l m))

theorem value_principal (x) : value v (.principal x) = v x :=
  tendsto_nhds_unique (large_principal x ▸ tendsto_value h (.principal x)) (tendsto_pure_nhds ..)

end FormsAsCovers.Summit.Products.Union
