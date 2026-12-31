import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations

noncomputable section

open Discrete Function Filter

namespace FontaineMazurTheory.System.Constants

@[ext] structure Summand (α β : Type) [AddCommGroup α] [AddCommGroup β] where
  put : α →+ β
  get : β →+ α
  get_put : ∀ a, get (put a) = a

abbrev Indices : Type := ℕ → ∀ q : ℕ+, ZMod q

variable {α β γ : Type} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]

namespace Summand

attribute [simp] get_put

theorem ext' {r s : Summand α β} (h : ∀ a, r.put a = s.put a) (h' : ∀ b, r.get b = s.get b) : r = s :=
  Summand.ext (AddMonoidHom.ext h) (AddMonoidHom.ext h')

def trans (r : Summand α β) (s : Summand β γ) : Summand α γ := ⟨s.put.comp r.put, r.get.comp s.get, by simp⟩

@[simp] theorem trans_put (r : Summand α β) (s : Summand β γ) (a) : (r.trans s).put a = s.put (r.put a) := rfl

@[simp] theorem trans_get (r : Summand α β) (s : Summand β γ) (c) : (r.trans s).get c = r.get (s.get c) := rfl

@[simps] def inl : Summand α (α × β) := ⟨.inl .., .fst .., fun _ => rfl⟩

@[simps] def inr : Summand β (α × β) := ⟨.inr .., .snd .., fun _ => rfl⟩

def rename (f : ℕ ↪ ℕ) : Summand Indices Indices where
  put := ExtendByZero.hom _ f
  get := .mk' (· ∘ f) fun _ _ => rfl
  get_put ω := extend_comp f.injective ω 0

variable (f g : ℕ ↪ ℕ) (ω : Indices)

theorem rename_inclusion_apply (n) : (rename f).put ω (f n) = ω n := f.injective.extend_apply ω 0 n

theorem rename_inclusion_of_not_mem_range {n} (h : ¬∃ m, f m = n) : (rename f).put ω n = 0 := 
  extend_apply' ω (0 : Indices) n h

theorem rename_inclusion_inclusion : (rename g).put ((rename f).put ω) = (rename (f.trans g)).put ω :=
  (f.injective.extend_comp g.injective ω 0).symm

theorem rename_projection_inclusion (ne : ∀ m n, f m ≠ g n) : (rename g).get ((rename f).put ω) = 0 :=
  funext fun n => rename_inclusion_of_not_mem_range f ω fun ⟨m, h⟩ => ne m n h

structure Within (r : Summand α Indices) (K : Finset Site) : Prop where
  put : ∀ a q n, (q, n) ∉ K → r.put a n q = 0
  get : ∀ ω : Indices, (∀ q n, (q, n) ∈ K → ω n q = 0) → r.get ω = 0

theorem Within.mono {r : Summand α Indices} {J K} (h : r.Within J) (le : J ⊆ K) : r.Within K :=
  ⟨fun a q n hn => h.put a q n fun m => hn (le m), fun ω hω => h.get ω fun q n m => hω q n (le m)⟩

end Summand

variable (α) in
@[ext] structure Slot where
  summand : Summand α Indices
  finite : ∃ K, summand.Within K

namespace Slot

theorem eventually_within (p : Slot α) : ∀ᶠ K in atTop, p.summand.Within K :=
  eventually_atTop.2 (p.finite.imp fun _ h _ => h.mono)

def part (p : Slot β) (r : Summand α β) : Slot α :=
  ⟨r.trans p.summand, p.finite.imp fun _ h => ⟨fun a => h.put (r.put a), fun ω hω => by simp [h.get ω hω]⟩⟩

theorem part_part (p : Slot γ) (s : Summand β γ) (r : Summand α β) : (p.part s).part r = p.part (r.trans s) := rfl

theorem part_injective (p : Slot β) : Injective (p.part (α := α)) := fun r s h => by
  have h : r.trans p.summand = s.trans p.summand := congr(($h).summand)
  exact Summand.ext' (fun a => by simpa using congr(p.summand.get (($h).put a)))
    fun b => by simpa using congr(($h).get (p.summand.put b))

def std (K : Finset Site) : Slot (Pattern K) where
  summand.put := .mk' (fun w n q => if h : (q, n) ∈ K then w ⟨(q, n), h⟩ else 0) fun w w' => by
    ext n q
    by_cases h : (q, n) ∈ K <;> simp [h]
  summand.get := .mk' (fun ω s => ω s.1.2 s.1.1) fun _ _ => rfl
  summand.get_put _ := funext fun s => dif_pos s.2
  finite := ⟨K, fun _ _ _ h => dif_neg h, fun _ h => funext fun s => h _ _ s.2⟩

theorem std_inclusion_projection (K : Finset Site) (ω : Indices) (n q) :
    (std K).summand.put ((std K).summand.get ω) n q = if (q, n) ∈ K then ω n q else 0 := rfl

theorem eventually_part (p : Slot α) : ∀ᶠ K in atTop, ∃ r, (std K).part r = p := by
  filter_upwards [p.eventually_within] with K h
  have put a : (std K).summand.put ((std K).summand.get (p.summand.put a)) = p.summand.put a := by
    ext n q
    rw [std_inclusion_projection, ite_eq_left_iff]
    exact fun hn => (h.put a q n hn).symm
  have get ω : p.summand.get ((std K).summand.put ((std K).summand.get ω)) = p.summand.get ω := by
    rw [← sub_eq_zero, ← map_sub]
    exact h.get _ fun q n hn => by simp [std_inclusion_projection, hn]
  exact ⟨⟨(std K).summand.get.comp p.summand.put, p.summand.get.comp (std K).summand.put, by simp [put]⟩,
    Slot.ext (Summand.ext' put get)⟩

theorem exists_parts (p : Slot α) (q : Slot β) : ∃ K r s, (std K).part r = p ∧ (std K).part s = q :=
  let ⟨K, ⟨r, hr⟩, s, hs⟩ := (p.eventually_part.and q.eventually_part).exists
  ⟨K, r, s, hr, hs⟩

def map (p : Slot α) (f : ℕ ↪ ℕ) : Slot α where
  summand := p.summand.trans (.rename f)
  finite := by
    obtain ⟨K, h⟩ := p.finite
    have mem q n (hn : (q, n) ∈ K) : (q, f n) ∈ K.image (Prod.map id f) := Finset.mem_image_of_mem _ hn
    refine ⟨K.image (Prod.map id f), fun a q n hn => ?_, fun ω hω => h.get _ fun q n hn => hω _ _ (mem q n hn)⟩
    by_cases ex : ∃ m, f m = n
    · obtain ⟨m, rfl⟩ := ex
      rw [Summand.trans_put, Summand.rename_inclusion_apply]
      exact h.put a q m fun hm => hn (mem q m hm)
    · rw [Summand.trans_put, Summand.rename_inclusion_of_not_mem_range _ _ ex]; rfl

theorem map_part (p : Slot β) (r : Summand α β) (f) : (p.part r).map f = (p.map f).part r := rfl

@[simp] theorem map_refl (p : Slot α) : p.map (.refl ℕ) = p :=
  Slot.ext (Summand.ext' (fun _ => funext (Summand.rename_inclusion_apply (.refl ℕ) _)) fun _ => rfl)

theorem map_map (p : Slot α) (f g) : (p.map f).map g = p.map (f.trans g) :=
  Slot.ext (Summand.ext' (fun _ => Summand.rename_inclusion_inclusion f g _) fun _ => rfl)

theorem map_projection_inclusion (p : Slot α) (q : Slot β) {f g : ℕ ↪ ℕ} (ne : ∀ m n, f m ≠ g n) (a) :
    (q.map g).summand.get ((p.map f).summand.put a) = 0 :=
  (congrArg q.summand.get (Summand.rename_projection_inclusion f g _ ne)).trans (map_zero _)

theorem exists_prod (p : Slot α) (q : Slot β) :
    ∃ s : Slot (α × β), s.part .inl = p.map IndexRelabelling.even ∧ s.part .inr = q.map IndexRelabelling.odd := by
  have h := map_projection_inclusion p q Move.even_ne_odd
  have h' := map_projection_inclusion q p fun m n => (Move.even_ne_odd n m).symm
  generalize p.map IndexRelabelling.even = p at *
  generalize q.map IndexRelabelling.odd = q at *
  obtain ⟨K, hp, hq⟩ := (p.eventually_within.and q.eventually_within).exists
  refine ⟨⟨⟨p.summand.put.coprod q.summand.put, p.summand.get.prod q.summand.get, by simp [h, h']⟩, K,
    fun a c n hn => by simp [hp.put _ c n hn, hq.put _ c n hn], fun ω hω => by simp [hp.get ω hω, hq.get ω hω]⟩,
    Slot.ext (Summand.ext' (fun a => ?_) fun _ => rfl), Slot.ext (Summand.ext' (fun a => ?_) fun _ => rfl)⟩
  · change p.summand.put a + q.summand.put 0 = _
    simp
  · change p.summand.put 0 + q.summand.put a = _
    simp

instance : Unique (Slot Unit) where
  default := ⟨⟨0, 0, fun _ => rfl⟩, ∅, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  uniq p := Slot.ext (Summand.ext' (fun _ => map_zero p.summand.put) fun _ => rfl)

end Slot

end FontaineMazurTheory.System.Constants
