import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence

noncomputable section

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations Finset

variable {κ σ S : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {D W k : κ → ℕ} (E : Graded sec D)

abbrev part (c : κ → ℕ) (l : c + W ≤ D) : Graded sec W :=
  have t {b} (h : b ≤ W) : c + b ≤ D := le_trans (by gcongr) l
  have u {a d b : κ → ℕ} (e : a + d = b) : c + a + d = c + b := by rw [add_assoc, e]
  { L := E.L
    top a := E.top (c + a)
    bot a := E.bot (c + a)
    bot_le _ := E.bot_le _
    act a b := E.act (c + a) (c + b)
    act_top e h := E.act_top (u e) (t h)
    act_bot e h := E.act_bot (u e) (t h)
    act_one h := E.act_one (t h)
    act_add e h := E.act_add (u e) (t h)
    act_mul e f h := E.act_mul (u e) (u f) (t h) }

variable {E} in
abbrev Sub.part (A : E.Sub) (c : κ → ℕ) (l : c + W ≤ D) : (E.part c l).Sub :=
  ⟨fun a => A.obj (c + a), fun _ => A.bot_le _, fun _ => A.le_top _, (A.graded.part c l).act_top⟩

theorem defect_part (c) (l : c + W ≤ D) (a d) {n} (s : Fin n → S) : (E.part c l).defect a d s = E.defect (c + a) d s := by
  simp only [defect, chains, koszul, add_assoc]

variable {E} in
theorem Regular.part [DecidableEq κ] {n : κ → ℕ} {x : ∀ j, Fin (n j) → S} {ε} (h : E.Regular x ε) (c) (l : c + W ≤ D) :
    (E.part c l).Regular x ε := fun j a k => (E.defect_part c l ..).trans_le (h j _ (le_trans (by rw [add_assoc]; gcongr) l))

variable {E} in
theorem Kills.part {d s} (h : E.Kills d s) (c) (l : c + W ≤ D) : (E.part c l).Kills d s := fun a k => by
  simpa only [KillsAt, add_assoc] using h (c + a) (le_trans (by rw [add_assoc]; gcongr) l)

abbrev modulo (A : E.Sub) : Graded sec D := E.whole.quot A A.le_top

variable [Fintype κ] (J : Finset σ) {d : σ → κ → ℕ} {w : σ → S} (h : ∀ c, w c ∈ sec (d c))

def multiples : E.Sub where
  obj k := E.bot k ⊔ E.top k ⊓ {c ∈ J | ∀ j, d c j ≤ k j}.sup fun c => (E.act (k - d c) k (w c)).image (E.top (k - d c))
  bot_le _ := le_sup_left
  le_top k := sup_le (E.bot_le k) inf_le_left
  act_mem {a δ b s x} e l m t := by
    refine Lin.Map.mem_preimage.1 (SetLike.le_def.1 (sup_le (fun x t => ?_) (inf_le_right.trans (Finset.sup_le fun c k => ?_))) t)
    · exact Lin.Map.mem_preimage.2 (SetLike.le_def.1 le_sup_left (E.act_bot e l m t))
    rw [mem_filter] at k
    have u : a - d c + d c = a := tsub_add_cancel_of_le k.2
    have o : d c ≤ b := e ▸ le_add_right k.2
    have v : a - d c + δ = b - d c := e ▸ tsub_add_eq_add_tsub k.2
    refine Lin.Map.image_le_iff.2 fun y t => ?_
    have p := E.act_top v (tsub_le_self.trans l) m t
    rw [Lin.Map.mem_preimage, Lin.Map.mem_preimage, act_comm u e v l m (h c) t]
    exact SetLike.le_def.1 le_sup_right (Lin.Sub.mem_inf.2 ⟨E.act_top (tsub_add_cancel_of_le o) l (h c) p,
      SetLike.le_def.1 (le_sup (b := c) (mem_filter.2 ⟨k.1, o⟩)) (Lin.Map.mem_image.2 ⟨_, p, rfl⟩)⟩)

variable {E J h}

theorem act_mem_multiples {c a x} (m : c ∈ J) (e : a + d c = k) (l : k ≤ D) (t : x ∈ E.top a) : E.act a k (w c) x ∈ (E.multiples J h).obj k := by
  have o : d c ≤ k := e ▸ le_add_self
  obtain rfl : a = k - d c := eq_tsub_of_add_eq e
  exact SetLike.le_def.1 le_sup_right (Lin.Sub.mem_inf.2 ⟨E.act_top e l (h c) t,
    SetLike.le_def.1 (le_sup (b := c) (mem_filter.2 ⟨m, o⟩)) (Lin.Map.mem_image.2 ⟨_, t, rfl⟩)⟩)

theorem multiples_induction {x} (m : x ∈ (E.multiples J h).obj k) (G : AddSubgroup (Unit → E.L.M)) (b : ∀ x ∈ E.bot k, x ∈ G)
    (s : ∀ c ∈ J, ∀ a, a + d c = k → ∀ x ∈ E.top a, E.act a k (w c) x ∈ G) : x ∈ G := by
  obtain ⟨y, u, z, ⟨-, v⟩, rfl⟩ := Lin.Sub.mem_sup.1 m
  refine add_mem (b y u) (sup_induction (p := fun X : E.L.Sub Unit => X.group ≤ G) _root_.bot_le (fun _ p _ q => sup_le p q) (fun c m x t => ?_) v)
  obtain ⟨x, o, rfl⟩ := Lin.Map.mem_image.1 t
  exact s c (mem_filter.1 m).1 _ (tsub_add_cancel_of_le (mem_filter.1 m).2) x o

theorem mem_multiples {x} (l : k ≤ D) {a : σ → κ → ℕ} (e : ∀ c ∈ J, a c + d c = k) : x ∈ (E.multiples J h).obj k ↔
    ∃ y : σ → Unit → E.L.M, (∀ c, y c ∈ E.top (a c)) ∧ x - ∑ c ∈ J, E.act (a c) k (w c) (y c) ∈ E.bot k := by
  classical
  refine ⟨fun m => ?_, fun ⟨y, t, b⟩ => ?_⟩
  · let f : (σ → Unit → E.L.M) →+ _ := .mk' (fun y => ∑ c ∈ J, E.act (a c) k (w c) (y c)) (by simp [sum_add_distrib])
    have := multiples_induction m ((E.bot k).group ⊔ .map f (.pi .univ fun c => (E.top (a c)).group)) (fun _ => AddSubgroup.mem_sup_left)
      fun c m b u x t => AddSubgroup.mem_sup_right <| by
        obtain rfl := add_right_cancel (u.trans (e c m).symm)
        exact ⟨Pi.single c x, AddSubgroup.single_mem_pi .. |>.2 fun _ => t, (sum_eq_single_of_mem c m (by simp +contextual)).trans (by simp)⟩
    obtain ⟨b, o, _, ⟨y, t, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 this
    exact ⟨y, fun c => t c trivial, by simpa [f] using o⟩
  · simpa using add_mem ((E.multiples J h).bot_le k b) (sum_mem fun c m => act_mem_multiples m (e c m) l (t c))

end SteinbergRankThree.Picard.Graded
