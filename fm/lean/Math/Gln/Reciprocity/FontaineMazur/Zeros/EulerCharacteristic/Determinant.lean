import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.SelfAvoidingWalks

noncomputable section

open Finset

namespace FontaineMazurTheory.Zeros

variable {ι A : Type*} [DecidableEq ι] [NonUnitalRing A] [Module ℝ A]

def border (M : ι → ι → A) (Z : Finset ι → ℝ) (s : Finset ι) (a b : ι → A) : A :=
  ∑ i ∈ s.attach, a i * (Z (s.erase i) • b i - border M Z (s.erase i) (M i) b)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem i.2

def expansion (τ : A →ₗ[ℝ] ℝ) (M : ι → ι → A) (w : ι → ℝ) (Z : Finset ι → ℝ) (j : ι) (s : Finset ι) : ℝ :=
  w j * Z s - τ (border M Z s (M j) (M · j))

def traceDet (τ : A →ₗ[ℝ] ℝ) (M : ι → ι → A) (w : ι → ℝ) (s : Finset ι) : ℝ :=
  if h : s.Nonempty then
    expansion τ M w (fun t => if _ : #t < #s then traceDet τ M w t else 0) h.choose (s.erase h.choose) else 1
termination_by s.card

variable {τ : A →ₗ[ℝ] ℝ} {M : ι → ι → A} {w w' : ι → ℝ} {Z Z' : Finset ι → ℝ} {s : Finset ι} {a a' b b' : ι → A} {j l : ι}

@[simp] theorem traceDet_empty : traceDet τ M w ∅ = 1 := by rw [traceDet]; simp

theorem border_eq (s : Finset ι) :
    border M Z s a b = ∑ i ∈ s, a i * (Z (s.erase i) • b i - border M Z (s.erase i) (M i) b) := by
  rw [border, sum_attach s fun i => a i * (Z (s.erase i) • b i - border M Z (s.erase i) (M i) b)]

theorem border_congr (hZ : ∀ t ⊆ s, Z t = Z' t) (ha : ∀ i ∈ s, a i = a' i) (hb : ∀ i ∈ s, b i = b' i) :
    border M Z s a b = border M Z' s a' b' := by
  induction s using eraseInduction generalizing a a' with | _ s ih => ?_
  rw [border_eq s, border_eq s]
  refine sum_congr rfl fun i hi => ?_
  rw [ha i hi, hb i hi, hZ _ (erase_subset ..), ih i hi (fun t ht => hZ t (ht.trans (erase_subset ..))) (fun _ _ => rfl)
    fun l hl => hb l (mem_of_mem_erase hl)]

theorem expansion_congr (hw : w j = w' j) (hZ : ∀ t ⊆ s, Z t = Z' t) : expansion τ M w Z j s = expansion τ M w' Z' j s := by
  rw [expansion, expansion, hw, hZ s subset_rfl, border_congr hZ (fun _ _ => rfl) fun _ _ => rfl]

theorem border_add_left : border M Z s (a + a') b = border M Z s a b + border M Z s a' b := by
  simp only [border_eq s, Pi.add_apply, add_mul, sum_add_distrib]

theorem border_map_left (f : A →+ A) (h : ∀ x y, f (x * y) = f x * y) :
    border M Z s (fun i => f (a i)) b = f (border M Z s a b) := by
  simp only [border_eq s, map_sum, h]

theorem border_mul_left (c : A) : border M Z s (fun i => c * a i) b = c * border M Z s a b :=
  border_map_left (.mulLeft c) fun _ _ => (mul_assoc ..).symm

theorem border_single_left (h : j ∈ s) (c : A) :
    border M Z s (Pi.single j c) b = c * (Z (s.erase j) • b j - border M Z (s.erase j) (M j) b) := by
  rw [border_eq s, sum_eq_single_of_mem j h fun i _ ne => by simp [ne], Pi.single_eq_same]

variable [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

theorem border_eq_right (s : Finset ι) :
    border M Z s a b = ∑ i ∈ s, (Z (s.erase i) • a i - border M Z (s.erase i) a (M · i)) * b i := by
  induction s using eraseInduction generalizing a with | _ s ih => ?_
  simp only [border_eq s, mul_sub, sub_mul, sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
  congr 1
  convert sum_sum_erase_comm s fun t i l => a i * ((Z t • M i l - border M Z t (M i) (M · l)) * b l) using 2 with i hi i hi
  · rw [ih i hi, mul_sum]
  · rw [border_eq, sum_mul]; simp only [mul_assoc]

theorem border_add_right : border M Z s a (b + b') = border M Z s a b + border M Z s a b' := by
  simp only [border_eq_right s, Pi.add_apply, mul_add, sum_add_distrib]

theorem border_map_right (f : A →+ A) (h : ∀ x y, f (x * y) = x * f y) :
    border M Z s a (fun i => f (b i)) = f (border M Z s a b) := by
  simp only [border_eq_right s, map_sum, h]

theorem border_single_right (h : j ∈ s) (c : A) :
    border M Z s a (Pi.single j c) = (Z (s.erase j) • a j - border M Z (s.erase j) a (M · j)) * c := by
  rw [border_eq_right s, sum_eq_single_of_mem j h fun i _ ne => by simp [ne], Pi.single_eq_same]

theorem map_border (s : Finset ι) : τ (border M Z s a b) =
    ∑ i ∈ s, (τ (a i * b i) * Z (s.erase i) - τ (border M Z (s.erase i) (fun l => a i * M i l) b)) := by
  simp only [border_eq s, map_sum, mul_sub, map_sub, border_mul_left, mul_smul_comm, map_smul, smul_eq_mul, mul_comm (Z _)]

theorem expansion_eq_walks (loop : ∀ j, M j j = 0) : expansion τ M w Z j s =
    w j * Z s + walks (fun (a : ι → A) i l => a i * M i l) (fun t a => τ (a j) * Z t) s (M j) := by
  rw [walks_unique s (M j) (fun s a => τ (a j) * Z s - τ (border M Z s a (M · j))) fun s a => by rw [map_border s]]
  simp [expansion, loop, sub_eq_add_neg]

variable (comm : ∀ x y, τ (x * y) = τ (y * x)) (loop : ∀ j, M j j = 0)
include comm loop

theorem expansion_comm (hj : j ∉ s) (hl : l ∉ s) (Zj : ∀ t ⊆ s, Z (insert j t) = expansion τ M w Z j t)
    (Zl : ∀ t ⊆ s, Z (insert l t) = expansion τ M w Z l t) :
    expansion τ M w Z j (insert l s) = expansion τ M w Z l (insert j s) := by
  let next := fun (a : ι → A) i l => a i * M i l
  let C := fun j => walks next (fun t a => τ (a j) * Z t) s (M j)
  have key : ∀ j l, l ∉ s → (∀ t ⊆ s, Z (insert l t) = expansion τ M w Z l t) →
      expansion τ M w Z j (insert l s) = w j * (w l * Z s + C l) + (w l * C j + walks next (fun t a =>
        walks next (fun t b => τ (a j) * (τ (b l) * Z t) - τ (a l * b j) * Z t) t (M l)) s (M j)) := by
    intro j l hl Zl
    rw [expansion_eq_walks loop, Zl s subset_rfl, expansion_eq_walks loop, walks_insert _ _ _ _ hl]
    congr 1
    rw [← walks_mul, ← walks_add]
    refine walks_congr _ fun t ht a => ?_
    rw [Zl t ht, expansion_eq_walks loop, walks_sub, walks_mul,
      walks_map next (fun t b => τ (b j) * Z t) t (M l) (fun b i => a l * b i) fun b i => by simp [next, mul_assoc]]
    ring
  rw [key j l hl Zl, key l j hj Zj, walks_comm]
  have : ∀ (a b : ι → A) t, τ (a j) * (τ (b l) * Z t) - τ (a l * b j) * Z t =
      τ (b l) * (τ (a j) * Z t) - τ (b j * a l) * Z t := fun a b t => by rw [comm]; ring
  simp only [this]
  ring

theorem traceDet_eq (h : j ∈ s) : traceDet τ M w s = expansion τ M w (traceDet τ M w) j (s.erase j) := by
  induction s using Finset.strongInduction generalizing j with | _ s ih => ?_
  obtain ⟨l, hl, e⟩ : ∃ l ∈ s, traceDet τ M w s = expansion τ M w (traceDet τ M w) l (s.erase l) := by
    have ne : s.Nonempty := ⟨j, h⟩
    refine ⟨_, ne.choose_spec, ?_⟩
    rw [traceDet, dif_pos ne]
    exact expansion_congr rfl fun t ht => dif_pos ((card_le_card ht).trans_lt (card_erase_lt_of_mem ne.choose_spec))
  rcases eq_or_ne j l with rfl | ne
  · exact e
  have key : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → ∀ t ⊆ (s.erase l).erase j,
      traceDet τ M w (insert j t) = expansion τ M w (traceDet τ M w) j t := fun j hj l hl ne t ht => by
    rw [ih _ ((insert_subset (mem_erase.2 ⟨ne, hj⟩) (ht.trans (erase_subset ..))).trans_ssubset (erase_ssubset hl))
      (mem_insert_self ..), erase_insert fun m => notMem_erase _ _ (ht m)]
  have := expansion_comm comm loop (by simp) (by simp) (key j h l hl ne) (erase_right_comm (s := s) ▸ key l hl j h ne.symm)
  rwa [insert_erase (mem_erase.2 ⟨ne, h⟩), erase_right_comm, insert_erase (mem_erase.2 ⟨ne.symm, hl⟩), ← e, eq_comm] at this

theorem traceDet_congr (h : ∀ j ∈ s, w j = w' j) : traceDet τ M w s = traceDet τ M w' s := by
  induction s using Finset.strongInduction with | _ s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  rw [traceDet_eq comm loop hj, traceDet_eq comm loop hj]
  exact expansion_congr (h j hj) fun t ht =>
    ih t (ht.trans_ssubset (erase_ssubset hj)) fun l hl => h l (mem_of_mem_erase (ht hl))

theorem traceDet_sub_single_of_subset {t : Finset ι} (h : t ⊆ s.erase j) (c : ℝ) :
    traceDet τ M (w - Pi.single j c) t = traceDet τ M w t :=
  traceDet_congr comm loop fun l hl => by simp [ne_of_mem_erase (h hl)]

theorem traceDet_sub_single (h : j ∈ s) (c : ℝ) :
    traceDet τ M (w - Pi.single j c) s = traceDet τ M w s - c * traceDet τ M w (s.erase j) := by
  rw [traceDet_eq comm loop h, traceDet_eq comm loop h,
    expansion_congr rfl fun t ht => traceDet_sub_single_of_subset comm loop ht c]
  simp only [expansion, Pi.sub_apply, Pi.single_eq_same]
  ring

theorem border_sub_single (h : j ∈ s) (c : ℝ) : border M (traceDet τ M (w - Pi.single j c)) s a b =
    border M (traceDet τ M w) s a b - c • border M (traceDet τ M w) (s.erase j) a b := by
  induction s using eraseInduction generalizing a with | _ s ih => ?_
  rw [border_eq (s.erase j), border_eq s, border_eq s, ← add_sum_erase _ _ h, ← add_sum_erase _ _ h, add_sub_assoc, smul_sum,
    ← sum_sub_distrib, traceDet_sub_single_of_subset comm loop subset_rfl,
    border_congr (fun t ht => traceDet_sub_single_of_subset comm loop ht c) (fun _ _ => rfl) fun _ _ => rfl]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hj : j ∈ s.erase i := mem_erase.2 ⟨(ne_of_mem_erase hi).symm, h⟩
  rw [ih i (mem_of_mem_erase hi) hj, traceDet_sub_single comm loop hj, erase_right_comm, ← mul_smul_comm, ← mul_sub]
  congr 1
  module

theorem continuous_traceDet (s : Finset ι) : Continuous (traceDet τ M · s) := by
  suffices Continuous (traceDet τ M · s) ∧ ∀ a b, Continuous fun w => τ (border M (traceDet τ M w) s a b) from this.1
  induction s using eraseInduction with | _ s ih => ?_
  refine ⟨?_, fun a b => ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simpa using continuous_const
    simp only [traceDet_eq comm loop hj]
    exact ((continuous_apply j).mul (ih j hj).1).sub ((ih j hj).2 _ _)
  · simp only [map_border s]
    exact continuous_finsetSum _ fun i hi => (continuous_const.mul (ih i hi).1).sub ((ih i hi).2 _ _)

end FontaineMazurTheory.Zeros
