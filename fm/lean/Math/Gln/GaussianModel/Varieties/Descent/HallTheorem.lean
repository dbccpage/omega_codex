import Gln.GaussianModel.Varieties.Descent.CountableMarks
import Gln.GaussianModel.Varieties.Descent.Realisation
import Gln.GaussianModel.Varieties.MarkedSpace.HallMarriage
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula Slices GaussianFoundations.Laurent Filter
open GaussianFoundations (Site)
open FormsAsCovers.Hall (IsUnits)
variable {F : Type} [OpField F] {S S' T : Set Site} {q : ℕ → Fin 2 → Fin 2 → F} {E : Fin 2 → Fin 2 → F} {μ : ℕ → F} {x y ψ : F} {δ η : ℝ} {A B C : Submodule F F} {a b : Fin 2}

variable (E ψ a b) in
def entry : F := ∑ r, E r a * ψ * E b r

theorem keeping_pre (k : x ∈ keeping A) (c : Commute x y) : x ∈ keeping (pre A y) := fun v m => mem_pre.2 ((c.right_comm v).symm ▸ k _ m)

theorem lies_entry (h : ∀ a b, Lies T (E a b)) (k : Lies T ψ) : Lies T (entry E ψ a b) := (lying F T).sum_mem fun _ _ => mul_mem (mul_mem (h ..) k) (h ..)

section
variable (u : IsUnits E)
include u

theorem mul_entry (c d) : E c d * entry E ψ a b = E c a * ψ * E b d := by simp [entry, -Fin.sum_univ_two, Finset.mul_sum, ← mul_assoc, u.mul]
theorem entry_mul (c d) : entry E ψ a b * E c d = E c a * ψ * E b d := by simp [entry, -Fin.sum_univ_two, Finset.sum_mul, mul_assoc, u.mul]
theorem commute_entry (c d) : Commute (E c d) (entry E ψ a b) := (mul_entry u c d).trans (entry_mul u c d).symm

variable (kA : ∀ a b, E a b ∈ keeping A) (kC : ∀ a b, E a b ∈ keeping C)
include kA kC

theorem exc_eq_two_mul_exc_img : exc A C = 2 * exc (img A (E 0 0)) C := by
  rw [← relDim_img_img_of_idempotent (by simp [u.mul]) (kC 0 0), exc, exc, ← img_sup, Marked.Marriage.rdim_eq_card_mul_rdim_corner u 0 kC, Marked.Marriage.rdim_eq_card_mul_rdim_corner u 0 fun a b => keeping_sup (kA a b) (kC a b)]
  simp [mul_sub]

theorem excess_img_entry_le : exc (img A (entry E ψ a b)) C ≤ 2 * exc (img (img A (E a a)) ψ) (pre C (E b b)) := by
  rw [exc_eq_two_mul_exc_img u (fun _ _ => keeping_img (kA _ _) (commute_entry u ..)) kC, img_img, entry_mul u, ← img_img, relDim_img_eq_relDim_pre, ← img_img]
  exact mul_le_mul_of_nonneg_left (relDim_mono (img_mono (img_le.2 fun v m => ⟨_, kA 0 a v m, by simp [mul_assoc, u.mul]⟩))
    fun v m => by simpa [mul_assoc, u.mul] using kC b 0 _ m) (by simp)
end

theorem Near.sup {Λ} (h : Near (Made (F ∙ μ ·) Λ) A) (k : Near (Made (F ∙ μ ·) Λ) B) : Near (Made (F ∙ μ ·) Λ) (A ⊔ B) := fun η p =>
  let ⟨X, a, b⟩ := h _ (half_pos p); let ⟨_, c, d⟩ := k _ (half_pos p)
  ⟨_, a.sup c, add_halves η ▸ .trans (by simpa only [sup_comm] using b.sup B) (d.sup X)⟩

namespace IsCode
variable [RamanujanBound.IsHard (lin F)] (h : IsCode S S' q μ)
include h

omit [RamanujanBound.IsHard (lin F)] in
theorem keeps (m : Made (F ∙ μ ·) (lying F (S ∪ S')ᶜ) A) (l : Lies S x) (c : ∀ j, Commute x (μ j)) : x ∈ keeping A :=
  m.keeps (fun j => (projects_span (h.idem j)).keeps (c j).symm) fun _ k => commute_lies k l

variable (cT : T.Countable) (d : Disjoint (S ∪ S') T) (s : Finset ℕ) (pos : 0 < η)
include cT d pos

theorem marriage (a : Definable (words (fun x : lying F S => x.1) (lying F (S ∪ S')ᶜ)) A) (c : Definable (words (fun x : lying F S => x.1) (lying F (S ∪ S')ᶜ)) C) :
    ∃ W ψ, Near (Made (F ∙ μ ·) (withQubits q .univ (lying F (S ∪ S')ᶜ))) W ∧ (∀ x, Lies S x → (∀ j, Commute x (μ j)) → x ∈ keeping W) ∧ Lies Tᶜ ψ ∧
      (∀ j ∈ s, exc (img (F ∙ μ j) ψ) (F ∙ μ j) ≤ η) ∧ exc A W + exc W C ≤ exc (img A ψ) C + η := by
  have u := h.units 0
  have lq a b : Lies (S ∪ S') (q 0 a b) := (h.lies ..).mono Set.subset_union_right
  have mem {x : F} (l) := arrow_mem_words (fun x : lying F (S ∪ S') => RingHom.id F x) (lying F (S ∪ S')ᶜ) ⟨x, l⟩
  have le : words (fun x : lying F S => x.1) (lying F (S ∪ S')ᶜ) ≤ _ := words_le (fun x => mem (Lies.mono x.2 Set.subset_union_left)) fun _ => mem_words
  have kp {A} (d : Definable (words (fun x : lying F S => x.1) (lying F (S ∪ S')ᶜ)) A) a b : q 0 a b ∈ keeping A := d.keeps fun _ m =>
    (words_le (B := .centralizer {q 0 a b}) (fun x : lying F S => forall_eq.2 (commute_lies (h.lies ..) x.2 h.disjoint.symm))
      (fun _ l => forall_eq.2 (commute_lies (lq a b) l disjoint_compl_right)) m _ rfl).symm
  obtain ⟨W, w, f⟩ := Formula.marriage (ρ := .id F) h.countable h.lies_all.1 (fun _ : Unit => coeffs_lying h.countable)
    (fun _ => (a.mono le).img (mem (lq 0 0))) (fun _ => (c.mono le).pre (mem (lq 0 0))) (half_pos pos)
  obtain ⟨ψ, f, l, near⟩ := (f.and_eventually ((homs_lies cT d).and (s.eventually_all.2 fun j _ => ((h.definable_mark (Λ := lying F (S ∪ S')ᶜ)
    (fun _ l => Lies.mono l (by grind)) (some j)).tendsto_homs (ρ := .id F) (coeffs_lying h.countable).off).eventually_le_const (half_pos pos)))).exists
  replace f := f (); replace w := w ()
  generalize W () = W at *
  have n a := (h.near_made w).img (qubit_mem (i := 0) 0 a)
  simp only [img_img, show ∀ a, vertices q μ * q 0 0 a = q 0 0 a by simp [vertices, add_mul, (h.head_pack ..).symm.right_comm, u.mul]] at n
  have e a b : img (img W (q 0 0 0) ⊔ img W (q 0 0 1)) (q 0 a b) = img W (q 0 0 b) := by fin_cases a <;> simp [img_sup, u.mul]
  have kW a b : q 0 a b ∈ keeping (img W (q 0 0 0) ⊔ img W (q 0 0 1)) := by rw [mem_keeping, e]; fin_cases b <;> simp
  refine ⟨_, entry (q 0) ψ 0 0, (n 0).sup (n 1), fun x l c => ?_, lies_entry (fun a b => (lq a b).mono d.subset_compl_right) l, fun j m => ?_, ?_⟩
  · have c' i a b := commute_lies l (h.lies i a b) h.disjoint
    have k := IsHom.keeps (ρ := .id F) ⟨(lying ..).mul_mem h.lies_all.2 (l.mono Set.subset_union_left), (h.hom c' fun j => (projects_span (h.idem j)).keeps (c j).symm).2⟩
      (coeffs_lying h.countable).off w
    have f a : x ∈ keeping (img W (q 0 0 a)) := mem_keeping.2 (img_img.trans_le (img_le.2 fun v m => mem_img.2 ⟨_, k v m, by
      rw [mul_assoc, RingHom.id_apply, (c' ..).right_comm]; simp [vertices, add_mul, (h.head_pack ..).symm.right_comm, u.mul]⟩))
    exact keeping_sup (f 0) (f 1)
  · have k a b := (projects_span (h.idem j)).keeps (h.commute_mark 0 a b j).symm
    have := (relDim_mono le_rfl (C := pre (F ∙ μ j) (q 0 0 0)) ((mem_keeping.1 (k 0 0)).trans (k 0 0))).trans (near j m)
    exact (excess_img_entry_le u k k).trans ((mul_le_mul_of_nonneg_left this (by simp)).trans (by linarith))
  rw [exc_eq_two_mul_exc_img u (kp a) kW, exc_eq_two_mul_exc_img u kW (kp c), exc_eq_two_mul_exc_img u (fun _ _ => keeping_img (kp a _ _) (commute_entry u ..)) (kp c), e, img_img, entry_mul u]
  simp only [← relDim_img_eq_relDim_pre, img_img, RingHom.id_apply] at f
  have := (relDim_mono le_rfl (le_sup_left (b := img W (q 0 0 1)))).trans (relDim_img_le (img A (q 0 0 0)) W (q 0 0 0))
  simp only [img_img, u.mul, ite_true] at this
  linarith

theorem exists_maps (hx : IsSummand S μ x) (hy : IsSummand S μ y) (u : IsUnits E) (lE : ∀ a b, Lies S (E a b)) (cE : ∀ a b, E a b ⫫ (μ, x, y))
    (mA : Made (F ∙ μ ·) (lying F (S ∪ S')ᶜ) A) (mB : Made (F ∙ μ ·) (lying F (S ∪ S')ᶜ) B)
    (bal : Balanced (Made (F ∙ μ ·) (withQubits q .univ (lying F (S ∪ S')ᶜ))) y x (1 / 3) (2 / 3) δ A B) :
    ∃ g : Bool → Fin 2 → F, (∀ b k, Lies Tᶜ (g b k) ∧ ∀ j ∈ s, exc (img (F ∙ μ j) (g b k)) (F ∙ μ j) ≤ 2 * η) ∧
      exc (img A y) (B ⊔ ⨆ k, img A (x * g true k * y)) ≤ 3 * δ + 2 * η + ∑ k, exc (img A (g true k)) A ∧
        exc (img A x ⊓ ⨅ k, pre B (g false k * y)) B ≤ 3 * δ + 2 * η + ∑ k, exc (img B (g false k)) B := by
  replace bal := bal.near (by norm_num) (by norm_num)
  have mem {x : F} (l) := arrow_mem_words (fun x : lying F S => x.1) (lying F (S ∪ S')ᶜ) ⟨x, l⟩
  have df {A} (m : Made (F ∙ μ ·) (lying F (S ∪ S')ᶜ) A) := (m.mono fun _ => mem_words).definable fun j => .span (mem (h.marks j))
  simp only [apart_prod] at cE
  have cμ a b j := ((cE a b).1.symm.apply j).symm.commute
  have cx a b := (cE a b).2.1.commute
  have cy a b := (cE a b).2.2.commute
  have kA a b := h.keeps mA (lE a b) (cμ a b)
  have kB a b := h.keeps mB (lE a b) (cμ a b)
  obtain ⟨W, ψ, nW, kW, l, near, le⟩ := h.marriage cT d s pos ((df mA).img (mem hx.1)) (((df mB).pre (mem (lE 0 0))).pre (mem hy.1))
  obtain ⟨W', ψ', nW', kW', l', near', le'⟩ := h.marriage cT d s pos (((df mA).img (mem hx.1)).img (mem (lE 0 0))) ((df mB).pre (mem hy.1))
  have good {ψ a b} (l : Lies Tᶜ ψ) (near : ∀ j ∈ s, exc (img (F ∙ μ j) ψ) (F ∙ μ j) ≤ η) :
      Lies Tᶜ (entry E ψ a b) ∧ ∀ j ∈ s, exc (img (F ∙ μ j) (entry E ψ a b)) (F ∙ μ j) ≤ 2 * η := ⟨lies_entry (fun a b => (lE a b).mono (by grind)) l, fun j m =>
    have k a b := (projects_span (h.idem j)).keeps (cμ a b j).symm
    (excess_img_entry_le u k k).trans (mul_le_mul_of_nonneg_left ((relDim_mono (img_mono (mem_keeping.1 (k a a))) (k b b)).trans (near j m)) (by simp))⟩
  have two (X : Fin 2 → Submodule F F) : ⨆ k, X k = X 0 ⊔ X 1 ∧ ⨅ k, X k = X 0 ⊓ X 1 := ⟨eq_of_forall_ge_iff (by simp), eq_of_forall_le_iff (by simp)⟩
  have kx a b := keeping_img (kA a b) (cx a b)
  refine ⟨fun b k => bif b then entry E ψ k 0 else entry E ψ' 0 k, Bool.rec (fun _ => good l' near') fun _ => good l near, ?_, ?_⟩ <;>
    simp only [Bool.cond_true, Bool.cond_false, two, Fin.sum_univ_two]
  · have k j a b := keeping_img (kA a b) (((cx a b).mul_right (commute_entry (ψ := ψ) (a := j) (b := 0) u a b)).mul_right (cy a b))
    have out g : exc (img A (x * g * y)) (img A y) ≤ exc (img A g) A := by
      simp only [← img_img]; exact (relDim_img_le ..).trans (relDim_mono (img_mono (mem_keeping.1 (h.keeps mA hx.1 hx.3))) le_rfl)
    have far := (relDim_sup_le ..).trans (add_le_add (out (entry E ψ 0 0)) (out (entry E ψ 1 0)))
    have half := exc_eq_two_mul_exc_img u (fun a b => keeping_sup (k 0 a b) (k 1 a b)) kB
    have into : img (img (img (img A x) ψ) y) (E 0 0) ≤ img (img A (x * entry E ψ 0 0 * y) ⊔ img A (x * entry E ψ 1 0 * y)) (E 0 0) := by
      have e j : E j 0 * (x * entry E ψ j 0 * y * E 0 0) = E j j * (x * ψ * y * E 0 0) := by
        rw [(cy ..).symm.right_comm, mul_assoc x, entry_mul u]; simp [mul_assoc, ← (cx ..).left_comm, (cy ..).eq, ← mul_assoc (E ..) (E ..), u.mul]
      simp only [img_sup, img_img]
      refine img_le.2 fun v m => Submodule.mem_sup.2 ⟨_, mul_mem_img (kA 0 0 v m), _, mul_mem_img (kA 1 0 v m), ?_⟩
      rw [mul_assoc v, mul_assoc v, e, e, ← mul_add, ← add_mul, ← Fin.sum_univ_two fun a => E a a, u.sum, one_mul]
    generalize img A (x * entry E ψ 0 0 * y) ⊔ img A (x * entry E ψ 1 0 * y) = Z at *
    have a := (bal W nW).1
    have b := exc_eq_two_mul_exc_img u (fun a b => keeping_img (kW _ (lE a b) (cμ a b)) (cy a b)) kB
    have c := relDim_img_le (img A y) (W ⊔ B) y
    rw [img_img, hy.2, img_sup] at c
    have swap : exc (img A y) (B ⊔ Z) + exc Z B = exc Z (B ⊔ img A y) + exc (img A y) B := by
      unfold exc; rw [sup_comm B, sup_comm B, sup_left_comm]; ring
    simp only [← relDim_img_eq_relDim_pre, theta] at le a
    linarith [relDim_mono into (le_refl B), relDim_triangle₃ (img A y) (img W y ⊔ img B y) B, relDim_sup_le (img W y) (img B y) B, relDim_of_le (mem_keeping.1 (h.keeps mB hy.1 hy.3)),
      relDim_mono (le_refl (img A x)) (le_sup_left (a := W) (b := B)), relDim_mono (le_refl Z) (le_sup_right (a := B) (b := img A y))]
  have k j a b := keeping_pre (kB a b) ((commute_entry (ψ := ψ') (a := 0) (b := j) u a b).mul_right (cy a b))
  have out g : exc B (pre B (g * y)) ≤ exc (img B g) B := (relDim_mono le_rfl fun v m => mem_pre.2 (mul_assoc v g y ▸ h.keeps mB hy.1 hy.3 _ m)).trans_eq (relDim_img_eq_relDim_pre ..).symm
  have far := (relDim_inf ..).trans_le (add_le_add (out (entry E ψ' 0 0)) ((relDim_mono inf_le_left le_rfl).trans (out (entry E ψ' 0 1))))
  have half := exc_eq_two_mul_exc_img u kx fun a b => keeping_inf (k 0 a b) (k 1 a b)
  have into : pre (pre B (entry E ψ' 0 0 * y) ⊓ pre B (entry E ψ' 0 1 * y)) (E 0 0) ≤ pre (pre (pre B y) ψ') (E 0 0) := fun v m => by
    have e j : v * E 0 0 * (entry E ψ' 0 j * y) * E 0 j = v * E 0 0 * ψ' * y * E j j := by
      rw [mul_assoc v, ← mul_assoc (E 0 0), mul_entry u]; simp [mul_assoc, (cy ..).left_comm, u.mul]
    have := add_mem (kB 0 0 _ (mem_pre.1 m.1)) (kB 0 1 _ (mem_pre.1 m.2))
    replace this := Set.mem_of_eq_of_mem (congrArg₂ (· + ·) (e 0) (e 1)).symm this
    rwa [← mul_add, ← Fin.sum_univ_two fun a => E a a, u.sum, mul_one] at this
  generalize pre B (entry E ψ' 0 0 * y) ⊓ pre B (entry E ψ' 0 1 * y) = Z at *
  have a := (bal W' nW').2
  have b := exc_eq_two_mul_exc_img u kx fun a b => kW' _ (lE a b) (cμ a b)
  have c : img A x ⊓ W' ≤ img (W' ⊓ A) x := by
    rintro _ ⟨⟨v, m, rfl⟩, k⟩; exact ⟨v * x, ⟨k, h.keeps mA hx.1 hx.3 v m⟩, by simp [mul_assoc, hx.2]⟩
  have swap := relDim_inf (img A x) Z B
  rw [inf_comm Z, relDim_inf] at swap
  replace into := relDim_mono (le_refl (img A x)) into
  simp only [← relDim_img_eq_relDim_pre, theta] at le' a into
  linarith [relDim_mono c (le_refl B), relDim_inf (img A x) W' B, relDim_mono (le_refl (img A x)) (inf_le_right (a := W') (b := B)),
    relDim_mono (inf_le_right (a := img A x) (b := B)) (le_refl Z), relDim_mono (img_mono (f := y) (inf_le_left (a := W') (b := A))) (le_refl B)]
end IsCode
end GaussianVarieties.Descent
