import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.DistributiveLattice
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ApproximateDiagramChase
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums

noncomputable section
namespace SteinbergForms.Cycle.Flat
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open SteinbergForms.Cycle.Split (cut Regular roomy_top)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {E I : Type} [DecidableEq E] [DecidableEq I] {𝒢 A : Finset E} {s s₀ s₁ t : Finset I} {i : I}
  {μ : ℕ → NNReal} {X Y : ℕ → Ω.Sub Unit}
set_option linter.unusedSectionVars false

variable (μ) in
def Below (X Y : ℕ → Ω.Sub Unit) : Prop := Tendsto (fun k => exc (X k) (Y k) / μ k) atTop (𝓝 0)

theorem Below.of_add {X' Y' U V : ℕ → Ω.Sub Unit} (a : Below μ X Y) (b : Below μ X' Y') (h : ∀ k, exc (U k) (V k) ≤ exc (X k) (Y k) + exc (X' k) (Y' k)) :
    Below μ U V := squeeze_zero (fun k => div_nonneg (exc_nonneg ..) (μ k).2) (fun k => by grw [h, add_div]) (by simpa using a.add b)

theorem Below.of_le (l : X ≤ Y) : Below μ X Y := by simp [Below, excess_eq_zero₂.2 (l _)]

variable (μ) in
def ideal (X : ℕ → Ω.Sub Unit) : AddSubgroup (ℕ → Ω.Map Unit Unit) where
  carrier := {f | Below μ (f · |>.range) X}
  zero_mem' := .of_le fun _ => by simp
  add_mem' a b := Below.of_add a b fun _ => (excess_mono₃ (Lin.Map.image_add_le ..) le_rfl).trans (excess_sup_le₂ ..)
  neg_mem' a := Below.of_add a a fun _ => le_add_of_le_of_nonneg (excess_mono₃ (image_le_iff.2 fun x _ => mem_preimage.2 (mem_image.2 ⟨-x, by simp⟩)) le_rfl) (exc_nonneg ..)

theorem mul_mem_ideal {q f : ℕ → Ω.Map Unit Unit} (h : Below μ (fun k => (q k).image (X k)) Y) (m : f ∈ ideal μ X) : q * f ∈ ideal μ Y :=
  Below.of_add m h fun k => by
    change exc (((q k).comp (f k)).image ⊤) _ ≤ _; rw [Lin.Map.image_comp]; exact (excess_triangle₄ ..).trans (add_le_add ((q k).excess_image_le₄ ..) le_rfl)

theorem ideal_le : ideal μ X ≤ ideal μ Y ↔ Below μ X Y := by
  refine ⟨fun l => ?_, fun h _ m => Below.of_add m h fun _ => excess_triangle₄ ..⟩
  choose e _ a b using fun k => roomy_top.exists_proj (X := X k) trivial
  obtain rfl : (e · |>.range) = X := funext fun k => le_antisymm (image_le_iff.2 fun x _ => mem_preimage.2 (a k x)) fun x m => mem_image.2 ⟨x, trivial, b k x m⟩
  exact l (x := e) (.of_le le_rfl)

theorem ideal_mono (l : X ≤ Y) : ideal μ X ≤ ideal μ Y := ideal_le.2 (.of_le l)

theorem ideal_inf : ideal μ (fun k => X k ⊓ Y k) = ideal μ X ⊓ ideal μ Y :=
  le_antisymm (le_inf (ideal_mono inf_le_left) (ideal_mono inf_le_right)) fun _ m => Below.of_add m.1 m.2 fun _ => excess_inf_le₂ ..

theorem ideal_sup : ideal μ (fun k => X k ⊔ Y k) = ideal μ X ⊔ ideal μ Y := by
  refine le_antisymm (fun f m => ?_) (sup_le (ideal_mono le_sup_left) (ideal_mono le_sup_right))
  choose e _ a _ b using fun k => roomy_top.exists_section (f := 1) (A := Y k) (B := X k) trivial trivial trivial
  exact AddSubgroup.mem_sup.2 ⟨(1 - e) * f, mul_mem_ideal (.of_le fun k => image_le_iff.2 fun x m => by simpa using b k x (by simpa using m)) m,
    e * f, mul_mem_ideal (.of_le fun k => image_le_iff.2 fun x _ => mem_preimage.2 (a k x)) m, by noncomm_ring⟩

theorem ideal_finsetInf {J : Type} (s : Finset J) (X : ℕ → J → Ω.Sub Unit) : ideal μ (fun k => s.inf (X k)) = s.inf fun j => ideal μ (X · j) := by
  induction s using Finset.cons_induction with
  | empty => exact top_unique fun _ _ => .of_le fun _ => le_top
  | cons => simp only [inf_cons, ideal_inf, *]

attribute [irreducible] ideal

theorem ideal_cut (T B : ℕ → Finset I → Ω.Sub Unit) : ideal μ (fun k => cut (T k) (B k) s t) = cut (fun s => ideal μ (T · s)) (fun s => ideal μ (B · s)) s t := by
  induction t using Finset.induction with
  | empty => simp [cut]
  | insert i t _ h => simp only [cut, sup_insert, ideal_sup] at h ⊢; rw [sup_left_comm, h, sup_left_comm]

theorem mem_cut_inf {V : Type} [AddCommGroup V] {T B : Finset I → AddSubgroup V} (a : Monotone T) {w} (m : w ∈ T s) :
    w ∈ cut T (fun s => T s ⊓ B s) s t ↔ w ∈ cut T B s t := by rw [cut, inf_sup_assoc_of_le _ (sup_erase_le a)]; exact and_iff_right m

theorem reg_iff {T B : ℕ → Finset I → Ω.Sub Unit} (a : ∀ k, Monotone (T k)) : Reg (fun s => ideal μ (T · s)) (fun s => ideal μ (T · s) ⊓ ideal μ (B · s)) s₀ s₁ ↔
    ∀ ⦃s t c⦄, s₀ ⊆ s → insert c s ⊆ s₁ → t ⊆ s \ s₀ → c ∉ s → Below μ (fun k => T k s ⊓ cut (T k) (B k) (insert c s) t) fun k => cut (T k) (B k) s t := by
  have m : Monotone fun s => ideal μ (T · s) := fun _ _ l => ideal_mono (a · l)
  refine forall₃_congr fun s t c => forall₄_congr fun _ _ _ _ => ?_
  simp only [← ideal_le, ideal_inf, ideal_cut, SetLike.le_def, AddSubgroup.mem_inf, and_imp]
  exact forall₂_congr fun w k => by rw [mem_cut_inf m k, mem_cut_inf m (m (subset_insert c s) k)]

def delta (f : Finset I → ℝ) (s t : Finset I) : ℝ := ∑ u ∈ t.powerset, (-1) ^ #u * f (s \ u)

@[simp] theorem delta_empty (f : Finset I → ℝ) : delta f s ∅ = f s := by simp [delta]

theorem delta_insert (f : Finset I → ℝ) (n : i ∉ t) : delta f s (insert i t) = delta f s t - delta f (s.erase i) t := by
  rw [delta, sum_powerset_insert n, sub_eq_add_neg, delta, delta, ← sum_neg_distrib]; congr! 2 with u m
  rw [card_insert_of_notMem (by grind), show s \ insert i u = s.erase i \ u by grind]; ring

theorem Reg.tendsto {T B : ℕ → Finset I → Ω.Sub Unit} {f} (r : Reg (fun s => ideal μ (T · s)) (fun s => ideal μ (T · s) ⊓ ideal μ (B · s)) s₀ s₁)
    (a : ∀ k, Monotone (T k)) (b : ∀ k, Monotone (B k)) (h : ∀ s, Tendsto (fun k => exc (T k s) (B k s) / μ k) atTop (𝓝 (f s))) (x : s₀ ⊆ s) (y : s ⊆ s₁)
    (z : t ⊆ s \ s₀) : Tendsto (fun k => exc (T k s) (cut (T k) (B k) s t) / μ k) atTop (𝓝 (delta f s t)) := by
  induction t using Finset.induction generalizing s with
  | empty => simpa [cut] using h s
  | insert i t n j =>
    have e := (reg_iff a).1 r (s := s.erase i) (t := t) (c := i) (by grind) (by grind) (by grind) (by simp)
    rw [insert_erase (by grind)] at e
    convert ((j x y (by grind)).sub (j (s := s.erase i) (by grind) (by grind) (by grind))).add e using 2 with k
    · rw [← sub_div, ← add_div, Split.excess_inf_eq_sub₃ (show cut (T k) (B k) (s.erase i) t ≤ cut (T k) (B k) s t from
        sup_le_sup (b k (erase_subset ..)) (sup_mono_fun fun _ _ => a k (by grind))), show cut (T k) (B k) s (insert i t) = T k (s.erase i) ⊔ cut (T k) (B k) s t by
          simp only [cut, sup_insert, sup_left_comm]]
      have := Minors.Modules.excess_add_excess₂ (T k s) (T k (s.erase i)) (cut (T k) (B k) s t)
      rw [sup_eq_left.2 (a k (erase_subset i s))] at this; congr 1; linarith
    · rw [delta_insert f n, add_zero]

variable (Ω) in
structure Model (r : Finset I → Finset (Finset E) → ℝ) (𝒢 : Finset E) (K : E → Finset I) (ε : ℝ) where
  unit : NNReal
  T : Finset I → Ω.Sub Unit
  σ : Finset E → Finset I → Ω.Sub Unit
  q : I → Ω.Map Unit Unit
  mono : Monotone T
  mono' : ∀ A, Monotone (σ A)
  hom : ∀ s A B, T s ⊓ σ (A ∪ B) s = T s ⊓ σ A s ⊔ T s ⊓ σ B s
  rank : ∀ s t, |exc (T s) (t.inf (σ · s)) / unit - r s t| ≤ ε
  regular : ∀ A ⊆ 𝒢, Regular T (σ A) (ε * unit)
  maps : ∀ n ∉ 𝒢, ∀ c ∈ K n, ∀ s, c ∈ s → (1 - q c).image (T s) ≤ T s ∧ exc ((1 - q c).image (T s)) (σ {n} s) ≤ ε * unit
  kills : ∀ n ∉ 𝒢, ∀ c ∈ K n, ∀ s, c ∉ s → exc ((q c).image (T s ⊓ σ {n} s)) (σ ∅ (insert c s)) ≤ ε * unit
  keep : ∀ n ∉ 𝒢, ∀ c ∈ K n, ∀ s, c ∉ s → ∀ A, n ∉ A → (q c).image (σ A s) ≤ σ A s

def Modular (r : Finset (Finset E) → ℝ) (𝒢 : Finset E) : Prop :=
  ∀ A ⊆ 𝒢, ∀ t : Finset (Finset E), t.Nonempty → (∀ X ∈ t, X ⊆ 𝒢) → r t + r {A} - r (insert A t) - r (t.image (· ∪ A)) = 0

theorem dist_iff_le {α : Type} [Lattice α] [OrderTop α] {σ : Finset E → α} (hom : ∀ A B, σ (A ∪ B) = σ A ⊔ σ B) :
    Dist σ 𝒢 ↔ ∀ A ⊆ 𝒢, ∀ t : Finset (Finset E), t.Nonempty → (∀ X ∈ t, X ⊆ 𝒢) → (t.inf fun X => σ (X ∪ A)) ≤ t.inf σ ⊔ σ A :=
  forall₃_congr fun A _ t => ⟨fun h _ b => (h b).ge, fun h b => t.eq_empty_or_nonempty.elim (by simp +contextual) fun n =>
    (h n b).antisymm' (Finset.le_inf fun X m => hom X A ▸ sup_le_sup_right (inf_le m) _)⟩

theorem excess_dist {T : Ω.Sub Unit} {σ : Finset E → Ω.Sub Unit} (hom : ∀ A B, T ⊓ σ (A ∪ B) = T ⊓ σ A ⊔ T ⊓ σ B) {t : Finset (Finset E)} (n : t.Nonempty) :
    letI r (t : Finset _) := exc T (t.inf σ); exc (t.inf fun X => T ⊓ σ (X ∪ A)) (t.inf (T ⊓ σ ·) ⊔ T ⊓ σ A) = r t + r {A} - r (insert A t) - r (t.image (· ∪ A)) := by
  have e (σ : Finset E → Ω.Sub Unit) : t.inf (T ⊓ σ ·) = T ⊓ t.inf σ := (inf_inf (f := fun _ => T)).trans (by rw [inf_const n])
  rw [excess_of_ge₂ (Finset.le_inf fun X m => hom X A ▸ sup_le_sup_right (inf_le m) _), e, e]
  simp only [excess_eq_rank_sub_rank_inf₂, inf_singleton, inf_insert, inf_image, Function.comp_def]
  rw [inf_comm (σ A), inf_inf_distrib_left T]; linarith [rk_sup_add_inf (T ⊓ t.inf σ) (T ⊓ σ A)]

theorem dist_iff_modular {T : Ω.Sub Unit} {σ : Finset E → Ω.Sub Unit} (hom : ∀ A B, T ⊓ σ (A ∪ B) = T ⊓ σ A ⊔ T ⊓ σ B) :
    Dist (T ⊓ σ ·) 𝒢 ↔ Modular (fun t => exc T (t.inf σ)) 𝒢 :=
  (dist_iff_le hom).trans (forall₅_congr fun _ _ _ n _ => by rw [← excess_eq_zero₂, excess_dist hom n])

set_option maxHeartbeats 600000 in
theorem of_models [Fintype E] [Fintype I] {r : Finset I → Finset (Finset E) → ℝ} {K : E → Finset I} (c : (n : E) → n ∉ 𝒢 → I)
    (h : ∀ ε > 0, Nonempty (Model Ω r 𝒢 K ε)) (mem : ∀ n k, c n k ∈ K n) (d : Pairwise fun a b => Disjoint (K a) (K b)) (base : ∀ s, Modular (r s) 𝒢)
    (onto : ∀ n k, ∀ s ⊇ (K n).erase (c n k), delta (r · {∅}) s ((K n).erase (c n k)) = 0) (lo : ∀ n k, (K n).erase (c n k) ⊆ s \ t) (hi : ∀ n k, c n k ∉ s)
    (sub : t ⊆ s) : Modular (r s) univ ∧ ∀ A, delta (r · {A}) s t ∈ Set.Icc 0 (delta (r · {∅}) s t) := by
  have M (k : ℕ) := (h (1 / (k + 1)) (by positivity)).some
  let μ k := (M k).unit; let T s := ideal μ (M · |>.T s); let σ A s := T s ⊓ ideal μ (M · |>.σ A s)
  have tiny {X Y : ℕ → Ω.Sub Unit} (h : ∀ k, exc (X k) (Y k) ≤ 1 / (k + 1) * μ k) : Below μ X Y :=
    squeeze_zero (fun k => div_nonneg (exc_nonneg ..) (μ k).2) (fun k => div_le_of_le_mul₀ (μ k).2 (by positivity) (h k)) tendsto_one_div_add_atTop_nhds_zero_nat
  have rank (s t) : Tendsto (fun k => exc ((M k).T s) (t.inf ((M k).σ · s)) / μ k) atTop (𝓝 (r s t)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (M k).rank s t) tendsto_one_div_add_atTop_nhds_zero_nat)
  have mT : Monotone T := fun _ _ l => ideal_mono fun k => (M k).mono l
  have mσ (A) : Monotone (σ A) := fun _ _ l => inf_le_inf (mT l) (ideal_mono fun k => (M k).mono' A l)
  have hom (s A B) : σ (A ∪ B) s = σ A s ⊔ σ B s := by simp only [σ, T, ← ideal_inf, ← ideal_sup, Model.hom]
  have dist (s 𝒢) : Dist (σ · s) 𝒢 ↔ Modular (r s) 𝒢 := (dist_iff_le (hom s)).trans <| forall₅_congr fun A _ t n _ => by
    simp only [σ, T, ← ideal_inf]; rw [← ideal_finsetInf, ← ideal_finsetInf, ← ideal_sup, ideal_le, Below]
    have e (k : ℕ) := excess_dist (A := A) (σ := ((M k).σ · s)) ((M k).hom s) n
    simp only [e, sub_div, add_div]
    have := (((rank s t).add (rank s {A})).sub (rank s (insert A t))).sub (rank s (t.image (· ∪ A)))
    exact ⟨tendsto_nhds_unique this, (· ▸ this)⟩
  have reg (A) (a : A ⊆ 𝒢) : Reg T (σ A) ∅ univ := (reg_iff fun k => (M k).mono).2 fun s t c _ _ l n => tiny fun k => (M k).regular A a s t c (by simpa using l) n
  have lim {A s₀ s₁ s t} (h : Reg T (σ A) s₀ s₁) := h.tendsto (f := (r · {A})) (s := s) (t := t) (fun k => (M k).mono) (fun k => (M k).mono' A) fun s => by simpa using rank s {A}
  have less (k A s t) : exc ((M k).T s) (cut (M k).T ((M k).σ A) s t) ≤ exc ((M k).T s) (cut (M k).T ((M k).σ ∅) s t) := by
    have l : (t.sup fun i => (M k).T (s.erase i)) ≤ (M k).T s := Finset.sup_le fun _ _ => (M k).mono (erase_subset ..)
    simp only [excess_eq_rank_sub_rank_inf₂, cut, ← inf_sup_assoc_of_le _ l]; gcongr _ - rk (?_ ⊔ _); rw [← empty_union A, Model.hom]; exact le_sup_left
  have good (N : Finset {n // n ∉ 𝒢}) : Good (N.image (↑) ∪ 𝒢) (N.biUnion fun n => (K n).erase (c n n.2)) (N.image fun n => c n.1 n.2)ᶜ T σ := by
    induction N using Finset.induction with
    | empty => simpa using ⟨fun s _ _ => (dist s 𝒢).2 (base s), reg⟩
    | insert n N o j =>
    rw [image_insert, image_insert, compl_insert, biUnion_insert, insert_union, union_comm (erase ..)]
    have maps (c) (m : c ∈ K n) {s} (i : c ∈ s) (w) (a : w ∈ T s) : (M · |>.q c) * w ∈ T s ∧ w - (M · |>.q c) * w ∈ σ {n.1} s := by
      have := mul_mem_ideal (μ := μ) (q := 1 - (M · |>.q c)) (X := (M · |>.T s)) (Y := fun k => (M k).T s ⊓ (M k).σ {n.1} s)
        (tiny fun k => have h := (M k).maps n n.2 c m s i; (excess_inf_le₂ ..).trans ((add_le_add (excess_eq_zero₂.2 h.1).le h.2).trans (zero_add _).le)) a
      rw [ideal_inf, sub_mul, one_mul] at this; exact ⟨by simpa using sub_mem a this.1, this⟩
    have top (c m s w) (a : w ∈ T s) := (maps c m (mem_insert_self c s) w (mT (subset_insert ..) a)).1
    refine j.insert hom mσ (fun _ _ => inf_le_left) (q := fun c => .mulLeft (M · |>.q c)) ⟨mT, fun s => le_sup_left.trans ((hom s ∅ {n.1}).ge.trans (by rw [empty_union])), maps,
      fun c m s i w a b => ⟨top c m s w a, mul_mem_ideal (q := (M · |>.q c)) (tiny fun k => (M k).kills n n.2 c m s i) (ideal_inf.ge b)⟩⟩
      (fun A l c m s i w a => ⟨top c m s w a.1, mul_mem_ideal (q := (M · |>.q c)) (.of_le fun k => ((M k).keep n n.2 c m s i A fun z => by simpa [o, n.2] using l z).trans
        ((M k).mono' A (subset_insert ..))) a.2⟩) (mem n n.2) (fun i m => ?_) fun s l w a => (mem_cut_inf mT a).2 ?_
    · have (a) (z : a ∈ N) := disjoint_left.1 (d (i := n) (j := a) fun e => o (Subtype.ext e ▸ z)) m
      exact Finset.mem_sdiff.2 ⟨mem_compl.2 fun k => have ⟨a, z, e⟩ := Finset.mem_image.1 k; this a z (e ▸ mem a a.2),
        fun k => have ⟨a, z, e⟩ := Finset.mem_biUnion.1 k; this a z (mem_of_mem_erase e)⟩
    · rw [← ideal_cut]; exact ideal_le.2 (squeeze_zero (fun k => div_nonneg (exc_nonneg ..) (μ k).2) (fun k => div_le_div_of_nonneg_right (less ..) (μ k).2)
        (onto n n.2 s l ▸ lim (reg ∅ (by simp)) (by simp) (by simp) (by simpa using l))) a
  have g := good univ
  rw [show univ.image (Subtype.val (p := (· ∉ 𝒢))) ∪ 𝒢 = univ by ext; simp [em']] at g
  have x : (univ.biUnion fun n : {n // n ∉ 𝒢} => (K n).erase (c n n.2)) ⊆ s \ t := biUnion_subset.2 fun n _ => lo n n.2
  have y : s ⊆ (univ.image fun n : {n // n ∉ 𝒢} => c n.1 n.2)ᶜ := subset_compl_comm.1 (image_subset_iff.2 fun n _ => mem_compl.2 (hi n n.2))
  refine ⟨(dist ..).1 (g.dist s (x.trans sdiff_subset) y), fun A => ?_⟩
  have a := lim (t := t) (g.reg A (by simp)) (x.trans sdiff_subset) y (subset_sdiff.2 ⟨sub, (subset_sdiff.1 x).2.symm⟩)
  exact ⟨ge_of_tendsto' a fun k => div_nonneg (exc_nonneg ..) (μ k).2,
    le_of_tendsto_of_tendsto' a (lim (reg ∅ (by simp)) (by simp) (by simp) (by simpa)) fun k => div_le_div_of_nonneg_right (less ..) (μ k).2⟩

end SteinbergForms.Cycle.Flat
